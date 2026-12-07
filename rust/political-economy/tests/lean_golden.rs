//! Compare all 12 `pe eval` evaluators (11 modules + repeated honour) against the executable
//! Lean 4 golden export. Rationals, integers, booleans, and strings must match identically;
//! floats within `1e-12`.

#![allow(clippy::expect_used)]

use serde_json::Value;
use std::io::Write;
use std::process::{Command, Output, Stdio};

fn run_eval(game: &str, input: &Value) -> Output {
    let mut child = Command::new(env!("CARGO_BIN_EXE_pe"))
        .args(["eval", game])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("launch pe");
    child
        .stdin
        .take()
        .expect("CLI stdin")
        .write_all(input.to_string().as_bytes())
        .expect("write JSON input");
    child.wait_with_output().expect("wait for pe")
}

fn compare(actual: &Value, expected: &Value, path: &str) {
    if let Some(map) = expected.as_object() {
        let actual = actual.as_object().expect("JSON object");
        assert_eq!(actual.len(), map.len(), "{path}");
        for (key, value) in map {
            let field = format!("{path}.{key}");
            let actual = actual.get(key).unwrap_or_else(|| panic!("missing {field}"));
            compare(actual, value, &field);
        }
    } else if let Some(items) = expected.as_array() {
        let actual = actual.as_array().expect("JSON array");
        assert_eq!(actual.len(), items.len(), "{path}");
        for (i, (a, e)) in actual.iter().zip(items).enumerate() {
            compare(a, e, &format!("{path}[{i}]"));
        }
    } else if [
        ".optimal_code_strength",
        ".optimal_code_welfare",
        ".optimal_debt_enforcement",
        ".optimal_jubilee_cadence",
    ]
        .iter()
        .any(|suffix| path.ends_with(suffix))
    {
        let e = expected.as_f64().expect("Lean float");
        let a = actual.as_f64().expect("Rust float");
        assert!(
            (a - e).abs() <= 1e-12 + 1e-12 * e.abs(),
            "{path}: Rust {a} != Lean {e}"
        );
    } else {
        assert_eq!(actual, expected, "{path}");
    }
}

#[test]
fn all_political_economy_games_match_lean_goldens() {
    let fixture: Value = serde_json::from_str(include_str!("golden/political_economy_ref.json"))
        .expect("parse Lean golden JSON");
    for game in [
        "monopoly",
        "honour",
        "honour_repeated",
        "weapons",
        "scapegoat",
        "religion",
        "rules",
        "authority",
        "stack",
        "debt",
        "history",
        "signal",
        "synchrony",
        "channel",
        "lifecycle",
    ] {
        let cases = fixture[game].as_array().expect("game cases array");
        assert!(!cases.is_empty(), "empty cases for {game}");
        for case in cases {
            let output = run_eval(game, &case["input"]);
            assert!(
                output.status.success(),
                "{game}.{}: {}",
                case["name"],
                String::from_utf8_lossy(&output.stderr)
            );
            let actual: Value = serde_json::from_slice(&output.stdout).expect("parse CLI JSON");
            let path = format!("{game}.{}", case["name"]);
            compare(&actual, &case["output"], &path);
        }
    }
}
