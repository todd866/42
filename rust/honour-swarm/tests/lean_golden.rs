//! Compare all Rust golden evaluators against the independently exported Lean vectors.

#![allow(clippy::expect_used)]

use serde_json::{Value, json};
use std::io::Write;
use std::process::{Command, Output, Stdio};

fn run_golden(kind: &str, input: &Value) -> Output {
    let mut child = Command::new(env!("CARGO_BIN_EXE_swarm"))
        .args(["golden", kind])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("launch swarm binary");
    child
        .stdin
        .take()
        .expect("CLI stdin")
        .write_all(input.to_string().as_bytes())
        .expect("write JSON request");
    child.wait_with_output().expect("collect CLI output")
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
    } else if path.ends_with("_nats") || path.ends_with("_density") {
        let e = expected.as_f64().expect("Lean float");
        let a = actual.as_f64().expect("Rust float");
        assert!(
            (a - e).abs() <= 1e-12 + 1e-12 * e.abs(),
            "{path}: {a} != {e}"
        );
    } else {
        assert_eq!(actual, expected, "{path}");
    }
}

#[test]
fn all_golden_vectors_match_lean() {
    let fixture: Value = serde_json::from_str(include_str!("golden/honour_swarm_ref.json"))
        .expect("Lean JSON fixture");
    for kind in [
        "readout",
        "mission-command",
        "veto",
        "certified-compression",
    ] {
        let cases = fixture[kind].as_array().expect("golden case list");
        assert!(!cases.is_empty(), "{kind}");
        for case in cases {
            let output = run_golden(kind, &case["input"]);
            assert!(
                output.status.success(),
                "{kind}.{}: {}",
                case["name"],
                String::from_utf8_lossy(&output.stderr)
            );
            let actual: Value = serde_json::from_slice(&output.stdout).expect("CLI JSON output");
            let path = format!("{kind}.{}", case["name"]);
            compare(&actual, &case["output"], &path);
        }
    }
}

#[test]
fn rejects_malformed_inputs() {
    let bad_readout = json!({
        "d_world": 0,
        "d_agent": 1,
        "sigma_y": {"num": 1, "den": 1},
        "rho": {"num": 1, "den": 2},
        "pop_outcomes": [],
        "pop_weights": [],
        "pop_groups": []
    });
    let out = run_golden("readout", &bad_readout);
    assert!(!out.status.success());
    assert!(!out.stderr.is_empty());

    let bad_veto = json!({
        "d_world": 4,
        "d_agent": 1,
        "sigma_y": {"num": 1, "den": 0},
        "rho": {"num": 1, "den": 2},
        "overlap_q": {"num": 1, "den": 4},
        "agent_error_e": {"num": 1, "den": 5},
        "commander_error_e": {"num": 0, "den": 1},
        "censored_error_e": {"num": 0, "den": 1},
        "c_fp": {"num": 2, "den": 1},
        "review_cost": {"num": 0, "den": 1},
        "task_value": {"num": 3, "den": 1},
        "liability_share": {"num": 1, "den": 1}
    });
    let out2 = run_golden("veto", &bad_veto);
    assert!(!out2.status.success());
    assert!(!out2.stderr.is_empty());
}
