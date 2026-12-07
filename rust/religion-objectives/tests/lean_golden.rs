//! Compare all 5 `ro eval` evaluators against the executable Lean 4 golden export.
//! Every rational, boolean, and string must match identically.

#![allow(clippy::expect_used)]

use serde_json::Value;
use std::io::Write;
use std::process::{Command, Output, Stdio};

fn run_eval(model: &str, input: &Value) -> Output {
    let mut child = Command::new(env!("CARGO_BIN_EXE_ro"))
        .args(["eval", model])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("launch ro");
    child
        .stdin
        .take()
        .expect("CLI stdin")
        .write_all(input.to_string().as_bytes())
        .expect("write JSON input");
    child.wait_with_output().expect("wait for ro")
}

#[test]
fn all_religion_objectives_models_match_lean_goldens() {
    let fixture: Value = serde_json::from_str(include_str!("golden/religion_objectives_ref.json"))
        .expect("parse Lean golden JSON");
    for model in [
        "undefined_good",
        "rulings_drift",
        "ramadan",
        "prayer",
        "compressions",
    ] {
        let cases = fixture[model].as_array().expect("model cases array");
        assert!(!cases.is_empty(), "empty cases for {model}");
        for case in cases {
            let output = run_eval(model, &case["input"]);
            assert!(
                output.status.success(),
                "{model}.{}: {}",
                case["name"],
                String::from_utf8_lossy(&output.stderr)
            );
            let actual: Value = serde_json::from_slice(&output.stdout).expect("parse CLI JSON");
            assert_eq!(actual, case["output"], "{model}.{}", case["name"]);
        }
    }
}
