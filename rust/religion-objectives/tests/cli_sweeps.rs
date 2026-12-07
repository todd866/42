//! Verify that the `ro` CLI writes valid CSV sweeps for all four sweep models.

#![allow(clippy::expect_used)]

use std::process::Command;

#[test]
fn ro_sweep_stdout_all_models() {
    for (model, min_lines) in [
        ("undefined_good", 60),
        ("rulings_drift", 70),
        ("rukhsah", 50),
        ("taamei", 50),
    ] {
        let out = Command::new(env!("CARGO_BIN_EXE_ro"))
            .args(["sweep", model])
            .output()
            .expect("run ro sweep");
        assert!(
            out.status.success(),
            "ro sweep {model} failed: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        let csv = String::from_utf8(out.stdout).expect("UTF-8 CSV");
        let lines: Vec<&str> = csv.lines().collect();
        assert!(
            lines.len() >= min_lines,
            "{model}: expected at least {min_lines} CSV lines, got {}",
            lines.len()
        );
        let cols = lines[0].split(',').count();
        assert!(cols >= 4, "{model}: header too narrow");
        for (idx, line) in lines.iter().enumerate().skip(1) {
            assert_eq!(
                line.split(',').count(),
                cols,
                "{model}: line {idx} column count mismatch"
            );
        }
    }
}

#[test]
fn ro_sweep_all_writes_directory() {
    let tmp = std::env::temp_dir().join(format!("ro_sweep_test_{}", std::process::id()));
    let out = Command::new(env!("CARGO_BIN_EXE_ro"))
        .args(["sweep", "all", "--out", &tmp.to_string_lossy()])
        .output()
        .expect("run ro sweep all");
    assert!(
        out.status.success(),
        "ro sweep all failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    for model in ["undefined_good", "rulings_drift", "rukhsah", "taamei"] {
        let path = tmp.join(format!("{model}.csv"));
        let contents = std::fs::read_to_string(&path).expect("read sweep CSV");
        assert!(contents.lines().count() > 10, "{model}.csv too short");
    }
    let _ = std::fs::remove_dir_all(&tmp);
}
