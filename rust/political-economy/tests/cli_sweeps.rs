//! Verify that the `pe` CLI writes valid CSV sweeps for all eleven games.

#![allow(clippy::expect_used)]

use std::process::Command;

#[test]
fn pe_sweep_stdout_all_games() {
    for (game, min_lines) in [
        ("monopoly", 60),
        ("honour", 180),
        ("weapons", 60),
        ("scapegoat", 60),
        ("religion", 35),
        ("rules", 100),
        ("authority", 40),
        ("stack", 25),
        ("debt", 28),
        ("history", 30),
        ("signal", 40),
        ("synchrony", 30),
        ("channel", 55),
        ("lifecycle", 35),
    ] {
        let out = Command::new(env!("CARGO_BIN_EXE_pe"))
            .args(["sweep", game])
            .output()
            .expect("run pe sweep");
        assert!(
            out.status.success(),
            "pe sweep {game} failed: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        let csv = String::from_utf8(out.stdout).expect("UTF-8 CSV");
        let lines: Vec<&str> = csv.lines().collect();
        assert!(
            lines.len() >= min_lines,
            "{game}: expected at least {min_lines} CSV lines, got {}",
            lines.len()
        );
        let cols = lines[0].split(',').count();
        assert!(cols >= 5, "{game}: header too narrow");
        for (idx, line) in lines.iter().enumerate().skip(1) {
            assert_eq!(
                line.split(',').count(),
                cols,
                "{game}: line {idx} column count mismatch"
            );
        }
    }
}

#[test]
fn pe_sweep_all_writes_directory() {
    let tmp = std::env::temp_dir().join(format!("pe_sweep_test_{}", std::process::id()));
    let out = Command::new(env!("CARGO_BIN_EXE_pe"))
        .args(["sweep", "all", "--out", &tmp.to_string_lossy()])
        .output()
        .expect("run pe sweep all");
    assert!(
        out.status.success(),
        "pe sweep all failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    for game in [
        "monopoly",
        "honour",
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
        let path = tmp.join(format!("{game}.csv"));
        let contents = std::fs::read_to_string(&path).expect("read sweep CSV");
        assert!(contents.lines().count() > 10, "{game}.csv too short");
    }
    let _ = std::fs::remove_dir_all(&tmp);
}
