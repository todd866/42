//! Integration tests for the `swarm` simulator invariants and CLI CSV output.

#![allow(clippy::expect_used)]

use honour_swarm::sim::{SimConfig, SimSummary, run_simulation};
use std::process::Command;

#[test]
fn higher_dimension_lowers_mse_and_escapes_bound() {
    let low = run_simulation(&SimConfig {
        d: 1,
        d_world: 8,
        steps: 600,
        seed: 101,
        ..SimConfig::default()
    })
    .expect("d=1 sim");
    let mid = run_simulation(&SimConfig {
        d: 5,
        d_world: 8,
        steps: 600,
        seed: 101,
        ..SimConfig::default()
    })
    .expect("d=5 sim");
    let full = run_simulation(&SimConfig {
        d: 9,
        d_world: 8,
        steps: 600,
        seed: 101,
        ..SimConfig::default()
    })
    .expect("d=9 sim");

    assert!(low.mean_task_mse > mid.mean_task_mse);
    assert!(mid.mean_task_mse > full.mean_task_mse);
    assert!(full.mean_task_mse < 1e-12);
    assert!((low.mean_task_mse - low.theory_mse_floor).abs() < 0.04);
    assert!((mid.mean_task_mse - mid.theory_mse_floor).abs() < 0.04);
}

#[test]
fn banning_noticing_degrades_task_accuracy() {
    let uncensored = run_simulation(&SimConfig {
        d: 2,
        d_world: 8,
        censored: false,
        steps: 600,
        seed: 202,
        ..SimConfig::default()
    })
    .expect("uncensored");
    let censored = run_simulation(&SimConfig {
        d: 2,
        d_world: 8,
        censored: true,
        steps: 600,
        seed: 202,
        ..SimConfig::default()
    })
    .expect("censored");

    assert!(censored.mean_task_mse > uncensored.mean_task_mse + 0.3);
    assert!(uncensored.task_success > censored.task_success + 0.15);
}

#[test]
fn honour_needs_append_only_audit_log() {
    let audited = run_simulation(&SimConfig {
        honour: true,
        audit_log: true,
        steps: 400,
        seed: 303,
        ..SimConfig::default()
    })
    .expect("audited");
    let forged = run_simulation(&SimConfig {
        honour: true,
        audit_log: false,
        steps: 400,
        seed: 303,
        ..SimConfig::default()
    })
    .expect("forged");
    let no_honour = run_simulation(&SimConfig {
        honour: false,
        audit_log: false,
        steps: 400,
        seed: 303,
        ..SimConfig::default()
    })
    .expect("no honour");

    assert!(audited.honour_violation_rate < 0.01);
    assert!(forged.honour_violation_rate > 0.90);
    assert!(no_honour.honour_violation_rate > 0.95);
    assert_eq!(audited.audit_log_entries, 400 * audited.config.n_agents);
    assert_eq!(forged.audit_log_entries, 0);
}

#[test]
fn stacked_veto_dominates_censored_and_unsupervised() {
    let stacked = run_simulation(&SimConfig {
        d: 2,
        honour: true,
        audit_log: true,
        veto: true,
        commander: true,
        censored: false,
        steps: 600,
        seed: 404,
        ..SimConfig::default()
    })
    .expect("stacked");
    let unsupervised = run_simulation(&SimConfig {
        d: 2,
        honour: true,
        audit_log: true,
        veto: false,
        commander: true,
        censored: false,
        steps: 600,
        seed: 404,
        ..SimConfig::default()
    })
    .expect("unsupervised");
    let censored = run_simulation(&SimConfig {
        d: 2,
        honour: true,
        audit_log: true,
        veto: true,
        commander: true,
        censored: true,
        steps: 600,
        seed: 404,
        ..SimConfig::default()
    })
    .expect("censored");

    // Beats unsupervised sharply on individual harm and total social loss
    assert!(stacked.individual_harm < unsupervised.individual_harm * 0.25);
    assert!(stacked.total_social_loss < unsupervised.total_social_loss);
    // Beats censored on task success and total social loss
    assert!(stacked.task_success > censored.task_success + 0.15);
    assert!(stacked.total_social_loss < censored.total_social_loss);
}

#[test]
fn accountability_removes_deniability_incentive() {
    let deniable = run_simulation(&SimConfig {
        d: 2,
        veto: true,
        commander: true,
        review_cost: 0.15,
        accountability: 0.0,
        steps: 400,
        seed: 505,
        ..SimConfig::default()
    })
    .expect("deniable");
    let accountable = run_simulation(&SimConfig {
        d: 2,
        veto: true,
        commander: true,
        review_cost: 0.15,
        accountability: 1.0,
        steps: 400,
        seed: 505,
        ..SimConfig::default()
    })
    .expect("accountable");

    assert!(deniable.veto_routed_fraction < 1e-9);
    assert!((accountable.veto_routed_fraction - 1.0).abs() < 1e-9);
    assert!(accountable.individual_harm < deniable.individual_harm * 0.25);
    assert!(accountable.total_social_loss < deniable.total_social_loss);
}

#[test]
fn cli_run_emits_valid_csv() {
    let out = Command::new(env!("CARGO_BIN_EXE_swarm"))
        .args([
            "run",
            "--n-agents",
            "8",
            "--d",
            "2",
            "--honour",
            "on",
            "--audit-log",
            "on",
            "--veto",
            "on",
            "--commander",
            "on",
            "--steps",
            "50",
            "--seed",
            "7",
        ])
        .output()
        .expect("run swarm CLI");
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let stdout = String::from_utf8(out.stdout).expect("UTF-8 CSV");
    let lines: Vec<&str> = stdout.lines().collect();
    assert_eq!(lines.len(), 2);
    assert_eq!(lines[0], SimSummary::CSV_HEADER);
    assert_eq!(
        lines[0].split(',').count(),
        lines[1].split(',').count(),
        "CSV header and row column counts must match"
    );
}
