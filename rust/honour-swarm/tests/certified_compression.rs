//! Integration tests for certified compression, SHA-256 commitments, `certify`/`verify` CLI pair,
//! append-only verified swarm ledgers, and the worked GP-style synthetic-records screening demo.

#![allow(clippy::expect_used)]

use honour_swarm::certified_compression::{
    CertifyBundle, CohortSummary, DEFAULT_DEMO_KEY, GENESIS_PREV_DIGEST, ScreeningRecord,
    SignalTriple, TriageDecision, VerifyReport, certify, compress_cohort, default_gp_criteria,
    run_gp_synthetic_demo, synthetic_gp_cohorts, triple_digest, verify, verify_log,
    verify_with_opening,
};
use honour_swarm::sha256_ref::hex_encode;
use std::fs;
use std::process::Command;

#[test]
fn compression_ignores_nuisance_while_commitment_binds_it() {
    let crit = default_gp_criteria();
    let (_, cohort_b) = &synthetic_gp_cohorts()[1];
    let alt_b: Vec<ScreeningRecord> = cohort_b
        .iter()
        .enumerate()
        .map(|(i, r)| ScreeningRecord {
            nuisance_tag: 999_000 + i as u64,
            ..*r
        })
        .collect();

    let t1 = certify(
        &crit,
        cohort_b,
        b"salt-1",
        DEFAULT_DEMO_KEY.as_bytes(),
        None,
    )
    .expect("certify cohort B");
    let t2 = certify(&crit, &alt_b, b"salt-1", DEFAULT_DEMO_KEY.as_bytes(), None)
        .expect("certify alt cohort B");

    assert_eq!(t1.summary, t2.summary);
    assert_eq!(t1.triage_decision, TriageDecision::ScheduleFollowUp);
    assert_eq!(t1.triage_decision, t2.triage_decision);
    assert_ne!(
        t1.commitment, t2.commitment,
        "binding commitment must distinguish changed local state"
    );
}

#[test]
fn verify_checks_without_records_and_rejects_forgery() {
    let crit = default_gp_criteria();
    let (_, cohort_c) = &synthetic_gp_cohorts()[2];
    let key = b"clinic-attestation-key-test";
    let salt = b"batch-salt-c";

    let triple = certify(&crit, cohort_c, salt, key, None).expect("certify clinic C");
    assert_eq!(
        triple.summary,
        CohortSummary {
            total_records: 4,
            routine_count: 1,
            follow_up_count: 1,
            urgent_count: 2,
        }
    );
    assert_eq!(triple.triage_decision, TriageDecision::ImmediateEscalation);

    // 1. Verifier checks WITHOUT seeing `cohort_c`.
    let rep = verify(&crit, &triple, key, Some(GENESIS_PREV_DIGEST));
    assert!(rep.valid, "honest triple must verify: {}", rep.status);
    assert!(!rep.opening_checked);

    // 2. Wrong key fails.
    assert!(!verify(&crit, &triple, b"wrong-key", None).valid);

    // 3. Wrong criteria fails.
    let mut altered_crit = crit;
    altered_crit.urgent_systolic = 175;
    assert!(!verify(&altered_crit, &triple, key, None).valid);

    // 4. Tampering with summary (suppressing urgent cases) fails.
    let mut forged = triple.clone();
    forged.summary.urgent_count = 0;
    forged.summary.routine_count += 2;
    forged.triage_decision = forged.summary.triage_decision();
    assert!(!verify(&crit, &forged, key, None).valid);

    // 5. Spot-audit opening check passes on original records and fails on altered records.
    let open_ok = verify_with_opening(&crit, &triple, cohort_c, salt, key, None);
    assert!(open_ok.valid && open_ok.opening_checked);

    let mut altered_records = cohort_c.clone();
    altered_records[0].systolic_mmhg = 120;
    let open_bad = verify_with_opening(&crit, &triple, &altered_records, salt, key, None);
    assert!(!open_bad.valid);
}

#[test]
fn append_only_verified_ledger_enforces_hash_chain() {
    let crit = default_gp_criteria();
    let cohorts = synthetic_gp_cohorts();
    let key = b"swarm-ledger-key";

    let mut triples = Vec::new();
    let mut prev = GENESIS_PREV_DIGEST.to_owned();
    for (name, records) in &cohorts {
        let t = certify(&crit, records, name.as_bytes(), key, Some(&prev)).expect("certify");
        prev = hex_encode(&triple_digest(&t).expect("digest"));
        triples.push(t);
    }

    let verified_summaries = verify_log(&crit, &triples, key).expect("ledger verifies");
    assert_eq!(verified_summaries.len(), 3);
    assert_eq!(verified_summaries[0], compress_cohort(&crit, &cohorts[0].1));
    assert_eq!(verified_summaries[1], compress_cohort(&crit, &cohorts[1].1));
    assert_eq!(verified_summaries[2], compress_cohort(&crit, &cohorts[2].1));

    // Deleting an intermediate entry breaks the hash chain.
    let truncated = vec![triples[0].clone(), triples[2].clone()];
    assert!(verify_log(&crit, &truncated, key).is_err());
}

#[test]
fn gp_synthetic_demo_end_to_end() {
    let demo = run_gp_synthetic_demo(DEFAULT_DEMO_KEY.as_bytes()).expect("gp demo");
    assert!(demo.ledger_verified_without_records);
    assert!(demo.tampered_urgent_count_rejected);
    assert_eq!(demo.clinic_triples.len(), 3);
    assert_eq!(
        demo.clinic_triples[0].1.triage_decision,
        TriageDecision::NoAction
    );
    assert_eq!(
        demo.clinic_triples[1].1.triage_decision,
        TriageDecision::ScheduleFollowUp
    );
    assert_eq!(
        demo.clinic_triples[2].1.triage_decision,
        TriageDecision::ImmediateEscalation
    );
    assert_eq!(demo.aggregate_summary.total_records, 13);
    assert_eq!(demo.aggregate_summary.routine_count, 7);
    assert_eq!(demo.aggregate_summary.follow_up_count, 4);
    assert_eq!(demo.aggregate_summary.urgent_count, 2);
}

#[test]
fn cli_certify_verify_and_gp_demo_roundtrip() {
    let tmp_dir =
        std::env::temp_dir().join(format!("honour_swarm_cli_test_{}", std::process::id()));
    fs::create_dir_all(&tmp_dir).expect("create temp dir");

    let crit = default_gp_criteria();
    let (_, cohort_c) = &synthetic_gp_cohorts()[2];
    let bundle = CertifyBundle {
        criteria: crit,
        records: cohort_c.clone(),
    };

    let bundle_path = tmp_dir.join("local_synthetic_records.json");
    let crit_path = tmp_dir.join("declared_criteria.json");
    let triple_path = tmp_dir.join("emitted_triple.json");

    fs::write(
        &bundle_path,
        serde_json::to_string_pretty(&bundle).expect("encode bundle"),
    )
    .expect("write bundle");
    fs::write(
        &crit_path,
        serde_json::to_string_pretty(&crit).expect("encode criteria"),
    )
    .expect("write criteria");

    // Local agent runs `swarm certify` on local synthetic records.
    let cert_out = Command::new(env!("CARGO_BIN_EXE_swarm"))
        .args([
            "certify",
            "--input",
            bundle_path.to_str().expect("bundle path"),
            "--out",
            triple_path.to_str().expect("triple path"),
            "--salt",
            "cli-test-salt",
            "--key",
            "cli-test-key",
        ])
        .output()
        .expect("run swarm certify");
    assert!(
        cert_out.status.success(),
        "certify failed: {}",
        String::from_utf8_lossy(&cert_out.stderr)
    );

    // Ensure emitted triple contains NO raw record fields (like `nuisance_tag` or `systolic_mmhg`).
    let triple_text = fs::read_to_string(&triple_path).expect("read emitted triple");
    assert!(!triple_text.contains("nuisance_tag"));
    assert!(!triple_text.contains("systolic_mmhg"));
    let parsed_triple: SignalTriple =
        serde_json::from_str(&triple_text).expect("parse emitted triple");
    assert_eq!(parsed_triple.summary.urgent_count, 2);

    // Verifier runs `swarm verify` WITHOUT access to `local_synthetic_records.json`.
    let ver_out = Command::new(env!("CARGO_BIN_EXE_swarm"))
        .args([
            "verify",
            "--criteria",
            crit_path.to_str().expect("crit path"),
            "--triple",
            triple_path.to_str().expect("triple path"),
            "--key",
            "cli-test-key",
        ])
        .output()
        .expect("run swarm verify");
    assert!(
        ver_out.status.success(),
        "verify failed: {}",
        String::from_utf8_lossy(&ver_out.stderr)
    );
    let report: VerifyReport = serde_json::from_slice(&ver_out.stdout).expect("parse report");
    assert!(report.valid);
    assert!(!report.opening_checked);

    // Optional spot-audit with `--opening` also passes.
    let open_out = Command::new(env!("CARGO_BIN_EXE_swarm"))
        .args([
            "verify",
            "--criteria",
            crit_path.to_str().expect("crit path"),
            "--triple",
            triple_path.to_str().expect("triple path"),
            "--opening",
            bundle_path.to_str().expect("bundle path"),
            "--salt",
            "cli-test-salt",
            "--key",
            "cli-test-key",
        ])
        .output()
        .expect("run swarm verify --opening");
    assert!(open_out.status.success());
    let open_rep: VerifyReport =
        serde_json::from_slice(&open_out.stdout).expect("parse opening report");
    assert!(open_rep.valid && open_rep.opening_checked);

    // Tampered triple must fail `swarm verify` with non-zero exit code.
    let mut bad_triple = parsed_triple;
    bad_triple.summary.urgent_count = 0;
    bad_triple.summary.routine_count += 2;
    bad_triple.triage_decision = bad_triple.summary.triage_decision();
    let bad_path = tmp_dir.join("tampered_triple.json");
    fs::write(
        &bad_path,
        serde_json::to_string_pretty(&bad_triple).expect("encode tampered"),
    )
    .expect("write tampered");
    let bad_out = Command::new(env!("CARGO_BIN_EXE_swarm"))
        .args([
            "verify",
            "--criteria",
            crit_path.to_str().expect("crit path"),
            "--triple",
            bad_path.to_str().expect("bad path"),
            "--key",
            "cli-test-key",
        ])
        .output()
        .expect("run swarm verify on tampered");
    assert!(!bad_out.status.success());

    // `swarm gp-demo` exits 0 and emits valid JSON.
    let demo_out = Command::new(env!("CARGO_BIN_EXE_swarm"))
        .args(["gp-demo"])
        .output()
        .expect("run swarm gp-demo");
    assert!(
        demo_out.status.success(),
        "gp-demo failed: {}",
        String::from_utf8_lossy(&demo_out.stderr)
    );

    let _ = fs::remove_dir_all(&tmp_dir);
}
