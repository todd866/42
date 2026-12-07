//! Exact Rust mirror of `Unification.Anthro.Swarm.CertifiedCompression`, plus
//! SHA-256 commitment / certified-triple generation & verification and a worked
//! GP-style screening example on purely synthetic integer records.
//!
//! **Cryptographic boundary (see RESULTS.md for full literature citations):**
//! Commitments use salted binary SHA-256 Merkle roots via `crate::sha256_ref` (a clearly
//! labelled std-only FIPS 180-4 reference implementation). Verification without the raw
//! records uses keyed HMAC-SHA256 attestation modeling an attested local certifier / TEE;
//! removing that trust assumption against a malicious local prover requires verifiable
//! computation / zk-SNARKs (stated as future work, not implemented here).

use crate::rational::Rat;
use crate::sha256_ref::{ct_eq, hex_decode_32, hex_encode, hmac_sha256, sha256};
use serde::{Deserialize, Serialize};

/// Protocol version embedded in every certified triple.
pub const PROTOCOL_VERSION: &str = "honour-swarm-cert-v1";

/// Identifier of the Lean-defined deterministic compression function `C = compressCohort`.
pub const ALGORITHM_ID: &str = "compress_cohort_v1";

/// Clearly labelled deterministic demo attestation key used when `--key` is omitted.
pub const DEFAULT_DEMO_KEY: &str = "honour-swarm-demo-attestation-key-v1";

/// Genesis previous-triple digest (`64` zero hex chars) for the first entry in a chain.
pub const GENESIS_PREV_DIGEST: &str =
    "0000000000000000000000000000000000000000000000000000000000000000";

/// Risk tier assigned to a single synthetic screening record (`CertifiedCompression.RiskTier`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum RiskTier {
    /// Routine synthetic record below follow-up and urgent thresholds.
    Routine,
    /// Actionable synthetic record meeting follow-up screening criteria.
    FollowUp,
    /// High-priority synthetic record meeting urgent escalation thresholds.
    Urgent,
}

/// Cohort-level triage decision derived solely from `CohortSummary`
/// (`CertifiedCompression.TriageDecision`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum TriageDecision {
    /// No actionable synthetic records in the batch.
    NoAction,
    /// One or more follow-up records and zero urgent records.
    ScheduleFollowUp,
    /// At least one urgent synthetic record requiring escalation.
    ImmediateEscalation,
}

/// Declared screening criteria (`CertifiedCompression.ScreeningCriteria`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct ScreeningCriteria {
    /// Minimum age threshold (years) for follow-up screening.
    pub min_age: u64,
    /// Minimum systolic BP threshold (mmHg) for follow-up screening.
    pub min_systolic: u64,
    /// Minimum lab biomarker threshold (scaled by 10, e.g. 65 = 6.5) for follow-up.
    pub min_biomarker_x10: u64,
    /// Minimum synthetic risk-factor count for follow-up screening.
    pub min_risk_flags: u64,
    /// Urgent systolic BP threshold (mmHg) triggering immediate escalation.
    pub urgent_systolic: u64,
    /// Urgent lab biomarker threshold (scaled by 10) triggering immediate escalation.
    pub urgent_biomarker_x10: u64,
}

/// A purely synthetic local screening record (`CertifiedCompression.ScreeningRecord`).
/// `nuisance_tag` models irrelevant local chart details discarded by `C`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct ScreeningRecord {
    /// Synthetic age in years.
    pub age_years: u64,
    /// Synthetic systolic blood pressure in mmHg.
    pub systolic_mmhg: u64,
    /// Synthetic biomarker scaled by 10.
    pub biomarker_x10: u64,
    /// Synthetic count of risk flags.
    pub risk_flags: u64,
    /// Irrelevant local detail (must be discarded by `compress_cohort`).
    pub nuisance_tag: u64,
}

/// Compact deterministic summary emitted for a batch (`CertifiedCompression.CohortSummary`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default, Serialize, Deserialize)]
pub struct CohortSummary {
    /// Total number of records in the local batch.
    pub total_records: u64,
    /// Number of records classified as `RiskTier::Routine`.
    pub routine_count: u64,
    /// Number of records classified as `RiskTier::FollowUp`.
    pub follow_up_count: u64,
    /// Number of records classified as `RiskTier::Urgent`.
    pub urgent_count: u64,
}

impl CohortSummary {
    /// Number of actionable records (`follow_up_count + urgent_count`).
    pub const fn actionable_count(self) -> u64 {
        self.follow_up_count + self.urgent_count
    }

    /// Declared triage decision computed purely from this summary (`triageOfSummary`).
    pub const fn triage_decision(self) -> TriageDecision {
        if self.urgent_count > 0 {
            TriageDecision::ImmediateEscalation
        } else if self.follow_up_count > 0 {
            TriageDecision::ScheduleFollowUp
        } else {
            TriageDecision::NoAction
        }
    }

    /// Componentwise sum of two summaries (`CohortSummary.add`).
    pub const fn add(self, other: Self) -> Self {
        Self {
            total_records: self.total_records + other.total_records,
            routine_count: self.routine_count + other.routine_count,
            follow_up_count: self.follow_up_count + other.follow_up_count,
            urgent_count: self.urgent_count + other.urgent_count,
        }
    }

    /// Check partition conservation (`routine + follow_up + urgent == total`).
    pub const fn counts_conserved(self) -> bool {
        self.routine_count + self.follow_up_count + self.urgent_count == self.total_records
    }
}

/// Exact mirror of `CertifiedCompression.classifyRecord` (ignores `nuisance_tag`).
pub const fn classify_record(crit: &ScreeningCriteria, r: &ScreeningRecord) -> RiskTier {
    if r.systolic_mmhg >= crit.urgent_systolic || r.biomarker_x10 >= crit.urgent_biomarker_x10 {
        RiskTier::Urgent
    } else if r.age_years >= crit.min_age
        && (r.systolic_mmhg >= crit.min_systolic
            || r.biomarker_x10 >= crit.min_biomarker_x10
            || r.risk_flags >= crit.min_risk_flags)
    {
        RiskTier::FollowUp
    } else {
        RiskTier::Routine
    }
}

/// Exact mirror of Lean's deterministic compression `C = compressCohort`.
pub fn compress_cohort(crit: &ScreeningCriteria, records: &[ScreeningRecord]) -> CohortSummary {
    let mut acc = CohortSummary::default();
    for r in records {
        acc.total_records += 1;
        match classify_record(crit, r) {
            RiskTier::Routine => acc.routine_count += 1,
            RiskTier::FollowUp => acc.follow_up_count += 1,
            RiskTier::Urgent => acc.urgent_count += 1,
        }
    }
    acc
}

/// Canonical SHA-256 digest of declared `ScreeningCriteria`.
pub fn criteria_digest(crit: &ScreeningCriteria) -> [u8; 32] {
    let mut buf = Vec::with_capacity(14 + 6 * 8);
    buf.extend_from_slice(b"hs-criteria-v1");
    for v in [
        crit.min_age,
        crit.min_systolic,
        crit.min_biomarker_x10,
        crit.min_risk_flags,
        crit.urgent_systolic,
        crit.urgent_biomarker_x10,
    ] {
        buf.extend_from_slice(&v.to_be_bytes());
    }
    sha256(&buf)
}

fn canonical_summary_bytes(s: &CohortSummary) -> [u8; 32] {
    let mut out = [0u8; 32];
    out[0..8].copy_from_slice(&s.total_records.to_be_bytes());
    out[8..16].copy_from_slice(&s.routine_count.to_be_bytes());
    out[16..24].copy_from_slice(&s.follow_up_count.to_be_bytes());
    out[24..32].copy_from_slice(&s.urgent_count.to_be_bytes());
    out
}

fn record_leaf_digest(index: usize, r: &ScreeningRecord, salt: &[u8]) -> [u8; 32] {
    let mut buf = Vec::with_capacity(12 + 6 * 8 + 8 + salt.len());
    buf.extend_from_slice(b"hs-record-v1");
    buf.extend_from_slice(&(index as u64).to_be_bytes());
    for v in [
        r.age_years,
        r.systolic_mmhg,
        r.biomarker_x10,
        r.risk_flags,
        r.nuisance_tag,
    ] {
        buf.extend_from_slice(&v.to_be_bytes());
    }
    buf.extend_from_slice(&(salt.len() as u64).to_be_bytes());
    buf.extend_from_slice(salt);
    sha256(&buf)
}

fn merkle_root(leaves: &[[u8; 32]]) -> [u8; 32] {
    if leaves.is_empty() {
        return sha256(b"hs-merkle-empty-v1");
    }
    let mut level = leaves.to_vec();
    while level.len() > 1 {
        let mut next = Vec::with_capacity(level.len().div_ceil(2));
        let mut i = 0;
        while i < level.len() {
            let left = level[i];
            let right = if i + 1 < level.len() {
                level[i + 1]
            } else {
                left
            };
            let mut node = Vec::with_capacity(16 + 64);
            node.extend_from_slice(b"hs-merkle-node-v1");
            node.extend_from_slice(&left);
            node.extend_from_slice(&right);
            next.push(sha256(&node));
            i += 2;
        }
        level = next;
    }
    level[0]
}

/// Compute the salted SHA-256 Merkle commitment to `(criteria, records, salt)`.
pub fn commit_cohort(
    crit: &ScreeningCriteria,
    records: &[ScreeningRecord],
    salt: &[u8],
) -> [u8; 32] {
    let leaves: Vec<[u8; 32]> = records
        .iter()
        .enumerate()
        .map(|(i, r)| record_leaf_digest(i, r, salt))
        .collect();
    let root = merkle_root(&leaves);
    let c_dig = criteria_digest(crit);
    let mut buf = Vec::with_capacity(12 + 32 + 32 + 8);
    buf.extend_from_slice(b"hs-commit-v1");
    buf.extend_from_slice(&root);
    buf.extend_from_slice(&c_dig);
    buf.extend_from_slice(&(records.len() as u64).to_be_bytes());
    sha256(&buf)
}

fn compute_attestation_mac(
    key: &[u8],
    commitment: &[u8; 32],
    crit_digest: &[u8; 32],
    summary: &CohortSummary,
    prev_digest: &[u8; 32],
) -> [u8; 32] {
    let sum_bytes = canonical_summary_bytes(summary);
    let mut msg = Vec::with_capacity(128 + PROTOCOL_VERSION.len() + ALGORITHM_ID.len());
    msg.extend_from_slice(b"hs-cert-v1");
    msg.extend_from_slice(&(PROTOCOL_VERSION.len() as u64).to_be_bytes());
    msg.extend_from_slice(PROTOCOL_VERSION.as_bytes());
    msg.extend_from_slice(&(ALGORITHM_ID.len() as u64).to_be_bytes());
    msg.extend_from_slice(ALGORITHM_ID.as_bytes());
    msg.extend_from_slice(commitment);
    msg.extend_from_slice(crit_digest);
    msg.extend_from_slice(&sum_bytes);
    msg.extend_from_slice(prev_digest);
    hmac_sha256(key, &msg)
}

/// Certificate accompanying `(commitment, summary)` so a verifier can check the triple
/// without accessing the raw records.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Certificate {
    /// Protocol identifier (`PROTOCOL_VERSION`).
    pub protocol_version: String,
    /// Deterministic compression algorithm identifier (`ALGORITHM_ID`).
    pub algorithm_id: String,
    /// Hex-encoded SHA-256 digest of the declared screening criteria.
    pub criteria_digest: String,
    /// Number of upstream records covered by the commitment.
    pub record_count: u64,
    /// Hex-encoded SHA-256 digest of the previous triple in an append-only swarm log.
    pub prev_triple_digest: String,
    /// Hex-encoded HMAC-SHA256 attestation tag over `(commitment, criteria_digest, summary, prev_triple_digest)`.
    pub attestation_mac: String,
}

/// Certified signal triple `(commitment, summary, certificate)` matching Lean's `SignalTriple`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SignalTriple {
    /// Hex-encoded SHA-256 Merkle commitment to the local upstream record batch.
    pub commitment: String,
    /// Deterministic compressed summary `C(criteria, records)`.
    pub summary: CohortSummary,
    /// Declared cohort triage decision derived from `summary`.
    pub triage_decision: TriageDecision,
    /// Checkable certificate authenticating `(commitment, summary)` against declared criteria.
    pub certificate: Certificate,
}

/// Input bundle for `swarm certify`: declared criteria plus local synthetic records.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CertifyBundle {
    /// Declared screening criteria.
    pub criteria: ScreeningCriteria,
    /// Local synthetic records (never transmitted to the verifier).
    pub records: Vec<ScreeningRecord>,
}

/// Verification report returned by `verify` / `verify_with_opening`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct VerifyReport {
    /// Whether all cryptographic and structural checks passed.
    pub valid: bool,
    /// Human-readable reason if invalid, or `"ok"` when valid.
    pub status: String,
    /// Hex-encoded digest of this triple (used as `prev_triple_digest` for the next log entry).
    pub triple_digest: String,
    /// Verified summary if valid.
    pub summary: CohortSummary,
    /// Verified triage decision if valid.
    pub triage_decision: TriageDecision,
    /// Whether an optional raw-record opening was also cross-checked.
    pub opening_checked: bool,
}

/// Compute the canonical SHA-256 digest of a `SignalTriple` for append-only hash chaining.
pub fn triple_digest(triple: &SignalTriple) -> Result<[u8; 32], String> {
    let comm = hex_decode_32(&triple.commitment)?;
    let mac = hex_decode_32(&triple.certificate.attestation_mac)?;
    let sum_bytes = canonical_summary_bytes(&triple.summary);
    let mut buf = Vec::with_capacity(12 + 32 + 32 + 32);
    buf.extend_from_slice(b"hs-triple-v1");
    buf.extend_from_slice(&comm);
    buf.extend_from_slice(&sum_bytes);
    buf.extend_from_slice(&mac);
    Ok(sha256(&buf))
}

/// Commit to `records`, apply deterministic compression `C = compress_cohort`, and emit a
/// certified `SignalTriple` containing NO raw records.
pub fn certify(
    criteria: &ScreeningCriteria,
    records: &[ScreeningRecord],
    salt: &[u8],
    key: &[u8],
    prev_triple_digest: Option<&str>,
) -> Result<SignalTriple, String> {
    let prev_hex = prev_triple_digest.unwrap_or(GENESIS_PREV_DIGEST);
    let prev_bytes = hex_decode_32(prev_hex)?;
    let comm_bytes = commit_cohort(criteria, records, salt);
    let crit_bytes = criteria_digest(criteria);
    let summary = compress_cohort(criteria, records);
    let triage_decision = summary.triage_decision();
    let mac_bytes = compute_attestation_mac(key, &comm_bytes, &crit_bytes, &summary, &prev_bytes);

    Ok(SignalTriple {
        commitment: hex_encode(&comm_bytes),
        summary,
        triage_decision,
        certificate: Certificate {
            protocol_version: PROTOCOL_VERSION.to_owned(),
            algorithm_id: ALGORITHM_ID.to_owned(),
            criteria_digest: hex_encode(&crit_bytes),
            record_count: summary.total_records,
            prev_triple_digest: hex_encode(&prev_bytes),
            attestation_mac: hex_encode(&mac_bytes),
        },
    })
}

/// Verify a `SignalTriple` against declared `criteria` **without** the raw records.
pub fn verify(
    criteria: &ScreeningCriteria,
    triple: &SignalTriple,
    key: &[u8],
    expected_prev_digest: Option<&str>,
) -> VerifyReport {
    let fail = |msg: &str| VerifyReport {
        valid: false,
        status: msg.to_owned(),
        triple_digest: String::new(),
        summary: triple.summary,
        triage_decision: triple.triage_decision,
        opening_checked: false,
    };

    if triple.certificate.protocol_version != PROTOCOL_VERSION {
        return fail("unsupported protocol_version");
    }
    if triple.certificate.algorithm_id != ALGORITHM_ID {
        return fail("unsupported algorithm_id");
    }
    if !triple.summary.counts_conserved() {
        return fail("summary counts do not sum to total_records");
    }
    if triple.certificate.record_count != triple.summary.total_records {
        return fail("certificate record_count disagrees with summary total_records");
    }
    if triple.triage_decision != triple.summary.triage_decision() {
        return fail("triage_decision disagrees with deterministic triageOfSummary");
    }

    let expected_crit = criteria_digest(criteria);
    let Ok(claimed_crit) = hex_decode_32(&triple.certificate.criteria_digest) else {
        return fail("malformed criteria_digest hex");
    };
    if !ct_eq(&expected_crit, &claimed_crit) {
        return fail("criteria_digest mismatch");
    }

    let Ok(comm_bytes) = hex_decode_32(&triple.commitment) else {
        return fail("malformed commitment hex");
    };
    let Ok(prev_bytes) = hex_decode_32(&triple.certificate.prev_triple_digest) else {
        return fail("malformed prev_triple_digest hex");
    };
    if let Some(exp_prev_hex) = expected_prev_digest {
        let Ok(exp_prev) = hex_decode_32(exp_prev_hex) else {
            return fail("malformed expected_prev_digest hex");
        };
        if !ct_eq(&prev_bytes, &exp_prev) {
            return fail("prev_triple_digest chain mismatch");
        }
    }

    let Ok(claimed_mac) = hex_decode_32(&triple.certificate.attestation_mac) else {
        return fail("malformed attestation_mac hex");
    };
    let expected_mac = compute_attestation_mac(
        key,
        &comm_bytes,
        &expected_crit,
        &triple.summary,
        &prev_bytes,
    );
    if !ct_eq(&expected_mac, &claimed_mac) {
        return fail("attestation_mac verification failed (forged or wrong key)");
    }

    let Ok(td) = triple_digest(triple) else {
        return fail("failed computing triple digest");
    };

    VerifyReport {
        valid: true,
        status: "ok".to_owned(),
        triple_digest: hex_encode(&td),
        summary: triple.summary,
        triage_decision: triple.triage_decision,
        opening_checked: false,
    }
}

/// Optional spot-audit verification: checks the triple AND opens the raw records to verify
/// both SHA-256 commitment binding and exact recomputation of `C(criteria, records)`.
pub fn verify_with_opening(
    criteria: &ScreeningCriteria,
    triple: &SignalTriple,
    records: &[ScreeningRecord],
    salt: &[u8],
    key: &[u8],
    expected_prev_digest: Option<&str>,
) -> VerifyReport {
    let mut report = verify(criteria, triple, key, expected_prev_digest);
    if !report.valid {
        return report;
    }
    let recomputed_comm = commit_cohort(criteria, records, salt);
    let Ok(claimed_comm) = hex_decode_32(&triple.commitment) else {
        report.valid = false;
        report.status = "malformed commitment hex".to_owned();
        return report;
    };
    if !ct_eq(&recomputed_comm, &claimed_comm) {
        report.valid = false;
        report.status = "opening commitment mismatch (binding violation)".to_owned();
        return report;
    }
    let recomputed_summary = compress_cohort(criteria, records);
    if recomputed_summary != triple.summary {
        report.valid = false;
        report.status = "opening summary disagrees with compress_cohort".to_owned();
        return report;
    }
    report.opening_checked = true;
    report
}

/// Verify a hash-chained append-only swarm ledger of certified triples **without** raw records.
pub fn verify_log(
    criteria: &ScreeningCriteria,
    triples: &[SignalTriple],
    key: &[u8],
) -> Result<Vec<CohortSummary>, String> {
    let mut expected_prev = GENESIS_PREV_DIGEST.to_owned();
    let mut summaries = Vec::with_capacity(triples.len());
    for (idx, triple) in triples.iter().enumerate() {
        let rep = verify(criteria, triple, key, Some(&expected_prev));
        if !rep.valid {
            return Err(format!("ledger entry {idx} invalid: {}", rep.status));
        }
        expected_prev = rep.triple_digest;
        summaries.push(rep.summary);
    }
    Ok(summaries)
}

/* ---------- Golden-vector evaluation matching Lean's `export_lean_goldens.lean` ---------- */

/// Input for a certified-compression Lean golden vector check.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CertifiedCompressionGoldenInput {
    /// Declared screening criteria.
    pub criteria: ScreeningCriteria,
    /// Synthetic screening records.
    pub records: Vec<ScreeningRecord>,
    /// Alternative nuisance tags (same length as `records`) to test invariance.
    pub alt_nuisance_tags: Vec<u64>,
    /// Low-type wage in the signalling game.
    pub wage_low: Rat,
    /// High-type wage in the signalling game.
    pub wage_high: Rat,
    /// Honest certification cost `cCert` (0 for zero-cost separation).
    pub cert_cost: Rat,
    /// Attempt/audit penalty `cAttempt` deterring `.low` forgery under `ε`-binding.
    pub attempt_penalty: Rat,
    /// Statistical collision bound `ε` (`EpsBinding`).
    pub eps_binding: Rat,
    /// Exact rational prior on the declared `Region`.
    pub region_probs: Vec<Rat>,
    /// Exact rational prior on the discarded `Nuisance`.
    pub nuisance_probs: Vec<Rat>,
}

/// Output for a certified-compression Lean golden vector check.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CertifiedCompressionGoldenOutput {
    /// Exact deterministic compressed summary `compress_cohort`.
    pub summary: CohortSummary,
    /// Actionable count (`follow_up_count + urgent_count`).
    pub actionable_count: u64,
    /// Declared triage decision derived from `summary`.
    pub triage_decision: TriageDecision,
    /// Whether changing all `nuisance_tag` fields leaves `summary` identically unchanged.
    pub nuisance_invariant: bool,
    /// Whether `routine + follow_up + urgent == total_records == records.len()`.
    pub counts_conserved: bool,
    /// Whether honest certified emission separates at `cert_cost < wage_high - wage_low`.
    pub separation_holds: bool,
    /// Whether `eps_binding * (wage_high - wage_low) < attempt_penalty`.
    pub eps_binding_deters_forgery: bool,
    /// Shannon entropy `H(Region)` in nats.
    pub region_entropy_nats: f64,
    /// Shannon entropy `H(Nuisance)` in nats.
    pub nuisance_entropy_nats: f64,
    /// Raw product entropy `H(Region × Nuisance) = H(Region) + H(Nuisance)` in nats.
    pub raw_entropy_nats: f64,
    /// Raw signal concentration fraction `H(Region) / H(Raw)`.
    pub raw_signal_density: f64,
    /// Compressed signal concentration fraction (`1.0` when `H(Region) > 0`, else `0.0`).
    pub compressed_signal_density: f64,
}

fn shannon_entropy_nats(probs: &[Rat]) -> Result<f64, String> {
    if probs.is_empty() {
        return Err("probability distribution must be nonempty".to_owned());
    }
    let mut sum = Rat::ZERO;
    let mut ent = 0.0f64;
    for &p in probs {
        let p = p.normalized()?;
        if p < Rat::ZERO {
            return Err("probabilities must be nonnegative".to_owned());
        }
        sum = sum + p;
        let pf = p.to_f64();
        if pf > 0.0 {
            ent -= pf * pf.ln();
        }
    }
    if sum != Rat::ONE {
        return Err(format!(
            "probabilities must sum to 1, got {}/{}",
            sum.num, sum.den
        ));
    }
    Ok(ent)
}

/// Evaluate a Lean golden vector for `Unification.Anthro.Swarm.CertifiedCompression`.
pub fn evaluate_golden(
    input: &CertifiedCompressionGoldenInput,
) -> Result<CertifiedCompressionGoldenOutput, String> {
    if input.alt_nuisance_tags.len() != input.records.len() {
        return Err("alt_nuisance_tags and records must have equal length".to_owned());
    }
    let wage_low = input.wage_low.normalized()?;
    let wage_high = input.wage_high.normalized()?;
    let cert_cost = input.cert_cost.normalized()?;
    let attempt_penalty = input.attempt_penalty.normalized()?;
    let eps_binding = input.eps_binding.normalized()?;

    let summary = compress_cohort(&input.criteria, &input.records);
    let alt_records: Vec<ScreeningRecord> = input
        .records
        .iter()
        .zip(&input.alt_nuisance_tags)
        .map(|(r, &tag)| ScreeningRecord {
            nuisance_tag: tag,
            ..*r
        })
        .collect();
    let alt_summary = compress_cohort(&input.criteria, &alt_records);

    let wage_gap = wage_high - wage_low;
    let separation_holds = wage_low < wage_high && cert_cost < wage_gap;
    let eps_binding_deters_forgery = eps_binding * wage_gap < attempt_penalty;

    let region_entropy_nats = shannon_entropy_nats(&input.region_probs)?;
    let nuisance_entropy_nats = shannon_entropy_nats(&input.nuisance_probs)?;
    let raw_entropy_nats = region_entropy_nats + nuisance_entropy_nats;
    let raw_signal_density = if raw_entropy_nats > 0.0 {
        region_entropy_nats / raw_entropy_nats
    } else {
        0.0
    };
    let compressed_signal_density = if region_entropy_nats > 0.0 { 1.0 } else { 0.0 };

    Ok(CertifiedCompressionGoldenOutput {
        summary,
        actionable_count: summary.actionable_count(),
        triage_decision: summary.triage_decision(),
        nuisance_invariant: summary == alt_summary,
        counts_conserved: summary.counts_conserved()
            && summary.total_records == input.records.len() as u64,
        separation_holds,
        eps_binding_deters_forgery,
        region_entropy_nats,
        nuisance_entropy_nats,
        raw_entropy_nats,
        raw_signal_density,
        compressed_signal_density,
    })
}

/* ---------- Worked GP-style synthetic-records screening example (NO real patient data) ---------- */

/// Standard synthetic screening rubric for the GP-style worked example.
pub const fn default_gp_criteria() -> ScreeningCriteria {
    ScreeningCriteria {
        min_age: 45,
        min_systolic: 140,
        min_biomarker_x10: 65,
        min_risk_flags: 2,
        urgent_systolic: 180,
        urgent_biomarker_x10: 90,
    }
}

/// Purely synthetic local clinic cohorts (fixed integer test fixtures; ZERO real patient data).
pub fn synthetic_gp_cohorts() -> Vec<(&'static str, Vec<ScreeningRecord>)> {
    vec![
        (
            "SYNTH-CLINIC-A",
            vec![
                ScreeningRecord {
                    age_years: 32,
                    systolic_mmhg: 118,
                    biomarker_x10: 52,
                    risk_flags: 0,
                    nuisance_tag: 10_001,
                },
                ScreeningRecord {
                    age_years: 41,
                    systolic_mmhg: 126,
                    biomarker_x10: 56,
                    risk_flags: 1,
                    nuisance_tag: 10_002,
                },
                ScreeningRecord {
                    age_years: 52,
                    systolic_mmhg: 124,
                    biomarker_x10: 54,
                    risk_flags: 0,
                    nuisance_tag: 10_003,
                },
                ScreeningRecord {
                    age_years: 29,
                    systolic_mmhg: 115,
                    biomarker_x10: 50,
                    risk_flags: 0,
                    nuisance_tag: 10_004,
                },
            ],
        ),
        (
            "SYNTH-CLINIC-B",
            vec![
                ScreeningRecord {
                    age_years: 58,
                    systolic_mmhg: 146,
                    biomarker_x10: 61,
                    risk_flags: 1,
                    nuisance_tag: 20_001,
                },
                ScreeningRecord {
                    age_years: 49,
                    systolic_mmhg: 128,
                    biomarker_x10: 68,
                    risk_flags: 0,
                    nuisance_tag: 20_002,
                },
                ScreeningRecord {
                    age_years: 63,
                    systolic_mmhg: 132,
                    biomarker_x10: 59,
                    risk_flags: 3,
                    nuisance_tag: 20_003,
                },
                ScreeningRecord {
                    age_years: 36,
                    systolic_mmhg: 145,
                    biomarker_x10: 55,
                    risk_flags: 1,
                    nuisance_tag: 20_004,
                },
                ScreeningRecord {
                    age_years: 51,
                    systolic_mmhg: 122,
                    biomarker_x10: 57,
                    risk_flags: 1,
                    nuisance_tag: 20_005,
                },
            ],
        ),
        (
            "SYNTH-CLINIC-C",
            vec![
                ScreeningRecord {
                    age_years: 67,
                    systolic_mmhg: 186,
                    biomarker_x10: 72,
                    risk_flags: 2,
                    nuisance_tag: 30_001,
                },
                ScreeningRecord {
                    age_years: 54,
                    systolic_mmhg: 138,
                    biomarker_x10: 94,
                    risk_flags: 1,
                    nuisance_tag: 30_002,
                },
                ScreeningRecord {
                    age_years: 47,
                    systolic_mmhg: 144,
                    biomarker_x10: 60,
                    risk_flags: 0,
                    nuisance_tag: 30_003,
                },
                ScreeningRecord {
                    age_years: 39,
                    systolic_mmhg: 120,
                    biomarker_x10: 53,
                    risk_flags: 0,
                    nuisance_tag: 30_004,
                },
            ],
        ),
    ]
}

/// Output of the end-to-end GP-style synthetic screening demonstration.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct GpDemoResult {
    /// Declared screening criteria shared by all local clinics and the auditor.
    pub criteria: ScreeningCriteria,
    /// Per-clinic certified triples emitted without raw synthetic records.
    pub clinic_triples: Vec<(String, SignalTriple)>,
    /// Whether the auditor verified the entire hash-chained swarm ledger without raw records.
    pub ledger_verified_without_records: bool,
    /// Whether tampering with Clinic C's urgent count (`2 -> 0`) was rejected by the verifier.
    pub tampered_urgent_count_rejected: bool,
    /// Total records across all synthetic cohorts.
    pub aggregate_summary: CohortSummary,
}

/// Execute the worked GP-style synthetic-records screening workflow.
pub fn run_gp_synthetic_demo(key: &[u8]) -> Result<GpDemoResult, String> {
    let criteria = default_gp_criteria();
    let cohorts = synthetic_gp_cohorts();

    let mut prev = GENESIS_PREV_DIGEST.to_owned();
    let mut clinic_triples = Vec::with_capacity(cohorts.len());
    let mut raw_triples = Vec::with_capacity(cohorts.len());
    let mut aggregate = CohortSummary::default();

    for (clinic_id, records) in &cohorts {
        let salt = format!("synthetic-salt-{clinic_id}");
        let triple = certify(&criteria, records, salt.as_bytes(), key, Some(&prev))?;
        let digest = hex_encode(&triple_digest(&triple)?);
        aggregate = aggregate.add(triple.summary);
        prev = digest;
        raw_triples.push(triple.clone());
        clinic_triples.push(((*clinic_id).to_owned(), triple));
    }

    // Verifier checks the entire hash-chained ledger WITHOUT ever seeing `cohorts`.
    let ledger_verified_without_records = verify_log(&criteria, &raw_triples, key).is_ok();

    // Tamper test: dishonest agent tries to suppress Clinic C's urgent cases without changing the MAC.
    let mut tampered = raw_triples[2].clone();
    tampered.summary.routine_count += tampered.summary.urgent_count;
    tampered.summary.urgent_count = 0;
    tampered.triage_decision = tampered.summary.triage_decision();
    let prev_for_c = raw_triples[2].certificate.prev_triple_digest.clone();
    let tampered_urgent_count_rejected =
        !verify(&criteria, &tampered, key, Some(&prev_for_c)).valid;

    Ok(GpDemoResult {
        criteria,
        clinic_triples,
        ledger_verified_without_records,
        tampered_urgent_count_rejected,
        aggregate_summary: aggregate,
    })
}
