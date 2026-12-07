# Honour Swarm and the Low-Dimensional Readout — Results Note

## 1. Formal Verification & Axiom Audit (Lean 4 / Mathlib)

Four modules live under `lean/Unification/Anthro/Swarm/` and are imported by `lean/FortyTwo.lean`, reusing `Unification.Anthro.Badge`, `Unification.Anthro.Nested`, `Unification.Anthro.ErrorManagement`, and `Unification.Signalling` (`Classical`, `SelfOpaque`, `Record`, `Resolution`, `ByResolution`).

| Module | Public theorems / lemmas | Total declarations (`collectAxioms`) | Axioms used |
| --- | ---: | ---: | --- |
| `Unification.Anthro.Swarm.Readout` | 29 | 80 | `propext`, `Classical.choice`, `Quot.sound` |
| `Unification.Anthro.Swarm.MissionCommand` | 15 | 66 | `propext`, `Classical.choice`, `Quot.sound` |
| `Unification.Anthro.Swarm.Veto` | 18 | 79 | `propext`, `Classical.choice`, `Quot.sound` |
| `Unification.Anthro.Swarm.CertifiedCompression` | 43 | 326 | `propext`, `Classical.choice`, `Quot.sound` |
| **Total** | **105** | **551** | **Standard axioms only (0 unexpected)** |

Key proved results:
1. **Dimension-limited readout (`Swarm.Readout`)**:
   - Finite-population law of total variance on `Nested`'s `Finpartition` (`variance_decomposition`, `group_verdict_mse_ge_withinVar`, `refinement_lowers_withinVar`).
   - Sharp `d`-feature MSE lower bound `readoutErrorFloor D d σy ρ ≤ subsetMse D σy ρ S` (`dimension_limited_readout_lower_bound`); at `d = 1` with `1 < (D + 1) * ρ²`, the reader uniquely selects the abstract group label (`low_dim_selects_group_verdict`) with individual MSE equal to the full within-group spread `(1 - ρ²) σy²`.
   - Strict fall in `d` (`readout_error_strictly_falls_in_d`) and full escape at `d = D + 1` (`high_dim_reader_escapes_bound`).
   - **Corollary (cost of banning noticing)**: forbidding the correlated group feature strictly increases MSE (`ban_noticing_strict_fixed_budget`, `ban_noticing_mask_penalty`, `ban_noticing_strict_unconstrained`) and strictly raises `ErrorManagement.expectedCost` / lowers accuracy (`ban_noticing_raises_emt_cost`, `ban_noticing_lowers_accuracy`) on every task where the feature is informative.
2. **Mission command & audit log (`Swarm.MissionCommand`)**:
   - Under faithful third-party visibility and `temptation < repCost`, an honour predicate over histories confines all best-response actions in unanticipated situations to `honourableActions code h s` (`best_response_mem_honourable`) and caps action entropy / trajectory rate by `log |S|` with predictability gain at least `log(n / (n - m))` via `Signalling.Record`, `Resolution`, and `ByResolution`.
   - Commander directives factor through `(intent, summary x)` (`commander_invariant_on_summary_fibers`, `commander_constant_on_ontology_partition`), keeping local job details inside `Finpartition` cells and bounding commander information by `log |Ont|` (`commander_summary_entropy_le_log_card`).
   - Cheap reputation forgery (`cForge < temptation`) breaks the honour bound (`forgery_breaks_honour_bound`); an uneditable `AppendOnlyLog` recovers the exact history (`appendOnlyLog_faithful`, `appendOnlyLog_prefix_preserved`) and restores both the action bound and the entropy ceiling (`appendOnlyLog_restores_honour_bound`, `appendOnlyLog_restores_entropy_bound`).
3. **Veto clause & commander accountability (`Swarm.Veto`)**:
   - Unsupervised swarm individual misclassification harm equals `Badge.misdirectedCost = (1 - q) * e * cFP` (`unsupervisedIndHarm_eq`).
   - Routing individual verdicts to the commander while letting agents act freely on general tasks weakly dominates BOTH a censored swarm and an unsupervised swarm (`stacked_dominates_both`, with strict dominance theorems and exact routing-cost thresholds `veto_routing_cost_thresholds`).
   - Under plausible deniability (`liabilityShare = 0`), any `cReview > 0` incentivizes skipping a socially optimal veto (`deniability_incentivizes_skipping_veto`). Full commander accountability (`liabilityShare = 1`) equates commander and social payoff (`full_accountability_removes_deniability_incentive`), removing the deniability incentive above the exact threshold `α* = cReview / ((1 - q) * (e - eCmd) * cFP)` (`partial_liability_threshold_iff`, `accountability_with_audit_log`).
4. **Certified compression as the signal (`Swarm.CertifiedCompression`, Part 2)**:
   - All cryptographic assumptions (`CommitmentBinding`, `EpsBinding`, `CertificateSound`, `SimulatableFromSummary`) are stated as explicit theorem arguments, never global axioms (zero `sorry`, zero `native_decide`).
   - **(a) Unforgeability & verifiability replacing cost**: under `CommitmentBinding` and `CertificateSound`, no agent can emit a valid triple `(S.commit x, y, π)` with `y ≠ S.compress x` (`unforgeable_summary_eq`, `cannot_forge_wrong_summary`, `cannot_forge_orphan_commitment`); under statistical `EpsBinding`, summary forgery probability is bounded by collision probability `≤ ε` (`forgery_prob_le_collision_prob`, `eps_binding_forgery_bound`). Whereas `Unification.Signalling.Classical.SpenceGrafen.equalCost_no_strict_separating` proves zero-cost classical signalling cannot separate (`unverified_zero_cost_no_separation`), binding + verification restores exact separation at **zero signalling cost** (`verified_signalling_separates_at_zero_cost`, `verified_separation_via_spence_grafen`, `eps_binding_expected_separation`) and conveys `shannonEntropy (push p S.compress)` nats across `Signalling.SelfOpaque` (`certified_compression_breaks_self_opacity`).
   - **(b) Auditor learns only `C(state)` yet can check it**: `auditCheck` verifies triples without `State` (`auditCheck_emit`, `auditCheck_valid_sound`), commander policies factor through `C(state)` (`verifiedCommander_invariant_on_fibers`), and accepted summary entropy is `H(C(State)) ≤ log |Summary|` (`auditor_accepted_summary_entropy_eq`, `auditor_accepted_summary_entropy_le_log_card`). Under simulator hiding (`SimulatableFromSummary`), `I(State; Triple) = I(Summary; Triple) ≤ H(C(State))` with exact equality `I(State; Triple) = H(C(State))` when the triple displays its summary (`simulatable_triple_mutualInfo_eq_exact_summary`). Conversely, `deterministic_binding_commitment_leaks_state` proves that a deterministic injective commitment alone leaks full `H(State)`, formalising why hiding randomness and zero-knowledge proofs are needed for full privacy.
   - **(c) Region concentration & declared-question sufficiency**: when `SufficientFor C Q` (`sufficientFor_iff_fiber_constant`), compressed decision rules attain Bayes-optimal expected loss (`sufficient_compression_zero_decision_loss`) and preserve 100% of `I(State; Q)` (`sufficient_compression_preserves_question_info`). On `Region × Nuisance` with independent prior `pR × pN`, projecting onto `Region` retains `H(Region)`, yields `I(Nuisance; C) = 0`, discards `H(Nuisance)`, and raises signal density per transmitted nat to `1` (`product_compression_concentrates_and_discards`, `region_signal_concentration_ratio`).
   - **(d) Verified-triple swarm reputation satisfies Part 1's audit-log condition**: `tripleLedgerAsAppendOnlyLog` directly instantiates Part 1's `MissionCommand.AppendOnlyLog`, inheriting faithfulness (`verified_reputation_faithful`), prefix preservation (`verified_reputation_prefix_preserved`), the honour action bound (`verified_reputation_restores_honour_bound`), and the entropy ceiling (`verified_reputation_restores_entropy_bound`). Without any section assumption, commitment-anchored verified triples recover the exact compressed history `xs.map S.compress` (`anchored_triples_recover_true_history`, `anchored_verified_reputation_enforces_honour`).
   - **Executable Lean compression `compressCohort`**: exact integer classification and cohort aggregation (`compressCohort_counts_sum`, `compressCohort_ignores_nuisance`, `compressCohort_sufficient_for_triage`, `compressCohort_append`).

## 2. Lean-to-Rust Golden Cross-Check

`rust/honour-swarm/scripts/export_lean_goldens.lean` imports all four Swarm Lean modules (`Readout`, `MissionCommand`, `Veto`, `CertifiedCompression`), proves rational-to-real cast lemmas linking the executable evaluators to the Lean definitions, and exports 18 golden cases (`readout`: 5, `mission-command`: 4, `veto`: 4, `certified-compression`: 5) to `tests/golden/honour_swarm_ref.json`.

`rust/honour-swarm/scripts/check-all.sh` verifies:
- live Lean export matches the checked-in JSON fixture byte-for-byte;
- `cargo test --offline -p honour-swarm` matches every reduced rational (`num`, `den`), boolean, summary count, triage decision, and integer exactly, and every entropy / signal-density float within `1e-12`;
- `cargo fmt --check` and `cargo clippy --offline --all-targets -- -D warnings` pass with zero warnings (`unsafe_code = "forbid"`, `missing_docs = "deny"`, `unwrap_used = "deny"`, `expect_used = "deny"`).

## 3. Multi-Agent Simulator (`swarm`) Results

Parameters for the default sweep (`results/sweep.csv`, `N = 24` agents, `D = 8` orthogonal individual-variation coordinates, `σy = 1.0`, `ρ = 0.7`, within-group spread `σw = 0.7141`, out-group overlap `q = 0.25`, `cFP = 2.0`, `eCmd = 0.02`, `steps = 1000` per configuration, deterministic seed `20261207`):

### Dimension sweep (`d = 1..9`)

![Dimension-limited readout and individual harm vs d](results/fig1_dimension_readout.png)

- Simulated general-task MSE tracks the Lean theoretical floor closely across every dimension (e.g., at `d = 1`: simulated `0.509` vs Lean `0.510` uncensored; `0.941` vs `0.936` censored).
- Banning noticing (`censored = true`) imposes a persistent MSE penalty of `0.426` (`d = 1..8`) and `0.490` (`d = 9`), matching `ρ² σy² - (1 - ρ²) σy² / D = 0.42625` and `ρ² σy² = 0.49`.
- At `d = 9 = D + 1`, the uncensored reader escapes the error bound completely (`MSE = 0.000`, `task_success = 1.000`, `individual_harm = 0.000`).

### Mechanism ablation at `d = 2`

![Mission command, audit log, and veto ablation](results/fig2_ablation_mission_veto.png)

| Regime (`d = 2`, `N = 24`) | Task success | Task MSE | Individual harm | Honour violation rate | Total social loss |
| --- | ---: | ---: | ---: | ---: | ---: |
| No honour, no veto | 0.651 | 0.450 | 0.445 | 1.000 | 1.895 |
| Honour without audit log (forgery) | 0.649 | 0.452 | 0.454 | 0.999 | 1.906 |
| Honour + audit log, unsupervised | 0.651 | 0.450 | 0.459 | 0.000 | 0.909 |
| Honour + audit log, no commander | 0.484 | 0.445 | 0.445 | 0.000 | 0.890 |
| Censored + veto | 0.459 | 0.876 | 0.031 | 0.000 | 0.957 |
| **Stacked (honour + audit + veto + cmd)** | **0.653** | **0.448** | **0.029** | **0.000** | **0.527** |

- Without an append-only audit log, reputation forgery collapses honour compliance from `> 99.99%` down to `0.07%` (violation rate `0.999`, matching the no-honour baseline).
- Removing the commander drops task success from `0.653` to `0.484` (loss of ontology-summary coordination) and leaves individual harm at `0.445`.
- The stacked architecture simultaneously beats the censored swarm on task success (`0.653` vs `0.459`) and beats the unsupervised swarm on individual misclassification harm (`0.029` vs `0.459`, a `15.9x` reduction), attaining the lowest total social loss (`0.527`).

### Veto dominance frontier and commander accountability transition

![Veto dominance frontier and commander accountability transition](results/fig3_accountability_dominance.png)

- Across all `d ∈ {1..9}`, the stacked veto architecture traces the upper-left dominance frontier over both the unsupervised and censored swarms.
- Sweeping commander liability share `α ∈ [0.0, 1.0]` at `d = 2` with review cost `cReview = 0.15` exhibits a sharp phase transition at the exact Lean threshold `α* = 0.15 / (0.4509 - 0.0300) ≈ 0.356`: for `α ≤ 0.3`, a deniable commander skips the veto (`individual_harm ≈ 0.45`, `total_social_loss ≈ 0.90`); for `α ≥ 0.4` through full accountability `α = 1.0`, the commander enforces the veto (`individual_harm ≈ 0.028`, `total_social_loss ≈ 0.62`).

## 4. Certified Compression CLI & Worked GP-Style Synthetic Screening Example (Part 2)

Because `crates/Cargo.lock` contains no vetted cryptographic hash crate (only `serde` / `serde_json`) and builds run offline, `rust/honour-swarm/src/sha256_ref.rs` provides a clearly labelled, pure-`std`, zero-`unsafe` reference implementation of **FIPS 180-4 SHA-256** and **RFC 2104 HMAC-SHA256**, verified by unit tests against official NIST FIPS 180-4 and RFC 4231 test vectors.

- **Commitments**: salted binary SHA-256 Merkle root over canonical per-record digests bound to the declared `criteria_digest` and batch length (`commit_cohort`).
- **Certificates & CLI pair**:
  - `swarm certify --input <bundle.json> --out <triple.json> [--salt SALT] [--key KEY] [--prev HEX]` runs `compress_cohort` locally on synthetic records and emits `(commitment, summary, triage_decision, certificate)` containing **zero raw record fields**.
  - `swarm verify --criteria <criteria.json> --triple <triple.json> [--key KEY] [--prev HEX]` checks protocol version, algorithm ID, count conservation, triage consistency, criteria digest, hash-chain linkage, and constant-time HMAC-SHA256 attestation **without accessing the raw records** (plus optional `--opening <bundle.json> --salt SALT` for spot-audit opening verification).
- **Worked GP-style example on purely synthetic records (`swarm gp-demo`, zero real patient data)**:
  Three synthetic clinic cohorts (`SYNTH-CLINIC-A/B/C`, 13 integer records total) are screened locally against declared thresholds (`min_age=45, min_systolic=140, min_biomarker_x10=65, min_risk_flags=2, urgent_systolic=180, urgent_biomarker_x10=90`) and hash-chained into an append-only swarm ledger:

| Synthetic clinic | Total | Routine | Follow-up | Urgent | Declared triage decision | Verified w/o records |
| --- | ---: | ---: | ---: | ---: | --- | --- |
| `SYNTH-CLINIC-A` | 4 | 4 | 0 | 0 | `no_action` | Yes (genesis) |
| `SYNTH-CLINIC-B` | 5 | 2 | 3 | 0 | `schedule_follow_up` | Yes (chained to A) |
| `SYNTH-CLINIC-C` | 4 | 1 | 1 | 2 | `immediate_escalation` | Yes (chained to B) |
| **Aggregate** | **13** | **7** | **4** | **2** | — | **Tamper (`urgent: 2 → 0`) rejected** |

## 5. Future Work: Stronger Privacy via Verifiable Computation & Zero-Knowledge Proofs

This reference implementation demonstrates the architecture cleanly under two explicit trust boundaries that full zero-knowledge proofs would remove:

1. **Untrusted local prover (removing shared-key / TEE attestation)**:
   Currently, `verify` checks `(commitment, summary, certificate)` without the raw records using symmetric keyed attestation (HMAC-SHA256), which models an attested local certifier or hardware enclave (e.g., TEE) running the Lean-verified `C`. Against a malicious local prover who controls the machine and holds the signing key, HMAC attestation alone cannot prevent certifying a fabricated summary for a committed state. Proving `∃ (records, salt), Commit(records, salt) = c ∧ C(criteria, records) = summary` without a trusted enclave or shared secret requires **non-interactive verifiable computation** and **zero-knowledge arguments of knowledge (zk-SNARKs / zk-STARKs)**, notably:
   - Goldwasser, Micali & Rackoff (1985/1989), *The Knowledge Complexity of Interactive Proof-Systems*, STOC 1985 / *SIAM J. Comput.* 18(1), 186–208 (foundations of zero-knowledge proofs);
   - Kilian (1992), *A Note on Efficient Zero-Knowledge Proofs and Arguments*, STOC 1992, and Micali (2000), *Computationally Sound Proofs*, *SIAM J. Comput.* 30(4), 1253–1298 (succinct arguments from PCPs and Merkle commitments);
   - Gennaro, Gentry & Parno (2010), *Non-Interactive Verifiable Computing: Outsourcing Computation to Untrusted Workers*, CRYPTO 2010;
   - Gennaro, Gentry, Parno & Raykova (2013), *Quadratic Span Programs and Succinct NIZKs without PCPs*, EUROCRYPT 2013, and Parno, Howell, Gentry & Raykova (2013), *Pinocchio: Nearly Practical Verifiable Computation*, IEEE S&P 2013;
   - Ben-Sasson, Chiesa, Tromer & Virza (2014), *Succinct Non-Interactive Zero Knowledge for a von Neumann Architecture*, USENIX Security 2014;
   - Groth (2016), *On the Size of Pairing-Based Non-interactive Arguments*, EUROCRYPT 2016 (constant-size pairing-based zk-SNARKs);
   - Bünz, Bootle, Boneh, Poelstra, Wuille & Maxwell (2018), *Bulletproofs: Short Proofs for Confidential Transactions and More*, IEEE S&P 2018 (transparent inner-product arguments);
   - Ben-Sasson, Bentov, Horesh & Riabzev (2019), *Scalable Zero Knowledge with No Trusted Setup*, CRYPTO 2019 (zk-STARKs, post-quantum hash-based transparent arguments);
   - Gabizon, Williamson & Ciobotaru (2019), *PLONK: Permutations over Lagrange-bases for Oecumenical Noninteractive arguments of Knowledge*, IACR ePrint 2019/953 (universal updatable SRS SNARKs).
2. **Statistical / computational hiding of low-entropy upstream states**:
   As formally proved in `CertifiedCompression.deterministic_binding_commitment_leaks_state`, an unsalted deterministic binding commitment leaks full `shannonEntropy p` to an unbounded auditor who can enumerate the state space. Achieving the `SimulatableFromSummary` condition (`simulatable_triple_mutualInfo_eq_exact_summary`) against adversarial auditors requires fresh high-entropy blinding randomness inside a hiding commitment—such as Pedersen commitments (Pedersen 1991, CRYPTO 1991) or high-entropy salted hash commitments in the random oracle model—paired with a zero-knowledge proof of `C` so that neither the commitment nor the certificate reveals anything beyond `C(state)`.

Implementing a full arithmetic circuit / zk-SNARK or zk-STARK prover and verifier for `compressCohort` is explicitly left as future work.

## 6. Empirical Identifications

CONJECTURE: The mechanisms formalized and simulated here—group-level verdicts under low readout dimension, honour-bounded mission command stabilized by tamper-evident audit logs, strict command accountability paired with a veto clause on individual verdicts, and certified deterministic compression replacing costly handicaps with verifiable unforgeability—may characterize recurring design trade-offs in automated decision pipelines, clinical screening summaries, and hierarchical human organizations. Any empirical identification requires measuring effective readout dimensionality, within-group variation, third-party audit fidelity, attestation/proof soundness, and actual liability enforcement in the target system.

## 7. Reproducibility

```sh
# Full Lean golden export check (all 4 modules, 18 cases) + Rust formatting, clippy, and test suite
rust/honour-swarm/scripts/check-all.sh

# Run worked GP-style synthetic-records screening demo (no real patient data)
cargo run --offline --manifest-path rust/Cargo.toml --bin swarm -- gp-demo

# Regenerate simulator sweep CSV and figures
cargo run --offline --manifest-path rust/Cargo.toml --bin swarm -- sweep --steps 1000 --seed 20261207 --out rust/honour-swarm/results/sweep.csv
python3 rust/honour-swarm/scripts/plot_results.py
```
