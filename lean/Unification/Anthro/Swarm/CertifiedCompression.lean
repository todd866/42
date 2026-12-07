/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Unification.Signalling.Classical
import Unification.Signalling.SelfOpaque
import Unification.Signalling.Record
import Unification.Anthro.Swarm.MissionCommand

/-!
# Certified Compression as the Signal

Part 2 of the Honour Swarm formalization. An agent holds a high-dimensional upstream
state `x : State`, commits to it with an abstract commitment (`commit : State → Comm`),
applies a deterministic, Lean-defined compression `C : State → Summary`, and emits a
certified triple `(commitment, C x, certificate)`.

All cryptographic assumptions (commitment binding, ε-binding, certificate soundness, and
simulator-based hiding/zero-knowledge) are stated explicitly as theorem hypotheses, never
as global axioms.

## Main results

1. **Unforgeability & verifiability replacing cost** (`unforgeable_summary_eq`,
   `cannot_forge_wrong_summary`, `cannot_forge_orphan_commitment`,
   `forgery_prob_le_collision_prob`, `eps_binding_forgery_bound`,
   `verified_signalling_separates_at_zero_cost`, `verified_separation_via_spence_grafen`,
   `unverified_zero_cost_no_separation`, `eps_binding_expected_separation`,
   `certified_compression_breaks_self_opacity`):
   - Under `CommitmentBinding` and `CertificateSound`, no agent can emit a valid triple
     with summary `y ≠ C x` for a committed state `x`. Under `EpsBinding`, the forgery
     probability is bounded above by the collision probability `≤ ε`.
   - In `Unification.Signalling.Classical.SpenceGrafen`, equal/zero signalling cost
     destroys strict separation (`equalCost_no_strict_separating`). Replacing mimicry
     cost with binding + certificate verification restores exact separating equilibria at
     **zero signalling cost** (`cCert = 0`), because the signal is honest by
     unforgeability rather than expense.
2. **Commander / auditor learns only `C(state)` yet can check it** (`auditCheck_emit`,
   `auditCheck_valid_sound`, `verifiedCommander_invariant_on_fibers`,
   `auditor_accepted_summary_entropy_eq`, `auditor_accepted_summary_entropy_le_log_card`,
   `simulatable_triple_indistinguishable`, `simulatable_triple_mutualInfo_eq_summary`,
   `simulatable_triple_mutualInfo_le_summary_entropy`,
   `simulatable_triple_mutualInfo_eq_exact_summary`,
   `deterministic_binding_commitment_leaks_state`):
   - `auditCheck` verifies the triple without ever receiving `State`, and the accepted
     summary channel carries entropy `shannonEntropy (push p C) ≤ log |Summary|`.
   - Under a simulator-hiding / zero-knowledge hypothesis (`tripleLaw x = sim (C x)`),
     mutual information satisfies the exact identity
     `I(State; Triple) = I(Summary; Triple) ≤ H(C(State)) ≤ log |Summary|`, with exact
     equality `I(State; Triple) = H(C(State))` when the triple deterministically displays
     its summary.
   - By contrast, a deterministic injective commitment alone leaks full `shannonEntropy p`
     (`deterministic_binding_commitment_leaks_state`), formally demarcating where salted
     hiding commitments and zero-knowledge proofs (zk-SNARKs / zk-STARKs) are required.
3. **Region concentration & declared-question sufficiency** (`sufficientFor_iff_fiber_constant`,
   `sufficient_compression_zero_decision_loss`, `sufficient_compression_preserves_question_info`,
   `compression_discarded_entropy_eq`, `compression_discarded_entropy_nonneg`,
   `product_compression_concentrates_and_discards`, `region_signal_concentration_ratio`):
   - When `C` is sufficient for a declared question `Q : State → Ans`, compressed decision
     rules attain the Bayes-optimal expected loss of raw-state decision rules while
     retaining 100% of `I(State; Q)`.
   - On a product state `Region × Nuisance` with independent prior, projecting onto
     `Region` preserves `H(Region)`, discards `H(Nuisance)` (`I(Nuisance; C) = 0`), and
     strictly increases signal density per transmitted nat to `1`.
4. **Verified-triple swarm reputation satisfies Part 1's audit-log condition**
   (`tripleLedgerAsAppendOnlyLog`, `verified_reputation_faithful`,
   `verified_reputation_prefix_preserved`, `verified_reputation_restores_honour_bound`,
   `verified_reputation_restores_entropy_bound`, `anchored_triples_recover_true_history`,
   `anchored_verified_reputation_enforces_honour`):
   - A reputation ledger built from verified triples instantiates Part 1's
     `MissionCommand.AppendOnlyLog` directly, inheriting faithfulness, prefix preservation,
     the honour action bound, and the predictability entropy ceiling.
   - Independently, any commitment-anchored list of verified triples recovers the exact
     compressed state history `xs.map S.compress`.
5. **Concrete Lean-defined compression `compressCohort`** (`compressCohort_counts_sum`,
   `classifyRecord_ignores_nuisance`, `compressCohort_ignores_nuisance`,
   `compressCohort_sufficient_for_triage`, `compressCohort_append`):
   - Executable, exact integer compression of synthetic screening records against declared
     criteria, exported to Rust golden vectors in `rust/honour-swarm`.
-/

namespace Unification.Anthro.Swarm.CertifiedCompression

open Finset BigOperators
open Unification.Landauer
open Unification.FeedbackBound
open Unification.Signalling.Classical
open Unification.Signalling.SelfOpaque
open Unification.Anthro.Swarm.MissionCommand

/-! ## Section 1: Concrete Executable Compression `C` (GP-style Synthetic Screening)

Placed in the computable fragment so Lean golden-vector scripts can evaluate it directly
via `#eval` without `noncomputable`. All records are purely synthetic integers. -/

section ConcreteCompression

/-- Risk tier assigned to a single synthetic screening record. -/
inductive RiskTier where
  | routine
  | followUp
  | urgent
  deriving DecidableEq, Repr

/-- Cohort-level triage decision derived solely from the compressed summary. -/
inductive TriageDecision where
  | noAction
  | scheduleFollowUp
  | immediateEscalation
  deriving DecidableEq, Repr

/-- Declared screening criteria (thresholds on synthetic integer fields). -/
structure ScreeningCriteria where
  minAge : ℕ
  minSystolic : ℕ
  minBiomarkerX10 : ℕ
  minRiskFlags : ℕ
  urgentSystolic : ℕ
  urgentBiomarkerX10 : ℕ
  deriving DecidableEq, Repr

/-- A synthetic high-dimensional local record; `nuisanceTag` stands for irrelevant local
chart detail that `compressCohort` must discard. -/
structure ScreeningRecord where
  ageYears : ℕ
  systolicMmHg : ℕ
  biomarkerX10 : ℕ
  riskFlags : ℕ
  nuisanceTag : ℕ
  deriving DecidableEq, Repr

/-- Compact deterministic summary emitted for a batch of synthetic records. -/
structure CohortSummary where
  totalRecords : ℕ
  routineCount : ℕ
  followUpCount : ℕ
  urgentCount : ℕ
  deriving DecidableEq, Repr

/-- Classify a single synthetic record against declared criteria (ignoring `nuisanceTag`). -/
def classifyRecord (crit : ScreeningCriteria) (r : ScreeningRecord) : RiskTier :=
  if crit.urgentSystolic ≤ r.systolicMmHg || crit.urgentBiomarkerX10 ≤ r.biomarkerX10 then
    .urgent
  else if crit.minAge ≤ r.ageYears &&
      (crit.minSystolic ≤ r.systolicMmHg ||
       crit.minBiomarkerX10 ≤ r.biomarkerX10 ||
       crit.minRiskFlags ≤ r.riskFlags) then
    .followUp
  else
    .routine

/-- Step update of `CohortSummary` for one synthetic record. -/
def stepSummary (crit : ScreeningCriteria) (acc : CohortSummary) (r : ScreeningRecord) :
    CohortSummary :=
  match classifyRecord crit r with
  | .routine =>
      { totalRecords := acc.totalRecords + 1
        routineCount := acc.routineCount + 1
        followUpCount := acc.followUpCount
        urgentCount := acc.urgentCount }
  | .followUp =>
      { totalRecords := acc.totalRecords + 1
        routineCount := acc.routineCount
        followUpCount := acc.followUpCount + 1
        urgentCount := acc.urgentCount }
  | .urgent =>
      { totalRecords := acc.totalRecords + 1
        routineCount := acc.routineCount
        followUpCount := acc.followUpCount
        urgentCount := acc.urgentCount + 1 }

/-- Deterministic Lean-defined compression `C` mapping a local batch of synthetic records
to a compact `CohortSummary` against declared `ScreeningCriteria`. -/
def compressCohort (crit : ScreeningCriteria) (records : List ScreeningRecord) : CohortSummary :=
  records.foldl (stepSummary crit) ⟨0, 0, 0, 0⟩

/-- Number of actionable records (`followUpCount + urgentCount`). -/
def CohortSummary.actionableCount (s : CohortSummary) : ℕ :=
  s.followUpCount + s.urgentCount

/-- Declared cohort-level triage decision rule computed purely from `CohortSummary`. -/
def triageOfSummary (s : CohortSummary) : TriageDecision :=
  if 0 < s.urgentCount then
    .immediateEscalation
  else if 0 < s.followUpCount then
    .scheduleFollowUp
  else
    .noAction

/-- The declared question on raw synthetic records: what cohort triage action is needed? -/
def rawTriageDecision (crit : ScreeningCriteria) (records : List ScreeningRecord) :
    TriageDecision :=
  triageOfSummary (compressCohort crit records)

/-- Single-record classification is strictly invariant to the local `nuisanceTag`. -/
theorem classifyRecord_ignores_nuisance (crit : ScreeningCriteria) (r : ScreeningRecord)
    (tag : ℕ) :
    classifyRecord crit { r with nuisanceTag := tag } = classifyRecord crit r := by
  rfl

private lemma foldl_stepSummary_add (crit : ScreeningCriteria) (init : CohortSummary)
    (records : List ScreeningRecord) :
    (records.foldl (stepSummary crit) init).totalRecords = init.totalRecords + records.length ∧
      (records.foldl (stepSummary crit) init).routineCount +
          (records.foldl (stepSummary crit) init).followUpCount +
          (records.foldl (stepSummary crit) init).urgentCount =
        (init.routineCount + init.followUpCount + init.urgentCount) + records.length := by
  induction records generalizing init with
  | nil =>
      simp
  | cons r rs ih =>
      simp only [List.foldl_cons, List.length_cons]
      have h := ih (stepSummary crit init r)
      cases hcls : classifyRecord crit r <;>
        simp only [stepSummary, hcls] at h ⊢ <;>
        omega

/-- Partition conservation: the three risk-tier counts sum to `totalRecords = records.length`. -/
theorem compressCohort_counts_sum (crit : ScreeningCriteria) (records : List ScreeningRecord) :
    (compressCohort crit records).routineCount +
        (compressCohort crit records).followUpCount +
        (compressCohort crit records).urgentCount =
      (compressCohort crit records).totalRecords ∧
    (compressCohort crit records).totalRecords = records.length := by
  have h := foldl_stepSummary_add crit ⟨0, 0, 0, 0⟩ records
  dsimp only at h
  unfold compressCohort
  omega

private lemma foldl_stepSummary_ignores_nuisance (crit : ScreeningCriteria) (init : CohortSummary)
    (records : List ScreeningRecord) (f : ScreeningRecord → ℕ) :
    (records.map fun r => { r with nuisanceTag := f r }).foldl (stepSummary crit) init =
      records.foldl (stepSummary crit) init := by
  induction records generalizing init with
  | nil => rfl
  | cons r rs ih =>
      simp only [List.map_cons, List.foldl_cons]
      have hstep :
          stepSummary crit init { r with nuisanceTag := f r } = stepSummary crit init r := by
        simp [stepSummary, classifyRecord_ignores_nuisance]
      rw [hstep, ih]

/-- Batch compression `compressCohort` completely discards every record's `nuisanceTag`. -/
theorem compressCohort_ignores_nuisance (crit : ScreeningCriteria)
    (records : List ScreeningRecord) (f : ScreeningRecord → ℕ) :
    compressCohort crit (records.map fun r => { r with nuisanceTag := f r }) =
      compressCohort crit records :=
  foldl_stepSummary_ignores_nuisance crit ⟨0, 0, 0, 0⟩ records f

/-- Componentwise addition of two cohort summaries. -/
def CohortSummary.add (a b : CohortSummary) : CohortSummary where
  totalRecords := a.totalRecords + b.totalRecords
  routineCount := a.routineCount + b.routineCount
  followUpCount := a.followUpCount + b.followUpCount
  urgentCount := a.urgentCount + b.urgentCount

private lemma foldl_stepSummary_shift (crit : ScreeningCriteria) (a b : CohortSummary)
    (records : List ScreeningRecord) :
    records.foldl (stepSummary crit) (CohortSummary.add a b) =
      CohortSummary.add a (records.foldl (stepSummary crit) b) := by
  induction records generalizing b with
  | nil => rfl
  | cons r rs ih =>
      simp only [List.foldl_cons]
      have hstep :
          stepSummary crit (CohortSummary.add a b) r =
            CohortSummary.add a (stepSummary crit b r) := by
        cases hcls : classifyRecord crit r <;>
          simp [stepSummary, CohortSummary.add, hcls, Nat.add_assoc]
      rw [hstep, ih]

/-- Compositional batching: compressing a concatenated cohort sums the partial summaries. -/
theorem compressCohort_append (crit : ScreeningCriteria)
    (xs ys : List ScreeningRecord) :
    compressCohort crit (xs ++ ys) =
      CohortSummary.add (compressCohort crit xs) (compressCohort crit ys) := by
  unfold compressCohort
  rw [List.foldl_append]
  have hzero : CohortSummary.add (xs.foldl (stepSummary crit) ⟨0, 0, 0, 0⟩) ⟨0, 0, 0, 0⟩ =
      xs.foldl (stepSummary crit) ⟨0, 0, 0, 0⟩ := by
    cases xs.foldl (stepSummary crit) ⟨0, 0, 0, 0⟩
    simp [CohortSummary.add]
  calc
    ys.foldl (stepSummary crit) (xs.foldl (stepSummary crit) ⟨0, 0, 0, 0⟩)
        = ys.foldl (stepSummary crit)
            (CohortSummary.add (xs.foldl (stepSummary crit) ⟨0, 0, 0, 0⟩) ⟨0, 0, 0, 0⟩) := by
            rw [hzero]
    _ = CohortSummary.add (xs.foldl (stepSummary crit) ⟨0, 0, 0, 0⟩)
          (ys.foldl (stepSummary crit) ⟨0, 0, 0, 0⟩) :=
        foldl_stepSummary_shift crit _ _ ys

end ConcreteCompression

noncomputable section

/-! ## Section 2: Abstract Commitments, Certified Compression, and Unforgeability (1a) -/

section Unforgeability

variable {State Summary Comm Cert : Type*}

/-- A certified signal triple `(commitment, summary, certificate)`. -/
structure SignalTriple (Comm Summary Cert : Type*) where
  commitment : Comm
  summary : Summary
  certificate : Cert
  deriving DecidableEq, Repr

instance instFintypeSignalTriple {Comm Summary Cert : Type*}
    [Fintype Comm] [Fintype Summary] [Fintype Cert] :
    Fintype (SignalTriple Comm Summary Cert) :=
  Fintype.ofEquiv (Comm × Summary × Cert)
    { toFun := fun ⟨c, y, π⟩ => ⟨c, y, π⟩
      invFun := fun t => ⟨t.commitment, t.summary, t.certificate⟩
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }

instance instFintypeSenderType : Fintype SenderType :=
  Fintype.ofEquiv Bool
    { toFun := fun b => if b then .high else .low
      invFun := fun t => match t with | .low => false | .high => true
      left_inv := fun b => by cases b <;> rfl
      right_inv := fun t => by cases t <;> rfl }

/-- An abstract certified compression scheme: commits to an upstream state `x : State`,
applies a deterministic compression `compress : State → Summary`, and produces a
checkable certificate. Soundness and binding are stated separately as explicit theorem
hypotheses rather than baked in as axioms. -/
structure CompressionScheme (State Summary Comm Cert : Type*) where
  commit : State → Comm
  compress : State → Summary
  prove : State → Cert
  verify : Comm → Summary → Cert → Bool
  complete : ∀ x : State, verify (commit x) (compress x) (prove x) = true

/-- Honestly emit `(commit x, compress x, prove x)` from upstream state `x`. -/
def CompressionScheme.emit (S : CompressionScheme State Summary Comm Cert)
    (x : State) : SignalTriple Comm Summary Cert :=
  ⟨S.commit x, S.compress x, S.prove x⟩

/-- A triple is valid if `verify` accepts it. -/
def CompressionScheme.ValidTriple (S : CompressionScheme State Summary Comm Cert)
    (t : SignalTriple Comm Summary Cert) : Prop :=
  S.verify t.commitment t.summary t.certificate = true

theorem CompressionScheme.emit_valid (S : CompressionScheme State Summary Comm Cert)
    (x : State) : S.ValidTriple (S.emit x) :=
  S.complete x

/-- Exact binding hypothesis: distinct upstream states never share a commitment. -/
def CommitmentBinding (commit : State → Comm) : Prop :=
  Function.Injective commit

/-- Certificate soundness hypothesis: every accepted triple corresponds to some upstream
state matching both the commitment and the compressed summary. -/
def CertificateSound (S : CompressionScheme State Summary Comm Cert) : Prop :=
  ∀ c y π, S.verify c y π = true → ∃ x : State, S.commit x = c ∧ S.compress x = y

/-- **Unforgeability (exact binding).** Under `CommitmentBinding` and `CertificateSound`,
any valid triple anchored to `S.commit x` must carry the true deterministic summary
`S.compress x`. -/
theorem unforgeable_summary_eq (S : CompressionScheme State Summary Comm Cert)
    (hbind : CommitmentBinding S.commit) (hsound : CertificateSound S)
    {x : State} {y : Summary} {π : Cert}
    (hval : S.verify (S.commit x) y π = true) :
    y = S.compress x := by
  rcases hsound (S.commit x) y π hval with ⟨x', hx'c, hx'y⟩
  have hxx' : x' = x := hbind hx'c
  rw [← hx'y, hxx']

/-- **No false summary can be certified.** If `y ≠ S.compress x`, no certificate `π`
makes `(S.commit x, y, π)` valid. -/
theorem cannot_forge_wrong_summary (S : CompressionScheme State Summary Comm Cert)
    (hbind : CommitmentBinding S.commit) (hsound : CertificateSound S)
    {x : State} {y : Summary} (hne : y ≠ S.compress x) (π : Cert) :
    S.verify (S.commit x) y π = false := by
  cases h : S.verify (S.commit x) y π with
  | false => rfl
  | true => exact absurd (unforgeable_summary_eq S hbind hsound h) hne

/-- **No valid triple without a matching upstream state.** If a commitment `c` is not the
commitment of any state in `held`, then any valid triple `(c, y, π)` requires an upstream
state outside `held`; in particular, an orphan commitment with no preimage admits no
valid triple at all. -/
theorem cannot_forge_without_held_state (S : CompressionScheme State Summary Comm Cert)
    (hsound : CertificateSound S) (held : Set State) {c : Comm}
    (hno : ∀ x ∈ held, S.commit x ≠ c) {y : Summary} {π : Cert}
    (hval : S.verify c y π = true) :
    ∃ x' : State, x' ∉ held ∧ S.commit x' = c ∧ S.compress x' = y := by
  rcases hsound c y π hval with ⟨x', hx'c, hx'y⟩
  refine ⟨x', ?_, hx'c, hx'y⟩
  intro hmem
  exact hno x' hmem hx'c

/-- **Orphan commitment unforgeability.** If no upstream state produces commitment `c`,
no agent can emit any valid triple for `c`. -/
theorem cannot_forge_orphan_commitment (S : CompressionScheme State Summary Comm Cert)
    (hsound : CertificateSound S) {c : Comm} (horphan : ∀ x : State, S.commit x ≠ c)
    (y : Summary) (π : Cert) :
    S.verify c y π = false := by
  cases h : S.verify c y π with
  | false => rfl
  | true =>
      rcases hsound c y π h with ⟨x, hxc, _⟩
      exact absurd hxc (horphan x)

/-- Collision probability of `commit` under a finite joint distribution `p` of
`(true_state, witness_state)` pairs. -/
def collisionProb [Fintype State] [DecidableEq State] [DecidableEq Comm]
    (p : ProbDist (State × State)) (commit : State → Comm) : ℝ :=
  ∑ pair : State × State,
    if pair.1 ≠ pair.2 ∧ commit pair.1 = commit pair.2 then p.prob pair else 0

/-- Statistical / computational `ε`-binding hypothesis: the probability of distinct
states colliding under `commit` is at most a negligible bound `ε`. -/
def EpsBinding [Fintype State] [DecidableEq State] [DecidableEq Comm]
    (p : ProbDist (State × State)) (commit : State → Comm) (ε : ℝ) : Prop :=
  collisionProb p commit ≤ ε

/-- Probability that a witness state collides on `commit` while yielding a forged
compressed summary `S.compress x' ≠ S.compress x`. -/
def summaryForgeryProb [Fintype State] [DecidableEq Summary] [DecidableEq Comm]
    (p : ProbDist (State × State)) (S : CompressionScheme State Summary Comm Cert) : ℝ :=
  ∑ pair : State × State,
    if S.compress pair.1 ≠ S.compress pair.2 ∧ S.commit pair.1 = S.commit pair.2
    then p.prob pair else 0

/-- Because `S.compress` is deterministic, any forged summary on a matching commitment
must arise from a commitment collision (`pair.1 ≠ pair.2`). -/
theorem forgery_prob_le_collision_prob [Fintype State] [DecidableEq State]
    [DecidableEq Summary] [DecidableEq Comm]
    (p : ProbDist (State × State)) (S : CompressionScheme State Summary Comm Cert) :
    summaryForgeryProb p S ≤ collisionProb p S.commit := by
  unfold summaryForgeryProb collisionProb
  refine Finset.sum_le_sum fun pair _ => ?_
  by_cases hforg : S.compress pair.1 ≠ S.compress pair.2 ∧ S.commit pair.1 = S.commit pair.2
  · have hne : pair.1 ≠ pair.2 := fun heq => hforg.1 (by rw [heq])
    simp [hforg, hne]
  · simp only [hforg, ↓reduceIte]
    split_ifs
    · exact p.nonneg pair
    · exact le_refl 0

/-- **`ε`-binding bounds summary forgery probability.** Under `EpsBinding p S.commit ε`,
the probability of emitting a valid forged summary is at most `ε`. -/
theorem eps_binding_forgery_bound [Fintype State] [DecidableEq State]
    [DecidableEq Summary] [DecidableEq Comm]
    (p : ProbDist (State × State)) (S : CompressionScheme State Summary Comm Cert)
    {ε : ℝ} (hbind : EpsBinding p S.commit ε) :
    summaryForgeryProb p S ≤ ε :=
  (forgery_prob_le_collision_prob p S).trans hbind

/-- Exact binding implies zero collision probability and zero forgery probability. -/
theorem collisionProb_eq_zero_of_binding [Fintype State] [DecidableEq State]
    [DecidableEq Summary] [DecidableEq Comm]
    (p : ProbDist (State × State)) (S : CompressionScheme State Summary Comm Cert)
    (hbind : CommitmentBinding S.commit) :
    collisionProb p S.commit = 0 ∧ summaryForgeryProb p S = 0 := by
  have hcoll : collisionProb p S.commit = 0 := by
    unfold collisionProb
    refine Finset.sum_eq_zero fun pair _ => ?_
    by_cases h : pair.1 ≠ pair.2 ∧ S.commit pair.1 = S.commit pair.2
    · exact absurd (hbind h.2) h.1
    · simp [h]
  have hnonneg : 0 ≤ summaryForgeryProb p S := by
    unfold summaryForgeryProb
    refine Finset.sum_nonneg fun pair _ => ?_
    split_ifs
    · exact p.nonneg pair
    · exact le_refl 0
  have hle : summaryForgeryProb p S ≤ 0 := by
    simpa [hcoll] using forgery_prob_le_collision_prob p S
  exact ⟨hcoll, le_antisymm hle hnonneg⟩

end Unforgeability

/-! ## Section 3: Verifiability Replaces Cost — Signalling-Game Separation (1a)

Connects directly to `Unification.Signalling.Classical.SpenceGrafen` and
`Unification.Signalling.SelfOpaque`. In the classical game, zero/equal signalling cost
destroys strict separation (`equalCost_no_strict_separating`). Replacing forgery cost with
commitment binding and certificate soundness restores strict separation even at zero cost. -/

section SignallingSeparation

variable {State Comm Cert : Type*}

/-- Receiver's belief on receiving a triple `(c, y, π)` for a binary Spence–Grafen type:
accepts `y` iff verification succeeds, otherwise defaults to `.low`. -/
def verifiedBelief (S : CompressionScheme State SenderType Comm Cert)
    (c : Comm) (y : SenderType) (π : Cert) : SenderType :=
  if S.verify c y π = true then y else .low

/-- Wage attached to a believed `SenderType`. -/
def wageOfType (wageLow wageHigh : ℚ) : SenderType → ℚ
  | .low => wageLow
  | .high => wageHigh

/-- Sender payoff when emitting `(c, y, π)` at uniform emission cost `cCert` (the same for
both types; in particular `cCert = 0`). -/
def verifiedPayoff (wageLow wageHigh cCert : ℚ)
    (S : CompressionScheme State SenderType Comm Cert)
    (c : Comm) (y : SenderType) (π : Cert) : ℚ :=
  wageOfType wageLow wageHigh (verifiedBelief S c y π) - cCert

/-- Honest certified emissions always reveal the sender's true compressed type. -/
theorem verifiedBelief_honest (S : CompressionScheme State SenderType Comm Cert)
    (x : State) :
    verifiedBelief S (S.commit x) (S.compress x) (S.prove x) = S.compress x := by
  simp [verifiedBelief, S.complete x]

/-- Under binding + soundness, a `.low` sender cannot make the receiver believe `.high`
with ANY claimed `(y, π)`. -/
theorem verified_low_cannot_imitate_high
    (S : CompressionScheme State SenderType Comm Cert)
    (hbind : CommitmentBinding S.commit) (hsound : CertificateSound S)
    {x : State} (hlow : S.compress x = .low) (y : SenderType) (π : Cert) :
    verifiedBelief S (S.commit x) y π = .low := by
  unfold verifiedBelief
  cases h : S.verify (S.commit x) y π with
  | false => simp
  | true =>
      have hy : y = S.compress x := unforgeable_summary_eq S hbind hsound h
      simp [hy, hlow]

/-- **Verifiability replaces cost (zero-cost separating equilibrium).**
Even when the signalling cost is literally `0` for BOTH types (where classical
`SpenceGrafen.equalCost_no_strict_separating` proves separation is impossible),
commitment binding and certificate soundness yield exact type separation:
1. Every `.high` state strictly prefers honest certified emission to staying quiet (`wageLow`).
2. No `.low` state can gain above `wageLow` by any claimed `(y, π)` (and strictly loses
   under any positive forgery-attempt overhead `cAttempt > 0`).
3. On-path receiver beliefs recover `S.compress x` identically for every state `x`. -/
theorem verified_signalling_separates_at_zero_cost
    (S : CompressionScheme State SenderType Comm Cert)
    (hbind : CommitmentBinding S.commit) (hsound : CertificateSound S)
    {wageLow wageHigh : ℚ} (hwage : wageLow < wageHigh) :
    (∀ x, S.compress x = .high →
      wageLow < verifiedPayoff wageLow wageHigh 0 S (S.commit x) (S.compress x) (S.prove x)) ∧
    (∀ x, S.compress x = .low → ∀ y π,
      verifiedPayoff wageLow wageHigh 0 S (S.commit x) y π = wageLow) ∧
    (∀ x, verifiedBelief S (S.commit x) (S.compress x) (S.prove x) = S.compress x) := by
  refine ⟨?_, ?_, verifiedBelief_honest S⟩
  · intro x hx
    unfold verifiedPayoff
    rw [verifiedBelief_honest, hx]
    simp [wageOfType]
    exact hwage
  · intro x hx y π
    unfold verifiedPayoff
    rw [verified_low_cannot_imitate_high S hbind hsound hx y π]
    simp [wageOfType]

/-- Contrast with classical unverified signalling: with zero signalling cost for both
types (`cost _ _ = 0`), NO strict separating equilibrium exists in `SpenceGrafen`. -/
def zeroCostClassicalModel (wageLow wageHigh : ℚ) (hwage : wageLow < wageHigh) :
    SpenceGrafen where
  wageLow := wageLow
  wageHigh := wageHigh
  wage_lt := hwage
  cost := fun _ _ => 0
  quiet_low := rfl
  quiet_high := rfl
  cost_nonneg := fun _ _ => le_refl 0

theorem unverified_zero_cost_no_separation (wageLow wageHigh : ℚ) (hwage : wageLow < wageHigh)
    (send : SenderType → Msg) (belief : Msg → SenderType)
    (hSep : SpenceGrafen.Separating send) (hOn : SpenceGrafen.OnPath send belief)
    (hIC : (zeroCostClassicalModel wageLow wageHigh hwage).StrictIC send belief) : False :=
  SpenceGrafen.equalCost_no_strict_separating
    (zeroCostClassicalModel wageLow wageHigh hwage) (fun _ => rfl) send belief hSep hOn hIC

/-- **Direct bridge to `Unification.Signalling.Classical.SpenceGrafen`.**
When honest certification costs `cCert` (`0 ≤ cCert < wageHigh - wageLow`, including
`cCert = 0`), and a `.low` sender attempting to emit a forged `.high` certificate is
blocked by binding (modeled in the classical payoff matrix by a rejection/audit penalty
`cReject > wageHigh - wageLow`), the induced `SpenceGrafen` game satisfies
`DifferentialCost`, `StrictIC`, and (at `cCert = 0`) `unpaid_separating_equilibrium`. -/
def verifiedInducedSpence (wageLow wageHigh : ℚ) (hwage : wageLow < wageHigh)
    (cCert cReject : ℚ) (hcCert : 0 ≤ cCert) (hcReject : 0 ≤ cReject) : SpenceGrafen where
  wageLow := wageLow
  wageHigh := wageHigh
  wage_lt := hwage
  cost := fun t s =>
    match t, s with
    | .low, .quiet => 0
    | .low, .ornate => cReject
    | .high, .quiet => 0
    | .high, .ornate => cCert
  quiet_low := rfl
  quiet_high := rfl
  cost_nonneg := by
    intro t s
    cases t with
    | low =>
        cases s with
        | quiet => exact le_refl 0
        | ornate => exact hcReject
    | high =>
        cases s with
        | quiet => exact le_refl 0
        | ornate => exact hcCert

theorem verified_separation_via_spence_grafen
    (wageLow wageHigh : ℚ) (hwage : wageLow < wageHigh)
    (cCert cReject : ℚ) (hcCert : 0 ≤ cCert) (hcReject : 0 ≤ cReject)
    (hhigh : cCert < wageHigh - wageLow) (hlow : wageHigh - wageLow < cReject) :
    let M := verifiedInducedSpence wageLow wageHigh hwage cCert cReject hcCert hcReject
    M.DifferentialCost ∧
      M.StrictIC SpenceGrafen.separatingSend SpenceGrafen.separatingBelief ∧
      SpenceGrafen.Separating SpenceGrafen.separatingSend ∧
      (∀ t, SpenceGrafen.separatingBelief (SpenceGrafen.separatingSend t) = t) ∧
      (cCert = 0 →
        M.cost .low (SpenceGrafen.separatingSend .low) = 0 ∧
        M.cost .high (SpenceGrafen.separatingSend .high) = 0) := by
  intro M
  have hdiff : M.DifferentialCost := by
    unfold SpenceGrafen.DifferentialCost SpenceGrafen.wageGap
    exact ⟨hhigh, hlow⟩
  have hsep := SpenceGrafen.separating_of_differential M hdiff
  refine ⟨hdiff, hsep.1, hsep.2.1, hsep.2.2, ?_⟩
  intro hfree
  have hunp := SpenceGrafen.unpaid_separating_equilibrium M hdiff hfree
  exact ⟨hunp.2.1, hunp.2.2.1⟩

/-- **`ε`-binding expected separation.** Under statistical `ε`-binding (a `.low` sender
forges a valid `.high` triple with probability `pForge ≤ ε`), any audit/attempt penalty
`cAttempt > ε * (wageHigh - wageLow)` strictly deters `.low` from attempting forgery,
while `.high` strictly prefers honest certified emission whenever
`cCert < wageHigh - wageLow` (including `cCert = 0`). -/
theorem eps_binding_expected_separation
    {wageLow wageHigh cCert cAttempt pForge ε : ℝ}
    (hwage : wageLow < wageHigh)
    (hforge_le : pForge ≤ ε)
    (hhigh_cost : cCert < wageHigh - wageLow)
    (hlow_deter : ε * (wageHigh - wageLow) < cAttempt) :
    wageLow < wageHigh - cCert ∧
      (1 - pForge) * wageLow + pForge * wageHigh - cAttempt < wageLow := by
  constructor
  · linarith
  · have hgap : 0 < wageHigh - wageLow := by linarith
    have hmul : pForge * (wageHigh - wageLow) ≤ ε * (wageHigh - wageLow) :=
      mul_le_mul_of_nonneg_right hforge_le (le_of_lt hgap)
    linarith

/-- **Bridge to `Unification.Signalling.SelfOpaque`.** While an opaque cheap-talk sender
conveys `0` mutual information (`opaque_cheapTalk_uninformative`), a certified compression
emits deterministic summary information equal to `shannonEntropy (push p S.compress)`. -/
theorem certified_compression_breaks_self_opacity [Fintype State]
    (p : ProbDist State) (S : CompressionScheme State SenderType Comm Cert) :
    mutualInfo (detJoint p S.compress) = shannonEntropy (push p S.compress) :=
  mutualInfo_detJoint p S.compress

end SignallingSeparation

/-! ## Section 4: Commander / Auditor Learns Only `C(state)` Yet Can Check It (1b) -/

section AuditorPrivacy

variable {State Summary Comm Cert Intent Dir : Type*}

/-- Auditor verification gate: checks `(commitment, summary, certificate)` without ever
seeing `State`, returning `some summary` iff verification succeeds. -/
def auditCheck (S : CompressionScheme State Summary Comm Cert)
    (t : SignalTriple Comm Summary Cert) : Option Summary :=
  if S.verify t.commitment t.summary t.certificate = true then some t.summary else none

/-- On every honestly emitted triple, `auditCheck` accepts and returns `some (S.compress x)`
without accessing `x`. -/
theorem auditCheck_emit (S : CompressionScheme State Summary Comm Cert) (x : State) :
    auditCheck S (S.emit x) = some (S.compress x) := by
  simp [auditCheck, CompressionScheme.emit, S.complete x]

/-- Under binding + soundness, whenever `auditCheck` accepts a triple anchored to
`S.commit x`, the accepted summary MUST equal `S.compress x`. -/
theorem auditCheck_valid_sound (S : CompressionScheme State Summary Comm Cert)
    (hbind : CommitmentBinding S.commit) (hsound : CertificateSound S)
    {x : State} {t : SignalTriple Comm Summary Cert} {y : Summary}
    (hcomm : t.commitment = S.commit x)
    (hacc : auditCheck S t = some y) :
    y = S.compress x := by
  unfold auditCheck at hacc
  split_ifs at hacc with hval
  cases hacc
  rw [hcomm] at hval
  exact unforgeable_summary_eq S hbind hsound hval

/-- A commander policy that acts solely on `(intent, auditCheck S triple)`. -/
def verifiedCommander (S : CompressionScheme State Summary Comm Cert)
    (steer : Intent × Option Summary → Dir) (intent : Intent)
    (t : SignalTriple Comm Summary Cert) : Dir :=
  steer (intent, auditCheck S t)

/-- On honest certified emissions, two upstream states with the same compressed summary
produce the exact same verified commander directive. -/
theorem verifiedCommander_invariant_on_fibers (S : CompressionScheme State Summary Comm Cert)
    (steer : Intent × Option Summary → Dir) (intent : Intent) {x₁ x₂ : State}
    (hcomp : S.compress x₁ = S.compress x₂) :
    verifiedCommander S steer intent (S.emit x₁) =
      verifiedCommander S steer intent (S.emit x₂) := by
  unfold verifiedCommander
  rw [auditCheck_emit, auditCheck_emit, hcomp]

/-- The accepted-summary channel `x ↦ auditCheck S (S.emit x)` has Shannon entropy
identically equal to `shannonEntropy (push p S.compress)`. -/
theorem auditor_accepted_summary_entropy_eq [Fintype State] [Fintype Summary]
    [DecidableEq Summary]
    (p : ProbDist State) (S : CompressionScheme State Summary Comm Cert) :
    shannonEntropy (push p (fun x => auditCheck S (S.emit x))) =
      shannonEntropy (push p S.compress) := by
  have hfun : (fun x => auditCheck S (S.emit x)) = Option.some ∘ S.compress := by
    funext x
    exact auditCheck_emit S x
  rw [hfun, push_comp]
  unfold shannonEntropy
  rw [Fintype.sum_option]
  have hnone : (push (push p S.compress) Option.some).prob none = 0 := by
    simp [push]
  have hsome : ∀ y : Summary,
      (push (push p S.compress) Option.some).prob (some y) = (push p S.compress).prob y := by
    intro y
    unfold push
    refine (Finset.sum_eq_single y ?_ ?_).trans ?_
    · intro y' _ hy'
      simp [ne_comm.mp hy']
    · intro h
      exact absurd (Finset.mem_univ y) h
    · simp
  simp_rw [hnone, Real.negMulLog_zero, zero_add, hsome]

/-- The accepted-summary entropy is bounded above by `log |Summary|`, independently of
`|State|`. -/
theorem auditor_accepted_summary_entropy_le_log_card [Fintype State] [Fintype Summary]
    [DecidableEq Summary]
    (p : ProbDist State) (S : CompressionScheme State Summary Comm Cert) :
    shannonEntropy (push p (fun x => auditCheck S (S.emit x))) ≤
      Real.log (Fintype.card Summary : ℝ) := by
  rw [auditor_accepted_summary_entropy_eq]
  exact shannonEntropy_le_log_card (push p S.compress)

/-- Joint distribution of `(State, Triple)` when an agent emits a randomized triple
according to channel `tripleLaw : State → ProbDist (SignalTriple Comm Summary Cert)`. -/
def jointStateTriple [Fintype State] [Fintype Comm] [Fintype Summary] [Fintype Cert]
    (p : ProbDist State)
    (tripleLaw : State → ProbDist (SignalTriple Comm Summary Cert)) :
    ProbDist (State × SignalTriple Comm Summary Cert) where
  prob xt := p.prob xt.1 * (tripleLaw xt.1).prob xt.2
  nonneg xt := mul_nonneg (p.nonneg xt.1) ((tripleLaw xt.1).nonneg xt.2)
  sum_eq_one := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ x : State,
        ∑ t : SignalTriple Comm Summary Cert, p.prob x * (tripleLaw x).prob t = p.prob x := by
      intro x
      rw [← Finset.mul_sum, (tripleLaw x).sum_eq_one, mul_one]
    simp_rw [hinner]
    exact p.sum_eq_one

/-- Joint distribution of `(Summary, Triple)` induced by `push p C` and a simulator
`sim : Summary → ProbDist (SignalTriple Comm Summary Cert)`. -/
def jointSummaryTriple [Fintype State] [Fintype Comm] [Fintype Summary] [Fintype Cert]
    [DecidableEq Summary]
    (p : ProbDist State) (C : State → Summary)
    (sim : Summary → ProbDist (SignalTriple Comm Summary Cert)) :
    ProbDist (Summary × SignalTriple Comm Summary Cert) where
  prob yt := (push p C).prob yt.1 * (sim yt.1).prob yt.2
  nonneg yt := mul_nonneg ((push p C).nonneg yt.1) ((sim yt.1).nonneg yt.2)
  sum_eq_one := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ y : Summary,
        ∑ t : SignalTriple Comm Summary Cert, (push p C).prob y * (sim y).prob t =
          (push p C).prob y := by
      intro y
      rw [← Finset.mul_sum, (sim y).sum_eq_one, mul_one]
    simp_rw [hinner]
    exact (push p C).sum_eq_one

/-- Simulator-hiding (perfect zero-knowledge) hypothesis: the emitted triple distribution
depends on the upstream state `x` solely through `C x`. -/
def SimulatableFromSummary [Fintype Comm] [Fintype Summary] [Fintype Cert]
    (C : State → Summary)
    (tripleLaw : State → ProbDist (SignalTriple Comm Summary Cert))
    (sim : Summary → ProbDist (SignalTriple Comm Summary Cert)) : Prop :=
  ∀ x : State, tripleLaw x = sim (C x)

/-- Under `SimulatableFromSummary`, any two upstream states sharing the same compressed
summary induce the exact same triple distribution for the auditor. -/
theorem simulatable_triple_indistinguishable [Fintype Comm] [Fintype Summary] [Fintype Cert]
    (C : State → Summary)
    (tripleLaw : State → ProbDist (SignalTriple Comm Summary Cert))
    (sim : Summary → ProbDist (SignalTriple Comm Summary Cert))
    (hsim : SimulatableFromSummary C tripleLaw sim)
    {x₁ x₂ : State} (hcomp : C x₁ = C x₂) :
    tripleLaw x₁ = tripleLaw x₂ := by
  rw [hsim x₁, hsim x₂, hcomp]

private lemma fstMarginal_jointStateTriple [Fintype State] [Fintype Comm] [Fintype Summary]
    [Fintype Cert] (p : ProbDist State)
    (tripleLaw : State → ProbDist (SignalTriple Comm Summary Cert)) :
    fstMarginal (jointStateTriple p tripleLaw) = p := by
  ext x
  unfold fstMarginal jointStateTriple
  dsimp only
  rw [← Finset.mul_sum, (tripleLaw x).sum_eq_one, mul_one]

private lemma fstMarginal_jointSummaryTriple [Fintype State] [Fintype Comm] [Fintype Summary]
    [Fintype Cert] [DecidableEq Summary] (p : ProbDist State) (C : State → Summary)
    (sim : Summary → ProbDist (SignalTriple Comm Summary Cert)) :
    fstMarginal (jointSummaryTriple p C sim) = push p C := by
  ext y
  unfold fstMarginal jointSummaryTriple
  dsimp only
  rw [← Finset.mul_sum, (sim y).sum_eq_one, mul_one]

private lemma sum_push_mul [Fintype State] [Fintype Summary] [DecidableEq Summary]
    (p : ProbDist State) (C : State → Summary) (g : Summary → ℝ) :
    ∑ y : Summary, (push p C).prob y * g y = ∑ x : State, p.prob x * g (C x) := by
  unfold push
  dsimp only
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  refine (Finset.sum_eq_single (C x) ?_ ?_).trans ?_
  · intro y _ hy
    simp [hy]
  · intro h
    exact absurd (Finset.mem_univ (C x)) h
  · simp

private lemma sndMarginal_jointStateTriple_eq [Fintype State] [Fintype Comm] [Fintype Summary]
    [Fintype Cert] [DecidableEq Summary] (p : ProbDist State) (C : State → Summary)
    (tripleLaw : State → ProbDist (SignalTriple Comm Summary Cert))
    (sim : Summary → ProbDist (SignalTriple Comm Summary Cert))
    (hsim : SimulatableFromSummary C tripleLaw sim) :
    sndMarginal (jointStateTriple p tripleLaw) = sndMarginal (jointSummaryTriple p C sim) := by
  ext t
  unfold sndMarginal jointStateTriple jointSummaryTriple
  dsimp only
  unfold SimulatableFromSummary at hsim
  simp_rw [hsim]
  exact (sum_push_mul p C (fun y => (sim y).prob t)).symm

private lemma shannonEntropy_jointStateTriple [Fintype State] [Fintype Comm] [Fintype Summary]
    [Fintype Cert] (p : ProbDist State)
    (tripleLaw : State → ProbDist (SignalTriple Comm Summary Cert)) :
    shannonEntropy (jointStateTriple p tripleLaw) =
      shannonEntropy p + ∑ x : State, p.prob x * shannonEntropy (tripleLaw x) := by
  unfold shannonEntropy jointStateTriple
  dsimp only
  rw [Fintype.sum_prod_type]
  have hrow : ∀ x : State,
      ∑ t : SignalTriple Comm Summary Cert, Real.negMulLog (p.prob x * (tripleLaw x).prob t) =
        Real.negMulLog (p.prob x) +
          p.prob x * ∑ t : SignalTriple Comm Summary Cert,
            Real.negMulLog ((tripleLaw x).prob t) := by
    intro x
    simp_rw [Real.negMulLog_mul, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      (tripleLaw x).sum_eq_one, one_mul]
  simp_rw [hrow, Finset.sum_add_distrib]

private lemma shannonEntropy_jointSummaryTriple [Fintype State] [Fintype Comm]
    [Fintype Summary] [Fintype Cert] [DecidableEq Summary]
    (p : ProbDist State) (C : State → Summary)
    (sim : Summary → ProbDist (SignalTriple Comm Summary Cert)) :
    shannonEntropy (jointSummaryTriple p C sim) =
      shannonEntropy (push p C) + ∑ y : Summary, (push p C).prob y * shannonEntropy (sim y) := by
  unfold shannonEntropy jointSummaryTriple
  dsimp only
  rw [Fintype.sum_prod_type]
  have hrow : ∀ y : Summary,
      ∑ t : SignalTriple Comm Summary Cert, Real.negMulLog ((push p C).prob y * (sim y).prob t) =
        Real.negMulLog ((push p C).prob y) +
          (push p C).prob y * ∑ t : SignalTriple Comm Summary Cert,
            Real.negMulLog ((sim y).prob t) := by
    intro y
    simp_rw [Real.negMulLog_mul, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      (sim y).sum_eq_one, one_mul]
  simp_rw [hrow, Finset.sum_add_distrib]

/-- **Auditor learns only what `C(state)` carries (exact mutual-information identity).**
Under simulator-hiding `tripleLaw x = sim (C x)`, the mutual information between the
upstream `State` and the full emitted triple `(commitment, summary, certificate)` equals
the mutual information between `C(State)` and the triple. -/
theorem simulatable_triple_mutualInfo_eq_summary [Fintype State] [Fintype Comm]
    [Fintype Summary] [Fintype Cert] [DecidableEq Summary]
    (p : ProbDist State) (C : State → Summary)
    (tripleLaw : State → ProbDist (SignalTriple Comm Summary Cert))
    (sim : Summary → ProbDist (SignalTriple Comm Summary Cert))
    (hsim : SimulatableFromSummary C tripleLaw sim) :
    mutualInfo (jointStateTriple p tripleLaw) = mutualInfo (jointSummaryTriple p C sim) := by
  unfold mutualInfo
  rw [fstMarginal_jointStateTriple, fstMarginal_jointSummaryTriple,
    sndMarginal_jointStateTriple_eq p C tripleLaw sim hsim,
    shannonEntropy_jointStateTriple, shannonEntropy_jointSummaryTriple]
  have hcond :
      ∑ x : State, p.prob x * shannonEntropy (tripleLaw x) =
        ∑ y : Summary, (push p C).prob y * shannonEntropy (sim y) := by
    unfold SimulatableFromSummary at hsim
    simp_rw [hsim]
    exact (sum_push_mul p C (fun y => shannonEntropy (sim y))).symm
  rw [hcond]
  ring

/-- **Information ceiling on the full triple.** Under `SimulatableFromSummary`, the
auditor's mutual information from inspecting the entire triple `(c, y, π)` is at most
`H(C(State)) ≤ log |Summary|`. -/
theorem simulatable_triple_mutualInfo_le_summary_entropy [Fintype State] [Fintype Comm]
    [Fintype Summary] [Fintype Cert] [DecidableEq Summary]
    (p : ProbDist State) (C : State → Summary)
    (tripleLaw : State → ProbDist (SignalTriple Comm Summary Cert))
    (sim : Summary → ProbDist (SignalTriple Comm Summary Cert))
    (hsim : SimulatableFromSummary C tripleLaw sim) :
    mutualInfo (jointStateTriple p tripleLaw) ≤ shannonEntropy (push p C) ∧
      shannonEntropy (push p C) ≤ Real.log (Fintype.card Summary : ℝ) := by
  rw [simulatable_triple_mutualInfo_eq_summary p C tripleLaw sim hsim]
  refine ⟨?_, shannonEntropy_le_log_card (push p C)⟩
  have hle := mutualInfo_le_shannonEntropy_fst (jointSummaryTriple p C sim)
  rwa [fstMarginal_jointSummaryTriple] at hle

/-- **Exact information equality.** When the simulatable triple carries `t.summary = y`
on the support of `sim y`, the auditor learns **literally** `H(C(State)) = I(State; C(State))`
— zero bits more and zero bits less. -/
theorem simulatable_triple_mutualInfo_eq_exact_summary [Fintype State] [Fintype Comm]
    [Fintype Summary] [Fintype Cert] [DecidableEq Summary]
    (p : ProbDist State) (C : State → Summary)
    (tripleLaw : State → ProbDist (SignalTriple Comm Summary Cert))
    (sim : Summary → ProbDist (SignalTriple Comm Summary Cert))
    (hsim : SimulatableFromSummary C tripleLaw sim)
    (hrec : ∀ y t, (sim y).prob t ≠ 0 → t.summary = y) :
    mutualInfo (jointStateTriple p tripleLaw) = shannonEntropy (push p C) := by
  rw [simulatable_triple_mutualInfo_eq_summary p C tripleLaw sim hsim]
  rw [mutualInfo_eq_sub_condEntropy, fstMarginal_jointSummaryTriple]
  have hcond_zero :
      ∑ t : SignalTriple Comm Summary Cert,
        (sndMarginal (jointSummaryTriple p C sim)).prob t *
          shannonEntropy (condDist (jointSummaryTriple p C sim) t) = 0 := by
    refine Finset.sum_eq_zero fun t _ => ?_
    by_cases ht : (sndMarginal (jointSummaryTriple p C sim)).prob t = 0
    · simp [ht]
    · have hpm : condDist (jointSummaryTriple p C sim) t = ProbDist.pointMass t.summary := by
        ext y
        unfold condDist ProbDist.pointMass
        dsimp only
        simp only [ht, ↓reduceIte]
        by_cases hy : y = t.summary
        · subst hy
          have hsum_eq :
              (sndMarginal (jointSummaryTriple p C sim)).prob t =
                (jointSummaryTriple p C sim).prob (t.summary, t) := by
            unfold sndMarginal
            refine Finset.sum_eq_single t.summary ?_ ?_
            · intro y' _ hy'
              unfold jointSummaryTriple
              dsimp only
              by_cases hs : (sim y').prob t = 0
              · simp [hs]
              · exact absurd (hrec y' t hs).symm hy'
            · intro h
              exact absurd (Finset.mem_univ t.summary) h
          simp only [↓reduceIte, ← hsum_eq, div_self ht]
        · simp only [hy, ↓reduceIte]
          have hp0 : (jointSummaryTriple p C sim).prob (y, t) = 0 := by
            unfold jointSummaryTriple
            dsimp only
            by_cases hs : (sim y).prob t = 0
            · simp [hs]
            · exact absurd (hrec y t hs).symm hy
          rw [hp0, zero_div]
      rw [hpm, shannonEntropy_pointMass, mul_zero]
  rw [hcond_zero, sub_zero]

/-- **Why deterministic unsalted commitments need hiding / ZK for full privacy.**
If `commit : State → Comm` is deterministic and injective (`CommitmentBinding`), the
mutual information between `State` and the raw commitment equals the full state entropy
`shannonEntropy p`. Thus full privacy against an unbounded auditor inspecting the raw
commitment requires salted/hiding commitments paired with zero-knowledge proofs. -/
theorem deterministic_binding_commitment_leaks_state [Fintype State] [Fintype Comm]
    [DecidableEq Comm]
    (p : ProbDist State) (commit : State → Comm) (hbind : CommitmentBinding commit) :
    mutualInfo (detJoint p commit) = shannonEntropy p := by
  rw [mutualInfo_detJoint]
  unfold shannonEntropy
  have hsum :
      ∑ c : Comm, Real.negMulLog ((push p commit).prob c) =
        ∑ x : State, Real.negMulLog (p.prob x) := by
    have himage :
        ∑ c ∈ Finset.univ.image commit, Real.negMulLog ((push p commit).prob c) =
          ∑ c : Comm, Real.negMulLog ((push p commit).prob c) := by
      refine Finset.sum_subset (Finset.subset_univ _) fun c _ hc => ?_
      have hzero : (push p commit).prob c = 0 := by
        unfold push
        refine Finset.sum_eq_zero fun x _ => ?_
        have hne : c ≠ commit x := fun heq => hc (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, heq.symm⟩)
        simp [hne]
      simp [hzero, Real.negMulLog_zero]
    rw [← himage, Finset.sum_image (fun x _ y _ hxy => hbind hxy)]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hprob : (push p commit).prob (commit x) = p.prob x := by
      unfold push
      refine (Finset.sum_eq_single x ?_ ?_).trans ?_
      · intro x' _ hx'
        have hne : commit x ≠ commit x' := fun h => hx' (hbind h.symm)
        simp [hne]
      · intro h
        exact absurd (Finset.mem_univ x) h
      · simp
    rw [hprob]
  exact hsum

end AuditorPrivacy

/-! ## Section 5: Region Concentration & Declared-Question Sufficiency (1c) -/

section RegionConcentration

variable {State Summary Ans Decision Region Nuisance : Type*}

/-- Compression `C : State → Summary` is sufficient for a declared question
`Q : State → Ans` if `Q` factors through `C`. -/
def SufficientFor (C : State → Summary) (Q : State → Ans) : Prop :=
  ∃ decode : Summary → Ans, ∀ x : State, decode (C x) = Q x

/-- Sufficiency is equivalent to `Q` being constant on every fiber of `C` (for any
nonempty answer type). -/
theorem sufficientFor_iff_fiber_constant [Nonempty Ans] (C : State → Summary)
    (Q : State → Ans) :
    SufficientFor C Q ↔ ∀ x₁ x₂ : State, C x₁ = C x₂ → Q x₁ = Q x₂ := by
  constructor
  · rintro ⟨decode, hdec⟩ x₁ x₂ hC
    rw [← hdec x₁, ← hdec x₂, hC]
  · intro hfib
    classical
    refine ⟨fun y => if h : ∃ x : State, C x = y then Q (Classical.choose h) else Classical.arbitrary Ans, ?_⟩
    intro x
    have hex : ∃ x' : State, C x' = C x := ⟨x, rfl⟩
    simp only [dite_eq_left, hex]
    exact hfib (Classical.choose hex) x (Classical.choose_spec hex)

/-- The concrete Lean-defined `compressCohort` is sufficient for `rawTriageDecision`. -/
theorem compressCohort_sufficient_for_triage (crit : ScreeningCriteria) :
    SufficientFor (compressCohort crit) (rawTriageDecision crit) :=
  ⟨triageOfSummary, fun _ => rfl⟩

/-- Expected decision loss of a rule `rule : State → Decision` against declared question
`Q : State → Ans`. -/
def expectedLoss [Fintype State] (p : ProbDist State) (Q : State → Ans)
    (loss : Ans → Decision → ℝ) (rule : State → Decision) : ℝ :=
  ∑ x : State, p.prob x * loss (Q x) (rule x)

/-- **Zero decision loss on the declared question.** If `C` is sufficient for `Q` via
`decode`, then composing a Bayes-optimal answer rule `dOpt : Ans → Decision` with
`decode ∘ C` weakly dominates EVERY raw-state decision rule `dRaw : State → Decision`.
The raw high-dimensional state provides zero extra decision value for `Q`. -/
theorem sufficient_compression_zero_decision_loss [Fintype State]
    (p : ProbDist State) (C : State → Summary) (Q : State → Ans) (decode : Summary → Ans)
    (hdec : ∀ x, decode (C x) = Q x)
    (loss : Ans → Decision → ℝ) (dOpt : Ans → Decision)
    (hopt : ∀ a d, loss a (dOpt a) ≤ loss a d)
    (dRaw : State → Decision) :
    expectedLoss p Q loss (fun x => dOpt (decode (C x))) ≤ expectedLoss p Q loss dRaw := by
  unfold expectedLoss
  refine Finset.sum_le_sum fun x _ => ?_
  dsimp only
  rw [hdec x]
  exact mul_le_mul_of_nonneg_left (hopt (Q x) (dRaw x)) (p.nonneg x)

/-- **Information preservation for the declared question.** Under `decode ∘ C = Q`,
`C` preserves 100% of the mutual information with `Q` (`I(C; Q) = I(State; Q) = H(Q)`)
while compressing the overall state (`H(Q) ≤ H(C) ≤ H(State)`). -/
theorem sufficient_compression_preserves_question_info [Fintype State] [Fintype Summary]
    [Fintype Ans] [DecidableEq State] [DecidableEq Summary] [DecidableEq Ans]
    (p : ProbDist State) (C : State → Summary) (Q : State → Ans) (decode : Summary → Ans)
    (hdec : ∀ x, decode (C x) = Q x) :
    push (push p C) decode = push p Q ∧
      mutualInfo (detJoint (push p C) decode) = mutualInfo (detJoint p Q) ∧
      shannonEntropy (push p Q) ≤ shannonEntropy (push p C) ∧
      shannonEntropy (push p C) ≤ shannonEntropy p := by
  have hcomp : decode ∘ C = Q := funext hdec
  have hpush : push (push p C) decode = push p Q := by
    rw [← push_comp, hcomp]
  refine ⟨hpush, ?_, ?_, shannonEntropy_push_le p C⟩
  · rw [mutualInfo_detJoint, mutualInfo_detJoint, hpush]
  · rw [← hpush]
    exact shannonEntropy_push_le (push p C) decode

/-- **Exact formula for discarded entropy.** The entropy discarded by deterministic
compression `C` equals the expected conditional entropy of `State` inside `C`-fibers. -/
theorem compression_discarded_entropy_eq [Fintype State] [Fintype Summary]
    [DecidableEq Summary] (p : ProbDist State) (C : State → Summary) :
    shannonEntropy p - shannonEntropy (push p C) =
      ∑ y : Summary, (push p C).prob y * shannonEntropy (condDist (detJoint p C) y) := by
  have hchain := shannonEntropy_chain_rule (detJoint p C)
  rw [shannonEntropy_detJoint, sndMarginal_detJoint] at hchain
  linarith

theorem compression_discarded_entropy_nonneg [Fintype State] [Fintype Summary]
    [DecidableEq State] [DecidableEq Summary] (p : ProbDist State) (C : State → Summary) :
    0 ≤ shannonEntropy p - shannonEntropy (push p C) := by
  linarith [shannonEntropy_push_le p C]

private lemma push_prod_fst [Fintype Region] [Fintype Nuisance] [DecidableEq Region]
    (pR : ProbDist Region) (pN : ProbDist Nuisance) :
    push (pR.prod pN) Prod.fst = pR := by
  ext r
  unfold push ProbDist.prod
  dsimp only
  rw [Fintype.sum_prod_type]
  have hinner : ∀ r' : Region,
      ∑ n : Nuisance, (if r = r' then pR.prob r' * pN.prob n else 0) =
        if r = r' then pR.prob r' else 0 := by
    intro r'
    by_cases h : r = r'
    · simp only [h, ↓reduceIte, ← Finset.mul_sum, pN.sum_eq_one, mul_one]
    · simp [h]
  simp_rw [hinner]
  refine (Finset.sum_eq_single r ?_ ?_).trans ?_
  · intro r' _ hr'
    simp [ne_comm.mp hr']
  · intro h
    exact absurd (Finset.mem_univ r) h
  · simp

private lemma shannonEntropy_prod [Fintype Region] [Fintype Nuisance]
    (pR : ProbDist Region) (pN : ProbDist Nuisance) :
    shannonEntropy (pR.prod pN) = shannonEntropy pR + shannonEntropy pN := by
  unfold shannonEntropy ProbDist.prod
  dsimp only
  rw [Fintype.sum_prod_type]
  have hrow : ∀ r : Region,
      ∑ n : Nuisance, Real.negMulLog (pR.prob r * pN.prob n) =
        Real.negMulLog (pR.prob r) + pR.prob r * ∑ n : Nuisance, Real.negMulLog (pN.prob n) := by
    intro r
    simp_rw [Real.negMulLog_mul, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      pN.sum_eq_one, one_mul]
  simp_rw [hrow, Finset.sum_add_distrib, ← Finset.sum_mul, pR.sum_eq_one, one_mul]

/-- **Compression concentrates information in the chosen region while discarding the rest.**
On a product state `Region × Nuisance` with independent prior `pR × pN`, projecting onto
the declared region `C = Prod.fst`:
1. retains 100% of the region distribution (`push (pR.prod pN) Prod.fst = pR`) and region
   mutual information (`I(State; C) = H(Region)`);
2. carries `0` mutual information with the discarded nuisance (`I(Nuisance; C) = 0`);
3. discards the entire nuisance entropy `H(State) - H(C) = H(Nuisance)`. -/
theorem product_compression_concentrates_and_discards [Fintype Region] [Fintype Nuisance]
    [DecidableEq Region]
    (pR : ProbDist Region) (pN : ProbDist Nuisance) :
    push (pR.prod pN) Prod.fst = pR ∧
      mutualInfo (detJoint (pR.prod pN) Prod.fst) = shannonEntropy pR ∧
      mutualInfo (pN.prod pR) = 0 ∧
      shannonEntropy (pR.prod pN) - shannonEntropy (push (pR.prod pN) Prod.fst) =
        shannonEntropy pN := by
  have hfst := push_prod_fst pR pN
  refine ⟨hfst, ?_, mutualInfo_prod pN pR, ?_⟩
  · rw [mutualInfo_detJoint, hfst]
  · rw [hfst, shannonEntropy_prod]
    ring

/-- **Signal concentration ratio.** Whenever both the declared region and the nuisance
carry positive entropy (`0 < H(Region)` and `0 < H(Nuisance)`), the fraction of
transmitted signal entropy devoted to the declared region strictly jumps from
`H(Region) / H(State) < 1` (raw state) to `1` (compressed summary). -/
theorem region_signal_concentration_ratio [Fintype Region] [Fintype Nuisance]
    [DecidableEq Region]
    (pR : ProbDist Region) (pN : ProbDist Nuisance)
    (hR : 0 < shannonEntropy pR) (hN : 0 < shannonEntropy pN) :
    shannonEntropy pR / shannonEntropy (pR.prod pN) <
      shannonEntropy pR / shannonEntropy (push (pR.prod pN) Prod.fst) ∧
    shannonEntropy pR / shannonEntropy (push (pR.prod pN) Prod.fst) = 1 := by
  have hfst := push_prod_fst pR pN
  have hprod := shannonEntropy_prod pR pN
  rw [hfst, hprod, div_self (ne_of_gt hR)]
  refine ⟨?_, rfl⟩
  rw [div_lt_one (by linarith)]
  linarith

end RegionConcentration

/-! ## Section 6: Verified-Triple Swarm Reputation Satisfies Part 1's Audit-Log Condition (1d) -/

section VerifiedReputationAuditLog

variable {State Sit A Comm Cert : Type*}

/-- **Verified-triple ledger instantiates Part 1's `MissionCommand.AppendOnlyLog`.**
Appending a `(situation, action)` event records a certified triple `S.emit (witness e)`.
Reading the ledger runs `auditCheck S` on every entry, accepting ONLY verified triples. -/
def tripleLedgerAsAppendOnlyLog
    (S : CompressionScheme State (Sit × A) Comm Cert)
    (witness : Sit × A → State)
    (hwit : ∀ e, S.compress (witness e) = e) :
    AppendOnlyLog Sit A (List (SignalTriple Comm (Sit × A) Cert)) where
  empty := []
  append l e := l ++ [S.emit (witness e)]
  read l := l.filterMap (auditCheck S)
  read_empty := rfl
  read_append l e := by
    simp [List.filterMap_append, auditCheck_emit, hwit e]

/-- **Faithfulness (via Part 1).** Replaying a history through the verified-triple ledger
recovers the exact history with zero omission or alteration. -/
theorem verified_reputation_faithful
    (S : CompressionScheme State (Sit × A) Comm Cert)
    (witness : Sit × A → State)
    (hwit : ∀ e, S.compress (witness e) = e)
    (h : History Sit A) :
    (tripleLedgerAsAppendOnlyLog S witness hwit).read
        ((tripleLedgerAsAppendOnlyLog S witness hwit).replay h) = h :=
  appendOnlyLog_faithful (tripleLedgerAsAppendOnlyLog S witness hwit) h

/-- **Prefix preservation (via Part 1).** Appending a verified triple strictly extends
the swarm's audited reputation without altering prior entries. -/
theorem verified_reputation_prefix_preserved
    (S : CompressionScheme State (Sit × A) Comm Cert)
    (witness : Sit × A → State)
    (hwit : ∀ e, S.compress (witness e) = e)
    (h : History Sit A) (e : Sit × A) :
    (tripleLedgerAsAppendOnlyLog S witness hwit).read
        ((tripleLedgerAsAppendOnlyLog S witness hwit).replay h) <+:
      (tripleLedgerAsAppendOnlyLog S witness hwit).read
        ((tripleLedgerAsAppendOnlyLog S witness hwit).replay (h ++ [e])) :=
  appendOnlyLog_prefix_preserved (tripleLedgerAsAppendOnlyLog S witness hwit) h e

/-- **Honour bound restored (via Part 1).** Swarm reputation built from verified triples
confines all best responses to `honourableActions code h s` whenever `temptation < repCost`. -/
theorem verified_reputation_restores_honour_bound [Fintype A] [DecidableEq A]
    (S : CompressionScheme State (Sit × A) Comm Cert)
    (witness : Sit × A → State)
    (hwit : ∀ e, S.compress (witness e) = e)
    (code : HonourCode Sit A) (taskPayoff : Sit → A → ℝ) {repCost temptation : ℝ}
    (h : History Sit A) (s : Sit) {a0 aStar : A}
    (ha0 : a0 ∈ honourableActions code h s)
    (htempt : ∀ a, a ∉ honourableActions code h s → taskPayoff s a - taskPayoff s a0 ≤ temptation)
    (hrep : temptation < repCost)
    (hbest : ∀ a,
      agentPayoff code taskPayoff repCost
        (fun hist => (tripleLedgerAsAppendOnlyLog S witness hwit).read
          ((tripleLedgerAsAppendOnlyLog S witness hwit).replay hist)) h s a ≤
      agentPayoff code taskPayoff repCost
        (fun hist => (tripleLedgerAsAppendOnlyLog S witness hwit).read
          ((tripleLedgerAsAppendOnlyLog S witness hwit).replay hist)) h s aStar) :
    aStar ∈ honourableActions code h s :=
  appendOnlyLog_restores_honour_bound (tripleLedgerAsAppendOnlyLog S witness hwit)
    code taskPayoff h s ha0 htempt hrep hbest

/-- **Entropy ceiling restored (via Part 1).** Any action law supported on best responses
under the verified-triple ledger obeys `shannonEntropy p ≤ log |honourableActions|`. -/
theorem verified_reputation_restores_entropy_bound [Fintype A] [DecidableEq A]
    (S : CompressionScheme State (Sit × A) Comm Cert)
    (witness : Sit × A → State)
    (hwit : ∀ e, S.compress (witness e) = e)
    (code : HonourCode Sit A) (taskPayoff : Sit → A → ℝ) {repCost temptation : ℝ}
    (h : History Sit A) (s : Sit) {a0 : A}
    (ha0 : a0 ∈ honourableActions code h s)
    (htempt : ∀ a, a ∉ honourableActions code h s → taskPayoff s a - taskPayoff s a0 ≤ temptation)
    (hrep : temptation < repCost)
    (p : ProbDist A)
    (hrat : ∀ a, p.prob a ≠ 0 →
      ∀ a',
        agentPayoff code taskPayoff repCost
          (fun hist => (tripleLedgerAsAppendOnlyLog S witness hwit).read
            ((tripleLedgerAsAppendOnlyLog S witness hwit).replay hist)) h s a' ≤
        agentPayoff code taskPayoff repCost
          (fun hist => (tripleLedgerAsAppendOnlyLog S witness hwit).read
            ((tripleLedgerAsAppendOnlyLog S witness hwit).replay hist)) h s a) :
    shannonEntropy p ≤ Real.log ((honourableActions code h s).card : ℝ) :=
  appendOnlyLog_restores_entropy_bound (tripleLedgerAsAppendOnlyLog S witness hwit)
    code taskPayoff h s ha0 htempt hrep p hrat

/-- **Commitment-anchored unforgeability across a full swarm trajectory.**
Without assuming any `witness` section, let `xs : List State` be the true sequence of
upstream states and `ts` any list of verified triples whose commitments match `xs.map S.commit`.
Under `CommitmentBinding` and `CertificateSound`, auditing `ts` MUST recover the exact
compressed history `xs.map S.compress`. -/
theorem anchored_triples_recover_true_history
    (S : CompressionScheme State (Sit × A) Comm Cert)
    (hbind : CommitmentBinding S.commit) (hsound : CertificateSound S)
    (xs : List State) (ts : List (SignalTriple Comm (Sit × A) Cert))
    (hanchor : ts.map SignalTriple.commitment = xs.map S.commit)
    (hvalid : ∀ t ∈ ts, S.ValidTriple t) :
    ts.filterMap (auditCheck S) = xs.map S.compress := by
  induction xs generalizing ts with
  | nil =>
      cases ts with
      | nil => rfl
      | cons t ts' => simp at hanchor
  | cons x xs' ih =>
      cases ts with
      | nil => simp at hanchor
      | cons t ts' =>
          simp only [List.map_cons, List.cons.injEq] at hanchor
          have ht_val : S.verify t.commitment t.summary t.certificate = true :=
            hvalid t (by simp)
          have hsum : t.summary = S.compress x := by
            rw [hanchor.1] at ht_val
            exact unforgeable_summary_eq S hbind hsound ht_val
          have hcheck : auditCheck S t = some (S.compress x) := by
            unfold auditCheck
            rw [ht_val]
            simp [hsum]
          have hrest : ts'.filterMap (auditCheck S) = xs'.map S.compress :=
            ih ts' hanchor.2 (fun t' ht' => hvalid t' (by simp [ht']))
          simp [hcheck, hrest]

/-- **Anchored verified triples enforce the Part 1 honour dominance inequality.**
When an agent's reputation is audited from a commitment-anchored sequence of verified
triples, the visible history equals `xs.map S.compress ++ [(s, a)]`, so every honourable
action strictly dominates every dishonourable action whenever `temptation < repCost`. -/
theorem anchored_verified_reputation_enforces_honour [Fintype A] [DecidableEq A]
    (S : CompressionScheme State (Sit × A) Comm Cert)
    (hbind : CommitmentBinding S.commit) (hsound : CertificateSound S)
    (code : HonourCode Sit A) (taskPayoff : Sit → A → ℝ) {repCost temptation : ℝ}
    (xs : List State) (ts : List (SignalTriple Comm (Sit × A) Cert))
    (hanchor : ts.map SignalTriple.commitment = xs.map S.commit)
    (hvalid : ∀ t ∈ ts, S.ValidTriple t)
    (s : Sit) {a0 a : A}
    (x0 x1 : State) (hx0 : S.compress x0 = (s, a0)) (hx1 : S.compress x1 = (s, a))
    (t0 t1 : SignalTriple Comm (Sit × A) Cert)
    (ht0c : t0.commitment = S.commit x0) (ht0v : S.ValidTriple t0)
    (ht1c : t1.commitment = S.commit x1) (ht1v : S.ValidTriple t1)
    (ha0 : a0 ∈ honourableActions code (xs.map S.compress) s)
    (ha : a ∉ honourableActions code (xs.map S.compress) s)
    (htempt : taskPayoff s a - taskPayoff s a0 ≤ temptation)
    (hrep : temptation < repCost) :
    taskPayoff s a - repPenalty code repCost ((ts ++ [t1]).filterMap (auditCheck S)) <
      taskPayoff s a0 - repPenalty code repCost ((ts ++ [t0]).filterMap (auditCheck S)) := by
  have hhist0 : (ts ++ [t0]).filterMap (auditCheck S) = xs.map S.compress ++ [(s, a0)] := by
    have h := anchored_triples_recover_true_history S hbind hsound (xs ++ [x0]) (ts ++ [t0])
      (by simp [List.map_append, hanchor, ht0c])
      (by
        intro t ht
        rcases List.mem_append.mp ht with ht' | ht'
        · exact hvalid t ht'
        · simp only [List.mem_singleton] at ht'
          rw [ht']; exact ht0v)
    simpa [List.map_append, hx0] using h
  have hhist1 : (ts ++ [t1]).filterMap (auditCheck S) = xs.map S.compress ++ [(s, a)] := by
    have h := anchored_triples_recover_true_history S hbind hsound (xs ++ [x1]) (ts ++ [t1])
      (by simp [List.map_append, hanchor, ht1c])
      (by
        intro t ht
        rcases List.mem_append.mp ht with ht' | ht'
        · exact hvalid t ht'
        · simp only [List.mem_singleton] at ht'
          rw [ht']; exact ht1v)
    simpa [List.map_append, hx1] using h
  rw [hhist0, hhist1]
  exact honour_strictly_dominates_dishonour code taskPayoff (xs.map S.compress) s
    ha0 ha htempt hrep

end VerifiedReputationAuditLog

end

open Lean in
run_cmd do
  let declarations := (← getEnv).constants.foldStage2
    (fun names name _ => names.push name) (#[] : Array Name)
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut used : Array Name := #[]
  for name in declarations do
    let axioms ← collectAxioms name
    let unexpected := axioms.filter fun axiomName => !allowed.contains axiomName
    unless unexpected.isEmpty do
      throwError "collectAxioms {name}: unexpected axioms {unexpected.toList}"
    for axiomName in axioms do
      unless used.contains axiomName do
        used := used.push axiomName
  let found := allowed.filter used.contains
  logInfo m!"Lean.collectAxioms: {declarations.size} declarations, axioms {found.toList}, 0 unexpected"

end Unification.Anthro.Swarm.CertifiedCompression
