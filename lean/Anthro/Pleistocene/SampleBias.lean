/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Unification.Anthro.Price
import FortyTwo.Bridge.Historiography
import Anthro.Pleistocene.EcologicalForms
import Mathlib.Tactic

/-!
# Habitat Selection Bias in the Ethnographic Forager Sample

Formalises the selection-bias lemma behind M. Singh & L. Glowacki (2022), "Human social
organization during the Late Pleistocene: Beyond the nomadic-egalitarian model", *Evolution and
Human Behavior* 43(5): 418–431, doi `10.1016/j.evolhumbehav.2022.07.003`: recent foragers come
disproportionately from marginal habitats, so inferring the unconditional Pleistocene distribution
of organisational forms from a marginal-habitat sample incurs an exact selection bias unless form
is independent of habitat.

## Spine connections

* Imports `Unification.Anthro.Price` (`whole`): proves that habitat selection bias for any finite
  habitat mixture equals `wCov s q ret (fun h => prob h f) / wMean s q ret` via the faithful-
  transmission Price equation (`price_equation_div` + `transmissionTerm_faithful`).
* Imports `FortyTwo.Bridge.Historiography`: connects disproportionate retention in marginal versus
  productive habitats to `PreservationOperator.drowned_coast_preservation_bias` and
  `archive_bias_invariant_under_sampling_effort` (more sampling within a biased ethnographic frame
  never removes habitat selection bias).

## Epistemic boundary

* The selection-bias identities and independence equivalences below are **PROVED**.
* The empirical inference that recent foragers actually over-represent marginal habitats relative
  to Late Pleistocene human populations — and therefore that the nomadic-egalitarian template
  overstates the Late Pleistocene prevalence of mobile egalitarian bands — is **THESIS** (not
  proved by mathematics).
-/

namespace Anthro.Pleistocene.SampleBias

noncomputable section

open Finset
open Unification.Anthro.Price
open FortyTwo.Bridge.Historiography

/-! ## General Finite-Habitat Selection Bias via `Unification.Anthro.Price` -/

section GeneralHabitats

variable {H F : Type*}

/-- Unconditional prevalence of organisational form `f` across a finite habitat mixture `s` with
prior habitat distribution `q : H → ℝ` and habitat-specific form distribution `prob : H → F → ℝ`.
DEFINITION. -/
def uncondFormProb (s : Finset H) (q : H → ℝ) (prob : H → F → ℝ) (f : F) : ℝ :=
  wMean s q (fun h => prob h f)

/-- Ethnographically sampled prevalence of form `f` when habitat `h` enters the sample with
retention/sampling weight `ret h`. DEFINITION. -/
def sampledFormProb (s : Finset H) (q ret : H → ℝ) (prob : H → F → ℝ) (f : F) : ℝ :=
  descendantMean s q ret (fun h => prob h f)

/-- Exact selection bias of habitat-weighted sampling for form `f`. DEFINITION. -/
def selectionBias (s : Finset H) (q ret : H → ℝ) (prob : H → F → ℝ) (f : F) : ℝ :=
  sampledFormProb s q ret prob f - uncondFormProb s q prob f

/-- **PROVED (Price-covariance representation of sample selection bias).**
In any finite habitat mixture `s` with prior weights `∑ h ∈ s, q h = 1` and nonzero mean
retention `wMean s q ret ≠ 0`, the exact selection bias for form `f` equals the weighted
covariance between habitat retention and habitat-conditional form prevalence divided by mean
retention: `Cov(ret, prob(·, f)) / E[ret]`. -/
theorem selection_bias_eq_cov_div_mean (s : Finset H) {q ret : H → ℝ}
    (hq : ∑ h ∈ s, q h = 1) (hret : wMean s q ret ≠ 0) (prob : H → F → ℝ) (f : F) :
    selectionBias s q ret prob f =
      wCov s q ret (fun h => prob h f) / wMean s q ret := by
  have h := price_equation_div hq hret (fun h => prob h f) (fun h => prob h f)
  rw [transmissionTerm_faithful, zero_div, add_zero] at h
  exact h

/-- **PROVED.** In any finite habitat mixture `s` with `∑ h ∈ s, q h = 1` and
`wMean s q ret ≠ 0`, if form `f` has constant conditional prevalence `c` across all habitats in
the support of `q`, selection bias vanishes identically. -/
theorem selection_bias_zero_of_habitat_independent (s : Finset H) {q ret : H → ℝ}
    (hq : ∑ h ∈ s, q h = 1) (hret : wMean s q ret ≠ 0) (prob : H → F → ℝ) (f : F) (c : ℝ)
    (hind : ∀ h ∈ s, q h ≠ 0 → prob h f = c) :
    selectionBias s q ret prob f = 0 := by
  rw [selection_bias_eq_cov_div_mean s hq hret prob f,
      wCov_zero_of_eq_on_support hq ret (fun h => prob h f) c hind, zero_div]

/-! ### Conditioning on a Marginal Subset `M ⊆ s` -/

/-- Conditional prevalence of form `f` on a subset `M` of habitats under prior `q`. DEFINITION. -/
def subsetCondMean (q : H → ℝ) (M : Finset H) (prob : H → F → ℝ) (f : F) : ℝ :=
  (∑ h ∈ M, q h * prob h f) / (∑ h ∈ M, q h)

/-- **PROVED (Exact subset-conditioning bias).** For any subset `M ⊆ s` of marginal habitats with
prior mass `W_M = ∑ h ∈ M, q h` satisfying `0 < W_M < 1` (where `∑ h ∈ s, q h = 1`), the
difference between the conditional prevalence of form `f` on `M` and its unconditional prevalence
on `s` is exactly `(1 - W_M) * (P(f | M) - P(f | s \ M))`. -/
theorem subset_conditioning_bias_eq [DecidableEq H] (s M : Finset H) (hMs : M ⊆ s)
    {q : H → ℝ} (hq : ∑ h ∈ s, q h = 1)
    (hM_pos : 0 < ∑ h ∈ M, q h) (hM_lt : ∑ h ∈ M, q h < 1)
    (prob : H → F → ℝ) (f : F) :
    subsetCondMean q M prob f - uncondFormProb s q prob f =
      (1 - ∑ h ∈ M, q h) *
        (subsetCondMean q M prob f - subsetCondMean q (s \ M) prob f) := by
  have hsplit_q : ∑ h ∈ s \ M, q h + ∑ h ∈ M, q h = 1 := by
    rw [Finset.sum_sdiff hMs, hq]
  have hC_eq : ∑ h ∈ s \ M, q h = 1 - ∑ h ∈ M, q h := by linarith
  have hC_pos : 0 < ∑ h ∈ s \ M, q h := by linarith
  have hsplit_p :
      ∑ h ∈ s \ M, q h * prob h f + ∑ h ∈ M, q h * prob h f =
      ∑ h ∈ s, q h * prob h f :=
    Finset.sum_sdiff hMs
  unfold subsetCondMean uncondFormProb wMean
  rw [← hsplit_p, hC_eq]
  have hM_ne : ∑ h ∈ M, q h ≠ 0 := hM_pos.ne'
  have hC_ne : 1 - ∑ h ∈ M, q h ≠ 0 := by linarith
  field_simp [hM_ne, hC_ne]
  ring

/-- **PROVED.** For a marginal subset `M ⊆ s` with `0 < W_M < 1`, the conditional prevalence on
`M` equals the unconditional prevalence on `s` if and only if the conditional prevalences on `M`
and on its complement `s \ M` are equal. -/
theorem subset_conditioning_bias_zero_iff [DecidableEq H] (s M : Finset H) (hMs : M ⊆ s)
    {q : H → ℝ} (hq : ∑ h ∈ s, q h = 1)
    (hM_pos : 0 < ∑ h ∈ M, q h) (hM_lt : ∑ h ∈ M, q h < 1)
    (prob : H → F → ℝ) (f : F) :
    subsetCondMean q M prob f - uncondFormProb s q prob f = 0 ↔
      subsetCondMean q M prob f = subsetCondMean q (s \ M) prob f := by
  rw [subset_conditioning_bias_eq s M hMs hq hM_pos hM_lt prob f, mul_eq_zero]
  have h1 : 1 - ∑ h ∈ M, q h ≠ 0 := by linarith
  simp [h1, sub_eq_zero]

end GeneralHabitats

/-! ## Two-Stratum Habitat Mixture: Marginal vs. Productive Habitats -/

section TwoStratum

variable {F : Type*}

/-- Unconditional prevalence of form `f` in a two-stratum habitat mixture where marginal habitats
have prior weight `qM` and productive habitats have prior weight `1 - qM`. DEFINITION. -/
def twoStratumUncond (qM : ℝ) (pM pR : F → ℝ) (f : F) : ℝ :=
  qM * pM f + (1 - qM) * pR f

/-- Sampled prevalence of form `f` when marginal habitats enter the ethnographic sample with
retention rate `sM` and productive habitats with retention rate `sR`. DEFINITION. -/
def twoStratumSampled (qM sM sR : ℝ) (pM pR : F → ℝ) (f : F) : ℝ :=
  (qM * sM * pM f + (1 - qM) * sR * pR f) / (qM * sM + (1 - qM) * sR)

/-- **PROVED (Exact disproportionate-sampling selection bias).**
Whenever the total sample weight `qM * sM + (1 - qM) * sR` is nonzero, the exact bias of the
sampled prevalence relative to the unconditional prevalence is
`(qM * (1 - qM) * (sM - sR) / (qM * sM + (1 - qM) * sR)) * (pM f - pR f)`. -/
theorem twoStratum_selection_bias_eq (qM sM sR : ℝ)
    (hden : qM * sM + (1 - qM) * sR ≠ 0) (pM pR : F → ℝ) (f : F) :
    twoStratumSampled qM sM sR pM pR f - twoStratumUncond qM pM pR f =
      (qM * (1 - qM) * (sM - sR) / (qM * sM + (1 - qM) * sR)) * (pM f - pR f) := by
  unfold twoStratumSampled twoStratumUncond
  field_simp [hden]
  ring

/-- **PROVED (Exact vanishing iff form is independent of habitat — disproportionate sample).**
In a genuine two-stratum mixture (`0 < qM < 1`) where marginal habitats are strictly
over-represented in the sample (`0 ≤ sR < sM`), the sampled prevalence of form `f` equals the
unconditional prevalence **if and only if** `pM f = pR f`. -/
theorem twoStratum_selection_bias_zero_iff {qM sM sR : ℝ}
    (hq0 : 0 < qM) (hq1 : qM < 1) (hsR : 0 ≤ sR) (hs : sR < sM)
    (pM pR : F → ℝ) (f : F) :
    twoStratumSampled qM sM sR pM pR f - twoStratumUncond qM pM pR f = 0 ↔
      pM f = pR f := by
  have hsM : 0 < sM := lt_of_le_of_lt hsR hs
  have hden_pos : 0 < qM * sM + (1 - qM) * sR := by nlinarith
  rw [twoStratum_selection_bias_eq qM sM sR hden_pos.ne' pM pR f, mul_eq_zero]
  have hfac_pos : 0 < qM * (1 - qM) * (sM - sR) / (qM * sM + (1 - qM) * sR) :=
    div_pos (mul_pos (mul_pos hq0 (by linarith)) (by linarith)) hden_pos
  simp [hfac_pos.ne', sub_eq_zero]

/-- **PROVED (Full-distribution independence equivalence).** Under the same mixture and
over-representation hypotheses (`0 < qM < 1`, `0 ≤ sR < sM`), the sampled distribution of forms
agrees with the unconditional distribution across all forms `f : F` **if and only if** the form
distribution is independent of habitat (`∀ f, pM f = pR f`). -/
theorem twoStratum_distribution_unbiased_iff {qM sM sR : ℝ}
    (hq0 : 0 < qM) (hq1 : qM < 1) (hsR : 0 ≤ sR) (hs : sR < sM)
    (pM pR : F → ℝ) :
    (∀ f : F, twoStratumSampled qM sM sR pM pR f = twoStratumUncond qM pM pR f) ↔
      (∀ f : F, pM f = pR f) := by
  constructor
  · intro h f
    exact (twoStratum_selection_bias_zero_iff hq0 hq1 hsR hs pM pR f).mp (sub_eq_zero.mpr (h f))
  · intro h f
    exact sub_eq_zero.mp ((twoStratum_selection_bias_zero_iff hq0 hq1 hsR hs pM pR f).mpr (h f))

/-- **PROVED (Exact bias of pure marginal conditioning).** Conditioning exclusively on marginal
habitats (`sM = 1, sR = 0`) yields exact bias `(1 - qM) * (pM f - pR f)`. -/
theorem marginal_conditioning_bias_eq (qM : ℝ) (pM pR : F → ℝ) (f : F) :
    pM f - twoStratumUncond qM pM pR f = (1 - qM) * (pM f - pR f) := by
  unfold twoStratumUncond
  ring

/-- **PROVED (Pure marginal conditioning vanishes iff independent of habitat).** Whenever
productive habitats have positive prior weight (`qM < 1`), the distribution of forms conditional
on marginal habitat equals the unconditional distribution **if and only if** organisational form
is independent of habitat (`∀ f, pM f = pR f`). -/
theorem marginal_conditioning_distribution_unbiased_iff {qM : ℝ} (hq1 : qM < 1)
    (pM pR : F → ℝ) :
    (∀ f : F, pM f = twoStratumUncond qM pM pR f) ↔ (∀ f : F, pM f = pR f) := by
  have h1 : 1 - qM ≠ 0 := by linarith
  constructor
  · intro h f
    have hsub : pM f - twoStratumUncond qM pM pR f = 0 := sub_eq_zero.mpr (h f)
    rw [marginal_conditioning_bias_eq qM pM pR f, mul_eq_zero] at hsub
    rcases hsub with hzero | hdiff
    · exact absurd hzero h1
    · exact sub_eq_zero.mp hdiff
  · intro h f
    have hsub : pM f - twoStratumUncond qM pM pR f = 0 := by
      rw [marginal_conditioning_bias_eq, h f, sub_self, mul_zero]
    exact sub_eq_zero.mp hsub

/-- **PROVED (Direction of bias).** When marginal habitats are strictly over-represented
(`0 < qM < 1`, `0 ≤ sR < sM`):
1. Any form more common in marginal habitats (`pR f < pM f`) is strictly over-represented in the
   sample relative to the unconditional mixture.
2. Any form more common in productive habitats (`pM f < pR f`) is strictly under-represented. -/
theorem marginal_bias_direction {qM sM sR : ℝ}
    (hq0 : 0 < qM) (hq1 : qM < 1) (hsR : 0 ≤ sR) (hs : sR < sM)
    (pM pR : F → ℝ) (f : F) :
    (pR f < pM f → twoStratumUncond qM pM pR f < twoStratumSampled qM sM sR pM pR f) ∧
    (pM f < pR f → twoStratumSampled qM sM sR pM pR f < twoStratumUncond qM pM pR f) := by
  have hsM : 0 < sM := lt_of_le_of_lt hsR hs
  have hden_pos : 0 < qM * sM + (1 - qM) * sR := by nlinarith
  have hfac_pos : 0 < qM * (1 - qM) * (sM - sR) / (qM * sM + (1 - qM) * sR) :=
    div_pos (mul_pos (mul_pos hq0 (by linarith)) (by linarith)) hden_pos
  have heq := twoStratum_selection_bias_eq qM sM sR hden_pos.ne' pM pR f
  constructor
  · intro hlt
    have hpos : 0 < twoStratumSampled qM sM sR pM pR f - twoStratumUncond qM pM pR f := by
      rw [heq]; exact mul_pos hfac_pos (by linarith)
    linarith
  · intro hlt
    have hneg : twoStratumSampled qM sM sR pM pR f - twoStratumUncond qM pM pR f < 0 := by
      rw [heq]
      have : pM f - pR f < 0 := by linarith
      exact mul_neg_of_pos_of_neg hfac_pos this
    linarith

/-! ## Bridge to `FortyTwo.Bridge.Historiography.PreservationOperator` -/

/-- Constructs a `PreservationOperator` whose surviving/retained stratum is marginal habitats
(`trueInland := qM`, `survInland := sM`) and whose under-retained stratum is productive habitats
(`trueCoastal := 1 - qM`, `survCoastal := sR`). DEFINITION. -/
def marginalPreservationOp {qM sM sR : ℝ}
    (hq0 : 0 < qM) (hq1 : qM < 1) (hsM : 0 ≤ sM) (hsR : 0 ≤ sR) :
    PreservationOperator where
  trueInland := qM
  trueCoastal := 1 - qM
  trueInland_pos := hq0
  trueCoastal_pos := by linarith
  survInland := sM
  survCoastal := sR
  survInland_nonneg := hsM
  survCoastal_nonneg := hsR

/-- **PROVED (Bridge to `FortyTwo.Bridge.Historiography`).** For a form exclusive to marginal
habitats (`pM f = 1, pR f = 0`), the ethnographic sample reproduces `PreservationOperator`:
1. `twoStratumUncond` equals `trueInlandShare` and `twoStratumSampled` equals
   `archivedInlandShare 1`.
2. Whenever `sR < sM`, the sampled share strictly overestimates the true share
   (via `drowned_coast_preservation_bias`).
3. Increasing ethnographic sampling effort by any `effort > 0` leaves the biased sampled share
   unchanged (via `archive_bias_invariant_under_sampling_effort`). -/
theorem ethnographic_sample_matches_preservation_operator {qM sM sR : ℝ}
    (hq0 : 0 < qM) (hq1 : qM < 1) (hsR : 0 ≤ sR) (hs : sR < sM)
    (pM pR : F → ℝ) (f : F) (hpM : pM f = 1) (hpR : pR f = 0) :
    let P := marginalPreservationOp hq0 hq1 (le_of_lt (lt_of_le_of_lt hsR hs)) hsR
    twoStratumUncond qM pM pR f = P.trueInlandShare ∧
    twoStratumSampled qM sM sR pM pR f = P.archivedInlandShare 1 ∧
    P.trueInlandShare < P.archivedInlandShare 1 ∧
    (∀ effort : ℝ, 0 < effort → P.archivedInlandShare effort = P.archivedInlandShare 1) := by
  intro P
  refine ⟨?_, ?_, P.drowned_coast_preservation_bias hs,
    fun effort heff => P.archive_bias_invariant_under_sampling_effort heff⟩
  · unfold twoStratumUncond PreservationOperator.trueInlandShare P marginalPreservationOp
    rw [hpM, hpR]
    ring
  · unfold twoStratumSampled PreservationOperator.archivedInlandShare
      PreservationOperator.archivedInland PreservationOperator.archivedCoastal P
      marginalPreservationOp
    rw [hpM, hpR]
    simp

end TwoStratum

end

end Anthro.Pleistocene.SampleBias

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
