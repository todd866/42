/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Unification.Anthro.PoliticalEconomy.Tiers

/-!
# Module 8: The Layered Stack (Truth Layer + High-D Applier Layer)

Separates a system into two architectural layers:
1. **Truth layer (low-D, uncensored):** estimates population/cell-conditional statistics
   without censoring informative partition-level variation.
2. **Applier layer (high-D judgement):** uses individual-level context to adjudicate
   individual verdicts rather than applying low-D statistical readouts mechanically as
   verdicts.

## Main results

1. **Censoring the truth layer loses accuracy (`censoring_truth_layer_loses_accuracy`,
   `censoring_strictly_loses_accuracy`):**
   Directly invoking `Unification.Anthro.Price.law_of_total_variance`, suppressing the
   partition-level conditional mean at the truth layer increases population mean squared
   error by exactly `betweenVar = wVar G (groupWeight s q grp) (groupMean s q grp z) ≥ 0`,
   strictly positive whenever cells have distinct conditional means.
2. **Unconnected truth layer applied as verdicts incurs exact `Badge` misclassification cost
   (`unconnected_truth_incurs_badge_misclassification`,
   `unconnected_total_verdict_cost`):**
   Directly invoking `Unification.Anthro.Badge.cue_misdirected_cost`, applying a low-D
   cue with error `e` directly as individual verdicts incurs false-positive cost
   `(1 - q) * e * cFP` (and total verdict cost `(1 - q) * e * cFP + q * e * cFN`).
3. **The layered stack weakly dominates both (`stacked_weakly_dominates_both`,
   `stacked_strictly_dominates_both`, `stacked_combined_loss_le_both`):**
   Pairing an uncensored truth layer (`truthMSE = truthMSEUncensored`) with a high-D
   applier layer (`0 ≤ eApp ≤ e`) weakly Pareto-dominates both (i) a censored truth layer
   and (ii) an unconnected truth layer applied directly as verdicts, saving
   `betweenVar` in truth MSE against (i) and `(1 - q) * (e - eApp) * cFP` in false-positive
   verdict cost against (ii).

## Verified medical parameterisation (CONJECTURE)

* A. S. Levey, L. A. Stevens, C. H. Schmid et al. (2009), *A New Equation to Estimate
  Glomerular Filtration Rate*, Annals of Internal Medicine **150**(9), 604–612,
  doi `10.7326/0003-4819-150-9-200905050-00006` (original CKD-EPI race coefficient).
* L. A. Inker, N. D. Eneanya, J. Coresh et al. (2021), *New Creatinine- and Cystatin
  C–Based Equations to Estimate GFR without Race*, New England Journal of Medicine
  **385**(19), 1737–1749, doi `10.1056/nejmoa2102953`.
* C. Delgado, M. Baweja, D. C. Crews et al. (2021/2022), *A Unifying Approach for GFR
  Estimation: Recommendations of the NKF-ASN Task Force on Reassessing the Inclusion of
  Race in Diagnosing Kidney Disease*, JASN **32**(12), 2994–3015,
  doi `10.1681/asn.2021070988`; AJKD **79**(2), 268–288.e1,
  doi `10.1053/j.ajkd.2021.08.003`.

**CONJECTURE (`egfrConjecture`):** Mapping the transition from race-corrected creatinine
eGFR (Levey et al. 2009) toward race-free creatinine + cystatin C estimation (Inker et al.
2021; Delgado et al. 2021/2022) onto the layered-stack tradeoff — keeping population
epidemiological variation measurable while replacing coarse demographic multipliers with
higher-dimensional individual clinical biomarkers at the applier layer — is an explicit
`ClaimStatus.conjecture` parameterisation, not a theorem of this module.
-/

namespace Unification.Anthro.PoliticalEconomy.LayeredStack

noncomputable section

open Finset BigOperators
open Unification.Anthro.Price
open Unification.Anthro.Badge

section TruthLayer

variable {ι γ : Type*} [DecidableEq γ]

/-- Truth-layer MSE when cell-level information is censored (predicting only the
population grand mean `wMean s q z`), equal to total variance `wVar s q z`. -/
def truthMSECensored (s : Finset ι) (q z : ι → ℝ) : ℝ :=
  wVar s q z

/-- Truth-layer MSE when cell-level conditional means are uncensored, equal to the
expected within-cell variance `E_G[Var_g(z)]`. -/
def truthMSEUncensored (s : Finset ι) (G : Finset γ) (grp : ι → γ) (q z : ι → ℝ) : ℝ :=
  wMean G (groupWeight s q grp) (fun g => withinGroupCov s q grp z z g)

/-- Between-cell variance of conditional means `Var_G(E[z | g])`. -/
def truthBetweenVar (s : Finset ι) (G : Finset γ) (grp : ι → γ) (q z : ι → ℝ) : ℝ :=
  wVar G (groupWeight s q grp) (groupMean s q grp z)

/-- **Censoring the truth layer loses exact accuracy `betweenVar`:**
Directly from `Price.law_of_total_variance`,
`truthMSECensored - truthMSEUncensored = truthBetweenVar ≥ 0`. -/
theorem censoring_truth_layer_loses_accuracy {s : Finset ι} {G : Finset γ} {grp : ι → γ}
    (hgrp : ∀ i ∈ s, grp i ∈ G) {q : ι → ℝ}
    (hq : ∑ i ∈ s, q i = 1) (hq0 : ∀ i ∈ s, 0 ≤ q i) (z : ι → ℝ) :
    truthMSECensored s q z - truthMSEUncensored s G grp q z =
      truthBetweenVar s G grp q z ∧
      truthMSEUncensored s G grp q z ≤ truthMSECensored s q z := by
  have hltv := law_of_total_variance hgrp hq hq0 z
  have hdiff : truthMSECensored s q z - truthMSEUncensored s G grp q z =
      truthBetweenVar s G grp q z := by
    unfold truthMSECensored truthMSEUncensored truthBetweenVar
    linarith
  have hnn : 0 ≤ truthBetweenVar s G grp q z := by
    unfold truthBetweenVar wVar wCov
    refine Finset.sum_nonneg fun g _ => ?_
    have hgw : 0 ≤ groupWeight s q grp g := by
      unfold groupWeight groupFiber
      exact Finset.sum_nonneg fun i hi => hq0 i (Finset.mem_filter.mp hi).1
    rw [mul_assoc]
    exact mul_nonneg hgw (mul_self_nonneg _)
  exact ⟨hdiff, by linarith⟩

/-- Censoring strictly loses truth-layer accuracy whenever between-cell variance is positive. -/
theorem censoring_strictly_loses_accuracy {s : Finset ι} {G : Finset γ} {grp : ι → γ}
    (hgrp : ∀ i ∈ s, grp i ∈ G) {q : ι → ℝ}
    (hq : ∑ i ∈ s, q i = 1) (hq0 : ∀ i ∈ s, 0 ≤ q i) (z : ι → ℝ)
    (hpos : 0 < truthBetweenVar s G grp q z) :
    truthMSEUncensored s G grp q z < truthMSECensored s q z := by
  have h := (censoring_truth_layer_loses_accuracy hgrp hq hq0 z).1
  linarith

end TruthLayer

section ApplierLayer

variable {ι : Type*} [DecidableEq ι] {s : Finset ι}

/-- Verdict false-positive cost under error rate `e` using `Badge.misdirectedCost`. -/
def verdictFalsePositiveCost (P : Finpartition s) (focal : ↥s)
    (partners : Unification.Landauer.ProbDist (↥s)) (cFP e : ℝ) : ℝ :=
  misdirectedCost P focal partners cFP (cueAggression P focal e)

/-- Total verdict misclassification cost (false positive + false negative) at error `e`. -/
def verdictTotalCost (P : Finpartition s) (focal : ↥s)
    (partners : Unification.Landauer.ProbDist (↥s)) (cFP cFN e : ℝ) : ℝ :=
  misdirectedCost P focal partners cFP (cueAggression P focal e) +
    missedThreatCost P focal partners cFN (cueAggression P focal e)

/-- **Unconnected truth layer applied directly as verdicts incurs exact `Badge` cost:**
False-positive verdict loss equals `(1 - q) * e * cFP` where `q = Badge.overlap`. -/
theorem unconnected_truth_incurs_badge_misclassification (P : Finpartition s) (focal : ↥s)
    (partners : Unification.Landauer.ProbDist (↥s)) (cFP e : ℝ) :
    verdictFalsePositiveCost P focal partners cFP e =
      (1 - overlap P focal partners) * e * cFP :=
  cue_misdirected_cost P focal partners cFP e

/-- Exact total verdict misclassification cost at error rate `e`:
`(1 - q) * e * cFP + q * e * cFN`. -/
theorem unconnected_total_verdict_cost (P : Finpartition s) (focal : ↥s)
    (partners : Unification.Landauer.ProbDist (↥s)) (cFP cFN e : ℝ) :
    verdictTotalCost P focal partners cFP cFN e =
      (1 - overlap P focal partners) * e * cFP + overlap P focal partners * e * cFN := by
  unfold verdictTotalCost
  rw [cue_misdirected_cost, cue_missed_threat_cost]

/-- **High-D applier layer reduces verdict false-positive cost by `(1 - q) * (e - eApp) * cFP`:**
When high-D individual adjudication reduces verdict error from `e` to `eApp ≤ e`,
false-positive and total verdict costs both fall weakly (and strictly when `eApp < e`). -/
theorem applier_reduces_verdict_cost (P : Finpartition s) (focal : ↥s)
    (partners : Unification.Landauer.ProbDist (↥s)) {cFP cFN e eApp : ℝ}
    (hFP : 0 ≤ cFP) (hFN : 0 ≤ cFN) (herr : eApp ≤ e) :
    verdictFalsePositiveCost P focal partners cFP eApp ≤
        verdictFalsePositiveCost P focal partners cFP e ∧
      verdictFalsePositiveCost P focal partners cFP e -
        verdictFalsePositiveCost P focal partners cFP eApp =
          (1 - overlap P focal partners) * (e - eApp) * cFP ∧
      verdictTotalCost P focal partners cFP cFN eApp ≤
        verdictTotalCost P focal partners cFP cFN e := by
  have hq0 : 0 ≤ overlap P focal partners := overlap_nonneg P focal partners
  have hq1 : 0 ≤ 1 - overlap P focal partners := sub_nonneg.mpr (overlap_le_one P focal partners)
  have hde : 0 ≤ e - eApp := sub_nonneg.mpr herr
  rw [unconnected_truth_incurs_badge_misclassification,
    unconnected_truth_incurs_badge_misclassification,
    unconnected_total_verdict_cost, unconnected_total_verdict_cost]
  refine ⟨?_, by ring, ?_⟩
  · have h1 : 0 ≤ (1 - overlap P focal partners) * (e - eApp) * cFP :=
      mul_nonneg (mul_nonneg hq1 hde) hFP
    linarith
  · have h1 : 0 ≤ (1 - overlap P focal partners) * (e - eApp) * cFP :=
      mul_nonneg (mul_nonneg hq1 hde) hFP
    have h2 : 0 ≤ overlap P focal partners * (e - eApp) * cFN :=
      mul_nonneg (mul_nonneg hq0 hde) hFN
    linarith

/-- Joint weighted loss of a two-layer architecture:
`λ * truthMSE + verdictTotalCost` with truth-accuracy weight `λ ≥ 0`. -/
def combinedSystemLoss (lam truthMSE verdictLoss : ℝ) : ℝ :=
  lam * truthMSE + verdictLoss

/-- **Layered stack weakly dominates both censoring and unconnected low-D verdicts:**
Comparing:
1. Censored truth layer + applier (`truthMSECensored`, `eApp`),
2. Unconnected uncensored truth layer applied directly as verdicts (`truthMSEUncensored`, `e`),
3. Layered stack: uncensored truth layer + high-D applier (`truthMSEUncensored`, `eApp`),
for any `0 ≤ eApp ≤ e`, `0 ≤ cFP`, `0 ≤ cFN`, and `0 ≤ λ`, the layered stack has
truth MSE `≤` (1), verdict cost `≤` (2), and combined loss `≤` BOTH (1) and (2). -/
theorem stacked_weakly_dominates_both {γ : Type*} [DecidableEq γ]
    {G : Finset γ} {grp : ι → γ} (hgrp : ∀ i ∈ s, grp i ∈ G)
    {prob : ι → ℝ} (hprob : ∑ i ∈ s, prob i = 1) (hprob0 : ∀ i ∈ s, 0 ≤ prob i)
    (z : ι → ℝ) (P : Finpartition s) (focal : ↥s)
    (partners : Unification.Landauer.ProbDist (↥s))
    {cFP cFN e eApp lam : ℝ}
    (hFP : 0 ≤ cFP) (hFN : 0 ≤ cFN) (herr : eApp ≤ e) (hlam : 0 ≤ lam) :
    let mseStack := truthMSEUncensored s G grp prob z
    let mseCensored := truthMSECensored s prob z
    let vStack := verdictTotalCost P focal partners cFP cFN eApp
    let vUnconnected := verdictTotalCost P focal partners cFP cFN e
    mseStack ≤ mseCensored ∧
      vStack ≤ vUnconnected ∧
      combinedSystemLoss lam mseStack vStack ≤
        combinedSystemLoss lam mseCensored vStack ∧
      combinedSystemLoss lam mseStack vStack ≤
        combinedSystemLoss lam mseStack vUnconnected := by
  have htruth := (censoring_truth_layer_loses_accuracy hgrp hprob hprob0 z).2
  have hverdict := (applier_reduces_verdict_cost P focal partners hFP hFN herr).2.2
  dsimp only
  refine ⟨htruth, hverdict, ?_, ?_⟩
  · unfold combinedSystemLoss
    have : lam * truthMSEUncensored s G grp prob z ≤ lam * truthMSECensored s prob z :=
      mul_le_mul_of_nonneg_left htruth hlam
    linarith
  · unfold combinedSystemLoss
    linarith

/-- **Strict dominance under non-degenerate heterogeneity and applier improvement:**
When `betweenVar > 0`, `λ > 0`, `eApp < e`, and `(1 - q) * cFP + q * cFN > 0`, the
layered stack strictly beats BOTH censoring and unconnected low-D verdicts. -/
theorem stacked_strictly_dominates_both {γ : Type*} [DecidableEq γ]
    {G : Finset γ} {grp : ι → γ} (hgrp : ∀ i ∈ s, grp i ∈ G)
    {prob : ι → ℝ} (hprob : ∑ i ∈ s, prob i = 1) (hprob0 : ∀ i ∈ s, 0 ≤ prob i)
    (z : ι → ℝ) (P : Finpartition s) (focal : ↥s)
    (partners : Unification.Landauer.ProbDist (↥s))
    {cFP cFN e eApp lam : ℝ}
    (hbetween : 0 < truthBetweenVar s G grp prob z)
    (hlam : 0 < lam) (herr : eApp < e)
    (hcost : 0 < (1 - overlap P focal partners) * cFP + overlap P focal partners * cFN) :
    let mseStack := truthMSEUncensored s G grp prob z
    let mseCensored := truthMSECensored s prob z
    let vStack := verdictTotalCost P focal partners cFP cFN eApp
    let vUnconnected := verdictTotalCost P focal partners cFP cFN e
    combinedSystemLoss lam mseStack vStack <
        combinedSystemLoss lam mseCensored vStack ∧
      combinedSystemLoss lam mseStack vStack <
        combinedSystemLoss lam mseStack vUnconnected := by
  have htruth : truthMSEUncensored s G grp prob z < truthMSECensored s prob z :=
    censoring_strictly_loses_accuracy hgrp hprob hprob0 z hbetween
  have hv : verdictTotalCost P focal partners cFP cFN eApp <
      verdictTotalCost P focal partners cFP cFN e := by
    rw [unconnected_total_verdict_cost, unconnected_total_verdict_cost]
    have hdiff :
        ((1 - overlap P focal partners) * e * cFP + overlap P focal partners * e * cFN) -
          ((1 - overlap P focal partners) * eApp * cFP +
            overlap P focal partners * eApp * cFN) =
          (e - eApp) * ((1 - overlap P focal partners) * cFP +
            overlap P focal partners * cFN) := by ring
    have hpos : 0 < (e - eApp) *
        ((1 - overlap P focal partners) * cFP + overlap P focal partners * cFN) :=
      mul_pos (sub_pos.mpr herr) hcost
    linarith
  dsimp only
  unfold combinedSystemLoss
  exact ⟨by nlinarith, by linarith⟩

end ApplierLayer

section MedicalParameterisation

/-- Parameterisation of the layered stack for a medical estimation problem (no identity
primitives: only numeric variance, error, and clinical cost parameters). -/
structure ClinicalStackCase where
  /-- Short label for the empirical parameterisation. -/
  label : String
  /-- Epistemic status (`.conjecture` for empirical identifications). -/
  status : ClaimStatus
  /-- Within-cell variance of true physiological GFR (`truthMSEUncensored`). -/
  withinVar : ℝ
  /-- Between-cell variance (`truthBetweenVar`). -/
  betweenVar : ℝ
  /-- Out-of-cell overlap / cross-threshold fraction `q ∈ [0, 1]`. -/
  overlapQ : ℝ
  /-- Misclassification error rate of a coarse low-D verdict rule (`e`). -/
  lowDError : ℝ
  /-- Misclassification error rate of the high-D clinical applier (e.g., cystatin C + context). -/
  highDError : ℝ
  /-- Cost of a false-positive verdict (e.g., delayed referral / misstaged care `cFP`). -/
  costFP : ℝ
  /-- Cost of a false-negative verdict (`cFN`). -/
  costFN : ℝ

/-- **CONJECTURE:** Race-corrected eGFR parameterisation (Levey et al. 2009 vs
Inker et al. 2021 / Delgado et al. 2021–2022 NKF–ASN Task Force, now largely abandoned
in favor of race-free creatinine + cystatin C estimation). -/
def egfrConjecture : ClinicalStackCase where
  label := "Race-corrected eGFR vs cystatin-C high-D applier (CONJECTURE)"
  status := .conjecture
  withinVar := 180
  betweenVar := 20
  overlapQ := 1 / 5
  lowDError := 1 / 4
  highDError := 1 / 20
  costFP := 100
  costFN := 150

/-- Direct check that under the `egfrConjecture` parameterisation, the layered stack
strictly improves truth MSE over censoring (`180 < 200`) and strictly lowers
false-positive clinical verdict loss (`4 < 20`, saving `16` per encounter). -/
theorem egfr_conjecture_stack_strictly_better :
    egfrConjecture.status = .conjecture ∧
      egfrConjecture.withinVar < egfrConjecture.withinVar + egfrConjecture.betweenVar ∧
      (1 - egfrConjecture.overlapQ) * egfrConjecture.highDError * egfrConjecture.costFP <
        (1 - egfrConjecture.overlapQ) * egfrConjecture.lowDError * egfrConjecture.costFP := by
  refine ⟨rfl, ?_, ?_⟩
  · unfold egfrConjecture; norm_num
  · unfold egfrConjecture; norm_num

end MedicalParameterisation

end

end Unification.Anthro.PoliticalEconomy.LayeredStack
