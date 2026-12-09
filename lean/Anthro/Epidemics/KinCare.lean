/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Anthro.LifeHistory.Hamilton

/-!
# Caring for sick kin when care carries infection risk

Hamilton's rule is reused from `Anthro.LifeHistory.Hamilton` (the Price-equation, regression
form; Hamilton 1964 [verify]). The infection cost is new here and stylised.

## Model (DEFINITION)

A carer who looks after a sick relative pays a direct cost `C` (time, food) and is infected
with probability `q`, which costs `D` in fitness. The sick relative gains `B`. The carer's
expected total cost is `C + q D`.

In the regression form of `Anthro.LifeHistory.Hamilton`, the cost of a trait is `-β₁` (the
partial regression of fitness on own genetic value) and the benefit is `β₂` (on partner genetic
value). The model's reading of caring is that these regressions equal the expected costs and
benefits of the act: `-β₁ = C + q D` and `β₂ = B`. Those identifications are the hypotheses of
`caring_spreads_iff`, not conclusions.

## Main results

* `caring_spreads_iff` (CONDITIONAL on the identifications above and on Hamilton's
  assumptions): the caring trait's mean genetic value rises iff `r B > C + q D`.
* `threshold_relatedness` (ILLUSTRATION, a rearrangement): for `B > 0`, `r B > C + q D` iff
  `r > (C + q D)/B`.
* `threshold_rises_with_risk` (PROVED): for `B, D > 0`, the threshold relatedness rises strictly
  with infection risk `q`.
* `care_stops_iff` (ILLUSTRATION, a rearrangement): for `B, D > 0` the threshold relatedness is
  below `1` iff `q < (B - C)/D`; at higher risk no relative (`r ≤ 1`) qualifies.
-/

namespace Anthro.Epidemics.KinCare

open Finset Unification.Anthro.Price Anthro.LifeHistory.Hamilton

variable {ι : Type*}

/-- CONDITIONAL. Hamilton's rule for caring: under Hamilton's assumptions (as in
`hamilton_genotypic`) and the identifications `-β₁ = C + q D`, `β₂ = B`, the mean genetic value
of caring rises iff `r B > C + q D`. -/
theorem caring_spreads_iff {s : Finset ι} {w₀ : ι → ℝ}
    (hq : ∑ i ∈ s, w₀ i = 1) (hq0 : ∀ i ∈ s, 0 ≤ w₀ i)
    {w g y g' : ι → ℝ} {a β₁ β₂ : ℝ} (hLS : IsLeastSquares s w₀ w g y a β₁ β₂)
    (hw : 0 < wMean s w₀ w) (hvar : 0 < wVar s w₀ g)
    (htrans : transmissionTerm s w₀ w g g' = 0) {B C D qi : ℝ}
    (hcost : -β₁ = C + qi * D) (hben : β₂ = B) :
    0 < traitChange s w₀ w g g' ↔ C + qi * D < relatedness s w₀ g y * B := by
  rw [hamilton_genotypic hq hq0 hLS hw hvar htrans, hcost, hben]

/-- ILLUSTRATION (rearrangement). For `B > 0`, caring pays iff relatedness exceeds
`(C + q D)/B`. -/
theorem threshold_relatedness {r B C D qi : ℝ} (hB : 0 < B) :
    C + qi * D < r * B ↔ (C + qi * D) / B < r := by
  rw [div_lt_iff₀ hB]

/-- PROVED. The threshold relatedness rises strictly with infection risk (`B, D > 0`). -/
theorem threshold_rises_with_risk {B C D q₁ q₂ : ℝ} (hB : 0 < B) (hD : 0 < D) (h : q₁ < q₂) :
    (C + q₁ * D) / B < (C + q₂ * D) / B :=
  div_lt_div_of_pos_right (by nlinarith) hB

/-- ILLUSTRATION (rearrangement). The threshold is below `1` (some relative can qualify) iff
`q < (B - C)/D` (`B, D > 0`). -/
theorem care_stops_iff {B C D qi : ℝ} (hB : 0 < B) (hD : 0 < D) :
    (C + qi * D) / B < 1 ↔ qi < (B - C) / D := by
  rw [div_lt_one hB, lt_div_iff₀ hD]
  constructor <;> intro h <;> linarith

end Anthro.Epidemics.KinCare
