/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Anthro.LifeHistory.Hamilton
import Anthro.Demography.TimeBudget

/-!
# Cooperative breeding and alloparenting

Hrdy (2009, *Mothers and Others: The Evolutionary Origins of Mutual Understanding*, Harvard
University Press [verify]); Hamilton (1964, *The genetical evolution of social behaviour.
I*, Journal of Theoretical Biology 7, 1–16 [verify]); Hawkes, O'Connell, Blurton Jones, Alvarez
& Charnov (1998, *Grandmothering, menopause, and the evolution of human life histories*, PNAS
95, 1336–1339 [verify]). Hamilton's rule is reused from `Anthro.LifeHistory.Hamilton`, and the
care-time budget from `Anthro.Demography.TimeBudget`.

## Model (DEFINITION)

**Helping.** A helper forgoes own reproduction `C` to raise a breeder's output by `B`; the
helper's relatedness to the breeder's offspring is `r`. In the regression form of Hamilton's
rule the cost of a trait is `-β₁` and its benefit `β₂`; the model's reading of helping is
`-β₁ = C` and `β₂ = B`. Those identifications are hypotheses of `helping_spreads_iff`.

**Pooled care.** A dependent child needs care time `τ > 0` per period for `D > 0` periods. The
mother has care time `Tm > 0` per period and each of `k` helpers gives `Th ≥ 0`. Care time is
interchangeable among carers and costs the same per child, as in the time-budget model. In a
steady state the number of dependents is the birth rate times `D` (each child is dependent for
`D` periods); this steady-state relation is assumed, not derived. So a birth rate `b` is
feasible iff `b · D · τ ≤ Tm + k·Th`.

The time-budget model's scope applies here: one uniform cost per unit of care, no economies of
scale and no coordination cost, and every carer's time counted in full. Pooled care in a real
household is organised by codes (who cares for whom, and when) that the model omits.

## Main results

* `helping_spreads_iff` (CONDITIONAL): under Hamilton's assumptions, helping spreads iff
  `r B > C`.
* `threshold_relatedness` (ILLUSTRATION): for `B > 0`, `r B > C` iff `r > C/B`.
* `pooled_capacity` (ILLUSTRATION): the care capacity of the mother and `k` helpers is the mother's
  plus `k` times one helper's (reusing `capacity_linear`).
* `rate_feasible_iff`, `bmax_isGreatest` (PROVED): `b` is feasible iff
  `b ≤ bmax k = (Tm + k·Th)/(τ D)`, so `bmax k` is the highest feasible birth rate.
* `bmax_eq` (PROVED, from `pooled_capacity`): `bmax k = bmax 0 + k · (Th/τ)/D`, an exact
  rise of one helper's care capacity over the length of dependence per helper.
* `interval_eq`, `interval_shortening` (ILLUSTRATION): the shortest interbirth interval
  `1/bmax k` is `τ D / (Tm + k·Th)`, shorter than the mother's alone by
  `τ D k Th / (Tm (Tm + k Th))`.
* `dependents_feasible_iff` (ILLUSTRATION): the whole-number form, `N` dependents can be cared
  for at once iff `N ≤ ⌊(Tm + k·Th)/τ⌋` (an instance of `groom_feasible_iff`).
-/

namespace Anthro.Rearing.Alloparenting

open Finset Unification.Anthro.Price Anthro.LifeHistory.Hamilton Anthro.Demography.TimeBudget

variable {ι : Type*}

/-- CONDITIONAL. Hamilton's rule for helping: under Hamilton's assumptions (as in
`hamilton_genotypic`) and the identifications `-β₁ = C`, `β₂ = B`, the mean genetic value of
helping rises iff `r B > C`. -/
theorem helping_spreads_iff {s : Finset ι} {w₀ : ι → ℝ}
    (hq : ∑ i ∈ s, w₀ i = 1) (hq0 : ∀ i ∈ s, 0 ≤ w₀ i)
    {w g y g' : ι → ℝ} {a β₁ β₂ : ℝ} (hLS : IsLeastSquares s w₀ w g y a β₁ β₂)
    (hw : 0 < wMean s w₀ w) (hvar : 0 < wVar s w₀ g)
    (htrans : transmissionTerm s w₀ w g g' = 0) {B C : ℝ}
    (hcost : -β₁ = C) (hben : β₂ = B) :
    0 < traitChange s w₀ w g g' ↔ C < relatedness s w₀ g y * B := by
  rw [hamilton_genotypic hq hq0 hLS hw hvar htrans, hcost, hben]

/-- ILLUSTRATION (rearrangement). For `B > 0`, helping pays iff `r > C/B`. -/
theorem threshold_relatedness {r B C : ℝ} (hB : 0 < B) : C < r * B ↔ C / B < r := by
  rw [div_lt_iff₀ hB]

/-- DEFINITION. Pooled care time per period of the mother and `k` helpers. -/
def pooled (Tm Th : ℝ) (k : ℕ) : ℝ := Tm + k * Th

/-- DEFINITION. Highest feasible birth rate with `k` helpers: the pooled care capacity
(children who can be cared for at once) divided by the length of dependence. -/
noncomputable def bmax (Tm Th τ D : ℝ) (k : ℕ) : ℝ := capacity (pooled Tm Th k) τ / D

/-- DEFINITION. Shortest feasible interbirth interval with `k` helpers. -/
noncomputable def interval (Tm Th τ D : ℝ) (k : ℕ) : ℝ := τ * D / pooled Tm Th k

/-- ILLUSTRATION (an instance of `capacity_linear`). The pooled care capacity is the
mother's plus `k` times one helper's. -/
theorem pooled_capacity (Tm Th τ : ℝ) (k : ℕ) :
    capacity (pooled Tm Th k) τ = capacity Tm τ + k * capacity Th τ := by
  have := capacity_linear 1 (k : ℝ) Tm Th τ
  rw [one_mul, one_mul] at this
  exact this

/-- PROVED. A birth rate `b` is feasible (`b · D · τ ≤ Tm + k·Th`) iff `b ≤ bmax k`. -/
theorem rate_feasible_iff {Tm Th τ D b : ℝ} (hτ : 0 < τ) (hD : 0 < D) (k : ℕ) :
    b * D * τ ≤ pooled Tm Th k ↔ b ≤ bmax Tm Th τ D k := by
  unfold bmax capacity
  rw [le_div_iff₀ hD, le_div_iff₀ hτ]

/-- PROVED. `bmax k` is the highest feasible birth rate with `k` helpers. -/
theorem bmax_isGreatest {Tm Th τ D : ℝ} (hτ : 0 < τ) (hD : 0 < D) (k : ℕ) :
    IsGreatest {b : ℝ | b * D * τ ≤ pooled Tm Th k} (bmax Tm Th τ D k) :=
  ⟨(rate_feasible_iff hτ hD k).mpr le_rfl, fun _ hb => (rate_feasible_iff hτ hD k).mp hb⟩

/-- PROVED (from `pooled_capacity`). Each helper raises the highest feasible birth rate by
exactly one helper's care capacity divided by the length of dependence, `(Th/τ)/D`. -/
theorem bmax_eq (Tm Th τ D : ℝ) (k : ℕ) :
    bmax Tm Th τ D k = bmax Tm Th τ D 0 + k * (capacity Th τ / D) := by
  unfold bmax
  rw [pooled_capacity, pooled_capacity]
  push_cast; ring

/-- ILLUSTRATION (rearrangement). The shortest interbirth interval with `k` helpers,
`τ D / (Tm + k·Th)`, is the reciprocal of the highest birth rate. -/
theorem interval_eq (Tm Th τ D : ℝ) (k : ℕ) :
    interval Tm Th τ D k = 1 / bmax Tm Th τ D k := by
  unfold interval bmax capacity; rw [one_div_div, div_div_eq_mul_div]; ring

/-- ILLUSTRATION (rearrangement). Pooled care by `k` helpers shortens the interbirth interval
by exactly `τ D k Th / (Tm (Tm + k Th))`. -/
theorem interval_shortening {Tm Th τ D : ℝ} (hTm : 0 < Tm) (hTh : 0 ≤ Th) (k : ℕ) :
    interval Tm Th τ D 0 - interval Tm Th τ D k = τ * D * (k * Th) / (Tm * (Tm + k * Th)) := by
  have : 0 < Tm + k * Th := by positivity
  unfold interval pooled
  push_cast
  field_simp
  ring

/-- ILLUSTRATION (an instance of `groom_feasible_iff`). `N` dependents can be cared for at once
iff `N ≤ ⌊(Tm + k·Th)/τ⌋`. -/
theorem dependents_feasible_iff {Tm Th τ : ℝ} (hTm : 0 ≤ Tm) (hTh : 0 ≤ Th) (hτ : 0 < τ)
    (k : ℕ) (N : ℕ) :
    GroomFeasible (pooled Tm Th k) τ N ↔ N ≤ ⌊pooled Tm Th k / τ⌋₊ :=
  groom_feasible_iff (by unfold pooled; positivity) hτ N

end Anthro.Rearing.Alloparenting
