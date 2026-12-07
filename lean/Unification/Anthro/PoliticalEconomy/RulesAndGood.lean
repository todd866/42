/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Unification.Anthro.PoliticalEconomy.Tiers
import Unification.Alignment.Readout

/-!
# Module 6: Rules and the Good

Formalizes the geometry of low-dimensional rules versus high-dimensional maintained
complexity on a multilevel polity:

## Main results

1. **(a) Cuts versus whole (`low_dim_rule_cannot_determine_good`,
   `coordinate_cut_blind_to_dropped_axis`):**
   No finite low-dimensional rule set `R : Ω → Fin k` with `k < Fintype.card Ω` can
   determine a goodness function `g : Ω → β` that distinguishes states merged by `R`.
   On a multi-axis space, any coordinate projection is blind to arbitrary variation
   along dropped coordinates.
2. **(b) Strict rule without override collapses internal complexity
   (`strict_rule_without_override_collapses_complexity`,
   `uniform_rule_destroys_variation`, `total_rule_collapses_welfare`):**
   When an individual's admissible actions are forced to factor through a finite
   rule `R : FaithfulReadout X k` with override removed, distinguishable one-step
   behaviours and horizon-`n` futures collapse to at most `k < Nat.card X`
   (reusing `Unification.Alignment.Readout.FaithfulReadout`). On a coupled multilevel
   budget `a ∈ [0, B]`, driving individual agency to `a = 0` (total rule without
   override) collapses multilevel welfare below zero.
3. **(c) Mirror collapse under single-axis agency maximization
   (`unconstrained_agency_collapses_welfare`, `mirror_collapse_symmetry`):**
   Driving single-tier agency to the opposite boundary `a = B` (treating every
   cross-tier constraint as evil) collapses multilevel welfare symmetrically below zero.
4. **(d) The good region is strictly interior and moves with conditions
   (`multilevelWelfare_diff_from_optimum`, `goodOptimum_interior`,
   `goodOptimum_positive_welfare`, `good_region_strictly_interior`,
   `goodOptimum_strictMono_conditions`, `fixed_rule_exits_good_region`):**
   The unique welfare maximizer `goodOptimum B k θ = B * (1 + 2 * k * θ) / (2 * (1 + k))`
   lies strictly in `(0, B)`, achieves strictly positive welfare
   `B^2 * (1 + 4 * k * θ * (1 - θ)) / (4 * (1 + k))`, moves strictly monotonically with
   environmental condition `θ ∈ (0, 1)`, and every point of the positive-welfare good
   region lies strictly inside `(0, B)`.

## Empirical / philosophical parameterisation status

**CONJECTURE (`thiel2025Conjecture`):** Identifying the single-axis agency boundary
`a = B` ("anything that infringes my agency is evil") with Peter Thiel's late-2025
San Francisco four-part Antichrist lecture series is an explicit conjecture, not a
theorem of this module.
-/

namespace Unification.Anthro.PoliticalEconomy.RulesAndGood

noncomputable section

open Unification.Alignment.Readout

/-- Epistemic status tag for empirical identification of the single-axis agency extreme
with Peter Thiel's late-2025 Antichrist lectures. -/
def thiel2025Conjecture : ClaimStatus := .conjecture

section CutsVsWhole

/-- **(a) Pigeonhole collision for low-dimensional rule sets:**
Any finite rule map `R : Ω → Fin k` on a finite state space with `k < Fintype.card Ω`
merges at least two distinct states `x ≠ y`. -/
theorem low_dim_rule_merges_states {Ω : Type*} [Fintype Ω] {k : ℕ}
    (R : Ω → Fin k) (hdim : k < Fintype.card Ω) :
    ∃ x y : Ω, x ≠ y ∧ R x = R y := by
  have hlt : Fintype.card (Fin k) < Fintype.card Ω := by
    simpa [Fintype.card_fin] using hdim
  exact Fintype.exists_ne_map_eq_of_card_lt R hlt

/-- **(a) No finite low-dimensional rule set determines the good on a higher-dimensional space:**
If `g : Ω → β` is injective (or distinguishes every pair of distinct states) and
`k < Fintype.card Ω`, then no readout `f : Fin k → β` through `R : Ω → Fin k` can
equal `g`. -/
theorem low_dim_rule_cannot_determine_good {Ω β : Type*} [Fintype Ω] {k : ℕ}
    (R : Ω → Fin k) (g : Ω → β) (hg : Function.Injective g)
    (hdim : k < Fintype.card Ω) :
    ¬ ∃ f : Fin k → β, ∀ ω : Ω, f (R ω) = g ω := by
  rintro ⟨f, hf⟩
  obtain ⟨x, y, hxy, hR⟩ := low_dim_rule_merges_states R hdim
  have hgx : g x = g y := by
    rw [← hf x, ← hf y, hR]
  exact hxy (hg hgx)

/-- **(a) Continuous cuts versus whole:**
For a two-axis state `(x, y)` where the rule reads only `x` while the whole good is
`w₁ * x + w₂ * y` with `w₂ ≠ 0`, any target value `v` of the good can be realized
without changing the rule readout. -/
theorem coordinate_cut_blind_to_dropped_axis {w₁ w₂ x₀ v : ℝ} (hw₂ : w₂ ≠ 0) :
    ∃ y : ℝ, (Prod.fst (x₀, y) = x₀) ∧ w₁ * x₀ + w₂ * y = v := by
  refine ⟨(v - w₁ * x₀) / w₂, rfl, ?_⟩
  rw [mul_div_cancel₀ _ hw₂]
  ring

end CutsVsWhole

section ComplexityCollapse

/-- **(b) Strict enforcement of a finite rule with override removed collapses complexity:**
When an individual's admissible behaviour is forced to factor through a `k`-state
`FaithfulReadout X k` (no override permitted), distinguishable one-step behaviours and
horizon-`n` futures are bounded by `k`, strictly below the individual's internal state
cardinality `Nat.card X` whenever `k < Nat.card X`. -/
theorem strict_rule_without_override_collapses_complexity {X : Type*} {k : ℕ}
    (R : FaithfulReadout X k) (hdim : k < Nat.card X) (n : ℕ) :
    Nat.card (Set.range R.behaviour) ≤ k ∧
      Nat.card (Set.range R.behaviour) < Nat.card X ∧
      Nat.card (Set.range fun x => R.future x n) ≤ k ∧
      Nat.card (Set.range fun x => R.future x n) < Nat.card X := by
  have hb := R.behaviours_card_le
  have hf := R.futures_card_le n
  exact ⟨hb, lt_of_le_of_lt hb hdim, hf, lt_of_le_of_lt hf hdim⟩

/-- Under a single rigid rule (`k = 1`, no override), distinguishable one-step behaviours
collapse to at most one. -/
theorem uniform_rule_destroys_variation {X : Type*} (R : FaithfulReadout X 1) :
    Nat.card (Set.range R.behaviour) ≤ 1 :=
  R.behaviours_card_le

end ComplexityCollapse

section InteriorGoodRegion

/-- Multilevel welfare on a coupled agency-versus-constraint budget `a ∈ [0, B]`, where
`a` is individual/lower-tier agency, `B - a` is higher-tier rule coordination, `θ ∈ (0, 1)`
is the environmental condition parameter, and `k ≥ 0` is condition-alignment sensitivity:
`a * (B - a) - k * (a - θ * B)^2`. -/
def multilevelWelfare (B k θ a : ℝ) : ℝ :=
  a * (B - a) - k * (a - θ * B) ^ 2

/-- Unique interior welfare maximizer as a function of budget `B`, sensitivity `k`, and
conditions `θ`: `B * (1 + 2 * k * θ) / (2 * (1 + k))`. -/
def goodOptimum (B k θ : ℝ) : ℝ :=
  B * (1 + 2 * k * θ) / (2 * (1 + k))

/-- Exact value of multilevel welfare at `goodOptimum B k θ`:
`B^2 * (1 + 4 * k * θ * (1 - θ)) / (4 * (1 + k))`. -/
theorem multilevelWelfare_at_optimum {B k θ : ℝ} (hk : -1 < k) :
    multilevelWelfare B k θ (goodOptimum B k θ) =
      B ^ 2 * (1 + 4 * k * θ * (1 - θ)) / (4 * (1 + k)) := by
  have h1k : (1 + k) ≠ 0 := by linarith
  unfold multilevelWelfare goodOptimum
  field_simp [h1k]
  ring

/-- **Exact quadratic shortfall from the interior optimum:**
For any `k > -1` and any `a`,
`W(a*) - W(a) = (1 + k) * (a - a*)^2`. -/
theorem multilevelWelfare_diff_from_optimum {B k θ a : ℝ} (hk : -1 < k) :
    multilevelWelfare B k θ (goodOptimum B k θ) - multilevelWelfare B k θ a =
      (1 + k) * (a - goodOptimum B k θ) ^ 2 := by
  have h1k : (1 + k) ≠ 0 := by linarith
  rw [multilevelWelfare_at_optimum hk]
  unfold multilevelWelfare goodOptimum
  field_simp [h1k]
  ring

/-- **(b) Total rule without override (`a = 0`) collapses multilevel welfare:**
At `a = 0`, welfare equals `-k * (θ * B)^2 ≤ 0`, strictly negative whenever
`k > 0`, `θ > 0`, and `B > 0`. -/
theorem total_rule_collapses_welfare (B k θ : ℝ) :
    multilevelWelfare B k θ 0 = -(k * (θ * B) ^ 2) := by
  unfold multilevelWelfare
  ring

/-- **(c) Mirror case — unconstrained single-tier agency (`a = B`) also collapses
multilevel welfare:**
At `a = B`, welfare equals `-k * ((1 - θ) * B)^2 ≤ 0`, strictly negative whenever
`k > 0`, `θ < 1`, and `B > 0`. -/
theorem unconstrained_agency_collapses_welfare (B k θ : ℝ) :
    multilevelWelfare B k θ B = -(k * ((1 - θ) * B) ^ 2) := by
  unfold multilevelWelfare
  ring

/-- **(c) Exact mirror symmetry of both single-axis extremes:**
At balanced conditions `θ = 1 / 2`, total rule (`a = 0`) and unconstrained single-tier
agency (`a = B`) produce the exact same collapsed nonpositive welfare, strictly below the
positive interior balance `a = B / 2`. -/
theorem mirror_collapse_symmetry {B k : ℝ} (hB : 0 < B) (hk : 0 ≤ k) :
    multilevelWelfare B k (1 / 2) 0 = multilevelWelfare B k (1 / 2) B ∧
      multilevelWelfare B k (1 / 2) 0 ≤ 0 ∧
      0 < multilevelWelfare B k (1 / 2) (B / 2) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold multilevelWelfare; ring
  · rw [total_rule_collapses_welfare]
    have : 0 ≤ k * ((1 / 2 : ℝ) * B) ^ 2 := mul_nonneg hk (sq_nonneg _)
    linarith
  · unfold multilevelWelfare
    have hsq : 0 < B * B := mul_pos hB hB
    have heq : B / 2 * (B - B / 2) - k * (B / 2 - 1 / 2 * B) ^ 2 = B * B / 4 := by ring
    rw [heq]
    linarith

/-- **(d) The optimum is strictly interior (`0 < a* < B`):**
For any `B > 0`, `k ≥ 0`, and `θ ∈ (0, 1)`, `goodOptimum B k θ` lies strictly inside
the open interval `(0, B)`. -/
theorem goodOptimum_interior {B k θ : ℝ} (hB : 0 < B) (hk : 0 ≤ k)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    0 < goodOptimum B k θ ∧ goodOptimum B k θ < B := by
  have hden : 0 < 2 * (1 + k) := by linarith
  unfold goodOptimum
  constructor
  · exact div_pos (mul_pos hB (by nlinarith)) hden
  · rw [div_lt_iff₀ hden]
    have hlt : 1 + 2 * k * θ < 2 * (1 + k) := by nlinarith
    exact mul_lt_mul_of_pos_left hlt hB

/-- **(d) The interior optimum yields strictly positive welfare:**
For `B > 0`, `k ≥ 0`, and `θ ∈ (0, 1)`, `0 < multilevelWelfare B k θ (goodOptimum B k θ)`. -/
theorem goodOptimum_positive_welfare {B k θ : ℝ} (hB : 0 < B) (hk : 0 ≤ k)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    0 < multilevelWelfare B k θ (goodOptimum B k θ) := by
  rw [multilevelWelfare_at_optimum (by linarith : -1 < k)]
  have hB2 : 0 < B ^ 2 := sq_pos_of_pos hB
  have hnum : 0 < 1 + 4 * k * θ * (1 - θ) := by
    have hnonneg : 0 ≤ 4 * k * θ * (1 - θ) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hk) hθ0.le) (sub_nonneg.mpr hθ1.le)
    linarith
  exact div_pos (mul_pos hB2 hnum) (by linarith)

/-- **(d) Every point in the good region `{a | 0 < W(B, k, θ, a)}` is strictly interior:**
Neither extreme (`a ≤ 0` nor `B ≤ a`) can lie in the positive-welfare good region. -/
theorem good_region_strictly_interior {B k θ a : ℝ} (hB : 0 < B) (hk : 0 ≤ k)
    (hgood : 0 < multilevelWelfare B k θ a) :
    0 < a ∧ a < B := by
  have hprod : 0 < a * (B - a) := by
    unfold multilevelWelfare at hgood
    have hsq : 0 ≤ k * (a - θ * B) ^ 2 := mul_nonneg hk (sq_nonneg _)
    linarith
  constructor
  · by_contra hle
    push Not at hle
    have hBa : 0 < B - a := by linarith
    have : a * (B - a) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle hBa.le
    linarith
  · by_contra hge
    push Not at hge
    have ha : 0 < a := by linarith
    have : a * (B - a) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha.le (by linarith)
    linarith

/-- **(d) The good region moves strictly with environmental conditions `θ`:**
When `B > 0` and `k > 0`, raising `θ₁ < θ₂` strictly shifts the unique interior optimum
`goodOptimum B k θ₁ < goodOptimum B k θ₂`. -/
theorem goodOptimum_strictMono_conditions {B k θ₁ θ₂ : ℝ} (hB : 0 < B) (hk : 0 < k)
    (hθ : θ₁ < θ₂) :
    goodOptimum B k θ₁ < goodOptimum B k θ₂ := by
  have hden : 0 < 2 * (1 + k) := by linarith
  unfold goodOptimum
  rw [div_lt_div_iff_of_pos_right hden]
  have : 0 < 2 * B * k * (θ₂ - θ₁) := mul_pos (mul_pos (by linarith) hk) (sub_pos.mpr hθ)
  linarith

/-- A fixed rule pinned at `a₀` leaves the positive-welfare good region once condition
mismatch `(a₀ - θ * B)^2` exceeds `a₀ * (B - a₀) / k`. -/
theorem fixed_rule_exits_good_region {B k θ a₀ : ℝ} (hk : 0 < k)
    (hmismatch : a₀ * (B - a₀) < k * (a₀ - θ * B) ^ 2) :
    multilevelWelfare B k θ a₀ < 0 := by
  have _ := hk
  unfold multilevelWelfare
  linarith

end InteriorGoodRegion

end

end Unification.Anthro.PoliticalEconomy.RulesAndGood
