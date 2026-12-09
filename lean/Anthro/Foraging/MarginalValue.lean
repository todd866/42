/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Topology.Order.Compact

/-!
# The marginal value theorem

Charnov (1976, *Optimal foraging, the marginal value theorem*, Theoretical Population Biology
9, 129–136 [verify]). Applied to human foragers moving between resource patches.

## Model (DEFINITION)

A forager travels for time `τ > 0` between patches and stays `T ≥ 0` in each, gaining
`g T`. The long-run rate is `ρ_τ(T) = g T / (T + τ)`.

## Main results

* `mvt_first_order` (BRIDGE): at an interior optimal stay `T* > 0` where `g` is
  differentiable, the marginal gain equals the long-run rate: `g'(T*) = g T* / (T* + τ)`.
* `mvt_sufficient` (BRIDGE): if `g` is concave on `[0, ∞)` and the condition holds at `T*`,
  then `T*` is optimal over all `T ≥ 0`.
* `mvt_exists` (PROVED): if `g` is continuous on `[0, ∞)`, bounded above, and positive
  somewhere, an optimal stay exists. It is interior if `g 0 ≤ 0`.
* `mvt_exists_marginal` (BRIDGE): under those hypotheses plus differentiability on
  `(0, ∞)` and `g 0 ≤ 0`, some interior optimal stay satisfies the marginal value condition.
* `mvt_travel_monotone` (PROVED): if `τ₁ < τ₂` and `T₁`, `T₂` are optimal stays with
  `g T₁, g T₂ > 0`, then `T₁ ≤ T₂`. No concavity is needed. `mvt_travel_strict`: if moreover
  `T₁ > 0` is interior with `g` differentiable there, then `T₁ < T₂`. Longer
  travel means longer stays.
-/

namespace Anthro.Foraging.MarginalValue

open Set Filter Topology

noncomputable section

/-- DEFINITION. Long-run rate with travel time `τ` and residence time `T`. -/
def rate (g : ℝ → ℝ) (τ T : ℝ) : ℝ := g T / (T + τ)

/-- DEFINITION. `T*` is an optimal stay: `T* ≥ 0` and it maximises the rate over `T ≥ 0`. -/
def IsOptimalStay (g : ℝ → ℝ) (τ T₀ : ℝ) : Prop :=
  0 ≤ T₀ ∧ ∀ T, 0 ≤ T → rate g τ T ≤ rate g τ T₀

/-- BRIDGE (Charnov 1976). At an interior optimal stay, marginal gain equals the long-run
rate. -/
theorem mvt_first_order {g : ℝ → ℝ} {τ T₀ g' : ℝ} (hτ : 0 < τ)
    (hopt : IsOptimalStay g τ T₀) (hT : 0 < T₀) (hg : HasDerivAt g g' T₀) :
    g' = g T₀ / (T₀ + τ) := by
  have hpos : T₀ + τ ≠ 0 := by linarith
  have hd : HasDerivAt (rate g τ) ((g' * (T₀ + τ) - g T₀ * 1) / (T₀ + τ) ^ 2) T₀ :=
    hg.div ((hasDerivAt_id' T₀).add_const τ) hpos
  have hmax : IsLocalMax (rate g τ) T₀ :=
    Filter.eventually_of_mem (Ioi_mem_nhds hT) fun T hT' => hopt.2 T (le_of_lt hT')
  have h0 := hmax.hasDerivAt_eq_zero hd
  rw [div_eq_zero_iff] at h0
  rcases h0 with h0 | h0
  · rw [eq_div_iff hpos]; linarith
  · exact absurd h0 (pow_ne_zero 2 hpos)

/-- BRIDGE (Charnov 1976). Sufficiency under concavity. -/
theorem mvt_sufficient {g : ℝ → ℝ} {τ T₀ g' : ℝ} (hτ : 0 < τ) (hT : 0 ≤ T₀)
    (hconc : ConcaveOn ℝ (Ici 0) g) (hg : HasDerivAt g g' T₀)
    (hmv : g' = g T₀ / (T₀ + τ)) : IsOptimalStay g τ T₀ := by
  refine ⟨hT, fun T hT' => ?_⟩
  have htan : g T ≤ g T₀ + g' * (T - T₀) := by
    rcases lt_trichotomy T T₀ with hlt | heq | hgt
    · have := hconc.le_slope_of_hasDerivAt (mem_Ici.mpr hT') (mem_Ici.mpr hT) hlt hg
      rw [slope_def_field, le_div_iff₀ (by linarith)] at this
      linarith
    · rw [heq]; linarith
    · have := hconc.slope_le_of_hasDerivAt (mem_Ici.mpr hT) (mem_Ici.mpr hT') hgt hg
      rw [slope_def_field, div_le_iff₀ (by linarith)] at this
      linarith
  have h1 : 0 < T + τ := by linarith
  have h2 : 0 < T₀ + τ := by linarith
  have hg0 : g T₀ = g' * (T₀ + τ) := by rw [hmv]; field_simp
  unfold rate
  rw [← hmv, div_le_iff₀ h1]
  nlinarith

/-- PROVED. Existence of an optimal stay: `g` continuous on `[0, ∞)`, bounded above by `G`,
and positive at some `T₁ ≥ 0`. -/
theorem mvt_exists {g : ℝ → ℝ} {τ G : ℝ} (hτ : 0 < τ) (hcont : ContinuousOn g (Ici 0))
    (hbdd : ∀ T, 0 ≤ T → g T ≤ G) {T₁ : ℝ} (hT₁ : 0 ≤ T₁) (hpos : 0 < g T₁) :
    ∃ T₀, IsOptimalStay g τ T₀ := by
  set c := rate g τ T₁ with hc
  have hcpos : 0 < c := div_pos hpos (by linarith)
  have hG : 0 < G := lt_of_lt_of_le hpos (hbdd T₁ hT₁)
  set M := max T₁ (G / c) with hM
  have hcontR : ContinuousOn (rate g τ) (Icc 0 M) := by
    apply ContinuousOn.div (hcont.mono Icc_subset_Ici_self)
      ((continuous_id.add continuous_const).continuousOn)
    intro x hx h0; have := hx.1; simp only [Pi.add_apply, id] at h0; linarith
  obtain ⟨T₀, hT₀, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (le_trans hT₁ (le_max_left _ _))) hcontR
  refine ⟨T₀, hT₀.1, fun T hT => ?_⟩
  have hc_le : c ≤ rate g τ T₀ := hmax ⟨hT₁, le_max_left _ _⟩
  by_cases hTM : T ≤ M
  · exact hmax ⟨hT, hTM⟩
  · push Not at hTM
    have hGc : G / c < T := lt_of_le_of_lt (le_max_right _ _) hTM
    have hden : 0 < T + τ := by linarith
    have : rate g τ T < c := by
      unfold rate
      rw [div_lt_iff₀ hden]
      have h1 : G < c * T := by rwa [div_lt_iff₀ hcpos, mul_comm] at hGc
      nlinarith [hbdd T hT]
    linarith

/-- PROVED. If `g 0 ≤ 0`, every optimal stay of a forager that can do better than zero is
interior. -/
theorem optimalStay_pos {g : ℝ → ℝ} {τ T₀ T₁ : ℝ} (hτ : 0 < τ) (hopt : IsOptimalStay g τ T₀)
    (hg0 : g 0 ≤ 0) (hT₁ : 0 ≤ T₁) (hpos : 0 < g T₁) : 0 < T₀ := by
  rcases hopt.1.lt_or_eq with h | h
  · exact h
  · exfalso
    have := hopt.2 T₁ hT₁
    rw [← h] at this
    unfold rate at this
    have h1 : 0 < g T₁ / (T₁ + τ) := div_pos hpos (by linarith)
    have h2 : g 0 / (0 + τ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hg0 (by linarith)
    linarith

/-- BRIDGE (Charnov 1976). Existence of a stay equalising marginal gain and long-run rate:
`g` continuous on `[0, ∞)`, bounded above, differentiable on `(0, ∞)` with derivative `g'`,
`g 0 ≤ 0`, and `g T₁ > 0` for some `T₁ ≥ 0`. Then some `T* > 0` is an optimal stay and
`g'(T*) = g T* / (T* + τ)`. -/
theorem mvt_exists_marginal {g g' : ℝ → ℝ} {τ G T₁ : ℝ} (hτ : 0 < τ)
    (hcont : ContinuousOn g (Ici 0)) (hbdd : ∀ T, 0 ≤ T → g T ≤ G)
    (hdiff : ∀ T, 0 < T → HasDerivAt g (g' T) T) (hg0 : g 0 ≤ 0) (hT₁ : 0 ≤ T₁)
    (hpos : 0 < g T₁) :
    ∃ T₀, 0 < T₀ ∧ IsOptimalStay g τ T₀ ∧ g' T₀ = g T₀ / (T₀ + τ) := by
  obtain ⟨T₀, hopt⟩ := mvt_exists hτ hcont hbdd hT₁ hpos
  have h0 := optimalStay_pos hτ hopt hg0 hT₁ hpos
  exact ⟨T₀, h0, hopt, mvt_first_order hτ hopt h0 (hdiff T₀ h0)⟩

/-- PROVED. Longer travel never shortens the optimal stay: `τ₁ < τ₂`, optimal stays
`T₁, T₂` with positive gains, imply `T₁ ≤ T₂`. -/
theorem mvt_travel_monotone {g : ℝ → ℝ} {τ₁ τ₂ T₁ T₂ : ℝ} (hτ₁ : 0 < τ₁) (hτ : τ₁ < τ₂)
    (h₁ : IsOptimalStay g τ₁ T₁) (h₂ : IsOptimalStay g τ₂ T₂)
    (hg₁ : 0 < g T₁) (hg₂ : 0 < g T₂) : T₁ ≤ T₂ := by
  have a := h₁.2 T₂ h₂.1
  have b := h₂.2 T₁ h₁.1
  unfold rate at a b
  have d1 : 0 < T₂ + τ₁ := by linarith [h₂.1]
  have d2 : 0 < T₁ + τ₁ := by linarith [h₁.1]
  have d3 : 0 < T₁ + τ₂ := by linarith [h₁.1]
  have d4 : 0 < T₂ + τ₂ := by linarith [h₂.1]
  rw [div_le_div_iff₀ d1 d2] at a
  rw [div_le_div_iff₀ d3 d4] at b
  -- a : g T₂ (T₁ + τ₁) ≤ g T₁ (T₂ + τ₁);  b : g T₁ (T₂ + τ₂) ≤ g T₂ (T₁ + τ₂)
  have hprod := mul_le_mul a b (by positivity) (by positivity)
  have key : g T₁ * g T₂ * ((T₂ - T₁) * (τ₂ - τ₁)) ≥ 0 := by nlinarith
  have hgg : 0 < g T₁ * g T₂ := mul_pos hg₁ hg₂
  by_contra hc
  push Not at hc
  have : (T₂ - T₁) * (τ₂ - τ₁) < 0 := mul_neg_of_neg_of_pos (by linarith) (by linarith)
  nlinarith

/-- PROVED. Strict version: if in addition `T₁ > 0` is interior and `g` is differentiable
at `T₁`, then `T₁ < T₂`. -/
theorem mvt_travel_strict {g : ℝ → ℝ} {τ₁ τ₂ T₁ T₂ g' : ℝ} (hτ₁ : 0 < τ₁) (hτ : τ₁ < τ₂)
    (h₁ : IsOptimalStay g τ₁ T₁) (h₂ : IsOptimalStay g τ₂ T₂)
    (hg₁ : 0 < g T₁) (hg₂ : 0 < g T₂) (hT₁ : 0 < T₁)
    (hd : HasDerivAt g g' T₁) : T₁ < T₂ := by
  rcases (mvt_travel_monotone hτ₁ hτ h₁ h₂ hg₁ hg₂).lt_or_eq with h | h
  · exact h
  · exfalso
    have f1 := mvt_first_order hτ₁ h₁ hT₁ hd
    have f2 := mvt_first_order (hτ₁.trans hτ) (h ▸ h₂) hT₁ hd
    rw [f1] at f2
    have d1 : 0 < T₁ + τ₁ := by linarith
    have d2 : 0 < T₁ + τ₂ := by linarith
    rw [div_eq_div_iff d1.ne' d2.ne'] at f2
    nlinarith

end

end Anthro.Foraging.MarginalValue
