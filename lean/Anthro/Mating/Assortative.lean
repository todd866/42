/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Assortative mating and additive variance

Classical sources: Fisher (1918, *The correlation between relatives on the supposition of
Mendelian inheritance*, Transactions of the Royal Society of Edinburgh 52, 399–433); Crow &
Felsenstein (1968, *The effect of assortative mating on the genetic composition of a
population*, Eugenics Quarterly 15, 85–97 [verify]); Bulmer (1980, *The Mathematical Theory of
Quantitative Genetics*). Human societies only.

## Model (infinitesimal model)

Partners correlate with coefficient `ρ` in phenotype on a trait with heritability `h²`, so
their breeding values correlate with coefficient `r = h²·ρ`. A child's breeding value is the
parental midpoint plus a segregation term of fixed variance `V₀/2`, where `V₀` is the additive
variance under random mating. The additive variance then obeys

  `V' = (1 + r)/2 · V + V₀/2`.

`h²` is held fixed at its stationary value; in the full model it moves with `V`, which changes
the transient; the classical stationary result is read with the stationary `h²`.

## Main results

* `stationary_eq` (BRIDGE): for `h²ρ ≠ 1`, `V` is a fixed point of the recursion iff
  `V = V₀ / (1 - h²ρ)`. Whether that is an inflation is `inflates_iff` / `deflates_iff`.
* `iter_eq` (PROVED): `V_t - V* = ((1 + r)/2)^t · (V_0 - V*)`.
* `tendsto_stationary` (PROVED): for `-1 < h²ρ < 1` the variance converges to `V*` from any start.
* `inflates_iff` (PROVED): for `0 < h² ≤ 1`, `0 < V₀` and `ρ < 1`, assortative mating
  inflates the variance (`V* > V₀`) iff `ρ > 0`.
* `deflates_iff` (PROVED): under the same conditions, `V* < V₀` iff `ρ < 0`.
-/

namespace Anthro.Mating.Assortative

open Filter Topology

/-- DEFINITION. One generation of the additive-variance recursion with mate correlation `r`
in breeding value. -/
noncomputable def step (r V₀ V : ℝ) : ℝ := (1 + r) / 2 * V + V₀ / 2

/-- DEFINITION. Additive variance after `t` generations. -/
noncomputable def traj (r V₀ V : ℝ) (t : ℕ) : ℝ := (step r V₀)^[t] V

/-- DEFINITION. Stationary additive variance. -/
noncomputable def Vstar (h2 ρ V₀ : ℝ) : ℝ := V₀ / (1 - h2 * ρ)

/-- BRIDGE (Fisher 1918; Crow & Felsenstein 1968). `V₀ / (1 - h²ρ)` is the unique fixed point
of the recursion with `r = h²ρ ≠ 1`. -/
theorem stationary_eq {h2 ρ V₀ : ℝ} (hr : h2 * ρ ≠ 1) (V : ℝ) :
    step (h2 * ρ) V₀ V = V ↔ V = Vstar h2 ρ V₀ := by
  have h1 : 1 - h2 * ρ ≠ 0 := sub_ne_zero.mpr (Ne.symm hr)
  unfold step Vstar
  rw [eq_div_iff h1]
  constructor <;> intro h <;> linarith

/-- PROVED. Distance from the stationary value shrinks by `(1 + r)/2` per generation. -/
theorem iter_eq {h2 ρ V₀ : ℝ} (hr : h2 * ρ ≠ 1) (V : ℝ) (t : ℕ) :
    traj (h2 * ρ) V₀ V t - Vstar h2 ρ V₀ =
      ((1 + h2 * ρ) / 2) ^ t * (V - Vstar h2 ρ V₀) := by
  have hfix := (stationary_eq (V₀ := V₀) hr (Vstar h2 ρ V₀)).mpr rfl
  induction t with
  | zero => simp [traj]
  | succ t ih =>
    have : traj (h2 * ρ) V₀ V (t + 1) = step (h2 * ρ) V₀ (traj (h2 * ρ) V₀ V t) := by
      simp only [traj]; rw [Function.iterate_succ_apply']
    rw [this, pow_succ]
    have e : step (h2 * ρ) V₀ (traj (h2 * ρ) V₀ V t) - Vstar h2 ρ V₀ =
        (1 + h2 * ρ) / 2 * (traj (h2 * ρ) V₀ V t - Vstar h2 ρ V₀) := by
      conv_lhs => rw [← hfix]
      unfold step; ring
    rw [e, ih]; ring

/-- PROVED. For `-1 < h²ρ < 1` the additive variance converges to `V₀ / (1 - h²ρ)`. -/
theorem tendsto_stationary {h2 ρ V₀ : ℝ} (hlo : -1 < h2 * ρ) (hhi : h2 * ρ < 1) (V : ℝ) :
    Tendsto (traj (h2 * ρ) V₀ V) atTop (𝓝 (Vstar h2 ρ V₀)) := by
  have hq : |(1 + h2 * ρ) / 2| < 1 := by rw [abs_lt]; constructor <;> linarith
  have h0 := ((tendsto_pow_atTop_nhds_zero_of_abs_lt_one hq).mul_const
    (V - Vstar h2 ρ V₀)).add_const (Vstar h2 ρ V₀)
  rw [zero_mul, zero_add] at h0
  refine h0.congr fun t => ?_
  rw [← iter_eq hhi.ne V t]; ring

/-- PROVED. With `0 < h² ≤ 1`, `0 < V₀` and `ρ < 1`, assortative mating inflates the
stationary additive variance above its random-mating value iff `ρ > 0`. -/
theorem inflates_iff {h2 ρ V₀ : ℝ} (hh : 0 < h2) (hh1 : h2 ≤ 1) (hV : 0 < V₀)
    (hhi : ρ < 1) :
    V₀ < Vstar h2 ρ V₀ ↔ 0 < ρ := by
  have hr : h2 * ρ < 1 := by
    rcases le_or_gt ρ 0 with h | h
    · nlinarith
    · nlinarith
  have hd : 0 < 1 - h2 * ρ := by linarith
  unfold Vstar
  rw [lt_div_iff₀ hd]
  constructor
  · intro h
    have : 0 < V₀ * (h2 * ρ) := by nlinarith
    have := pos_of_mul_pos_right this hV.le
    exact pos_of_mul_pos_right this hh.le
  · intro h
    have : 0 < V₀ * (h2 * ρ) := mul_pos hV (mul_pos hh h)
    nlinarith

/-- PROVED. Under the same conditions, disassortative mating (`ρ < 0`) deflates the stationary
additive variance below its random-mating value, and only then. -/
theorem deflates_iff {h2 ρ V₀ : ℝ} (hh : 0 < h2) (hh1 : h2 ≤ 1) (hV : 0 < V₀)
    (hhi : ρ < 1) :
    Vstar h2 ρ V₀ < V₀ ↔ ρ < 0 := by
  have hr : h2 * ρ < 1 := by
    rcases le_or_gt ρ 0 with h | h
    · nlinarith
    · nlinarith
  have hd : 0 < 1 - h2 * ρ := by linarith
  unfold Vstar
  rw [div_lt_iff₀ hd]
  constructor
  · intro h
    by_contra hne
    push Not at hne
    nlinarith [mul_nonneg hV.le (mul_nonneg hh.le hne)]
  · intro h
    have : 0 < V₀ * (h2 * -ρ) := mul_pos hV (mul_pos hh (by linarith))
    nlinarith

end Anthro.Mating.Assortative
