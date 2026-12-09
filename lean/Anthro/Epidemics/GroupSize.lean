/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Group living and pathogen load, stylised

A standard trade-off in the study of group size (e.g. Alexander 1974, *The evolution of social
behavior*, Annual Review of Ecology and Systematics 5, 325–383 [verify]): living in a larger
group brings cooperative benefits and more contacts through which infection spreads. The
model below is stylised and applies to human groups.

## Model (DEFINITION)

Group size is a real `n > 0`. A member gains `b(n)` from cooperation, with `b` concave
(diminishing returns), and pays an infection cost `τ κ(n)`, where `κ(n)` is the expected
contact load, convex and increasing in `n`, and `τ ≥ 0` is transmissibility. Net payoff
`π(n) = b(n) - τ κ(n)`.

## Main results (PROVED)

* `foc_is_max`: if `π` is concave on `(0, ∞)` (true when `b` is concave and `κ` convex) and
  `π'(n*) = 0`, then `n*` maximises `π` over `(0, ∞)`.
* `optimum_shrinks`: if `b` is concave and `κ` convex with `κ' > 0`, and `n₁`, `n₂` satisfy the
  first-order conditions `b'(nᵢ) = τᵢ κ'(nᵢ)` with `0 ≤ τ₁ < τ₂`, then `n₂ < n₁`: higher
  transmissibility shrinks the optimal group.
* Exact case `b(n) = B log n`, `κ(n) = k n` (contacts proportional to group size):
  `log_linear_optimum` gives the optimum `n* = B/(τ k)` as a global maximum, and
  `log_linear_strictAnti` shows it falls strictly as `τ` rises.
-/

namespace Anthro.Epidemics.GroupSize

open Real Set

/-- PROVED. A concave payoff with zero derivative at `n*` is maximised there on `(0, ∞)`. -/
theorem foc_is_max {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Ioi 0) f) {n : ℝ} (hn : 0 < n)
    (hd : HasDerivAt f 0 n) {m : ℝ} (hm : 0 < m) : f m ≤ f n := by
  rcases lt_trichotomy m n with h | h | h
  · have := hf.le_slope_of_hasDerivAt hm hn h hd
    rw [slope_def_field] at this
    have hpos : 0 < n - m := by linarith
    rw [le_div_iff₀ hpos] at this; linarith
  · rw [h]
  · have := hf.slope_le_of_hasDerivAt hn hm h hd
    rw [slope_def_field] at this
    have hpos : 0 < m - n := by linarith
    rw [div_le_iff₀ hpos] at this; linarith

/-- PROVED. Higher transmissibility shrinks the optimal group: first-order conditions at
`τ₁ < τ₂` give `n₂ < n₁` (`b` concave, `κ` convex with positive derivative, `τ₁ ≥ 0`). -/
theorem optimum_shrinks {b κ : ℝ → ℝ} (hb : ConcaveOn ℝ (Ioi 0) b) (hκ : ConvexOn ℝ (Ioi 0) κ)
    (hbd : ∀ x ∈ Ioi (0 : ℝ), DifferentiableAt ℝ b x)
    (hκd : ∀ x ∈ Ioi (0 : ℝ), DifferentiableAt ℝ κ x)
    (hκpos : ∀ x ∈ Ioi (0 : ℝ), 0 < deriv κ x) {τ₁ τ₂ n₁ n₂ : ℝ} (hτ₁ : 0 ≤ τ₁) (hτ : τ₁ < τ₂)
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (h₁ : deriv b n₁ = τ₁ * deriv κ n₁)
    (h₂ : deriv b n₂ = τ₂ * deriv κ n₂) : n₂ < n₁ := by
  by_contra hle
  push Not at hle
  have hb' := hb.antitoneOn_deriv hbd hn₁ hn₂ hle
  have hκ' := hκ.monotoneOn_deriv hκd hn₁ hn₂ hle
  have hk1 := hκpos n₁ hn₁
  have : τ₁ * deriv κ n₁ < τ₂ * deriv κ n₂ := by nlinarith
  linarith

/-- DEFINITION. Exact case: `π(n) = B log n - τ k n`. -/
noncomputable def piLog (B τ k n : ℝ) : ℝ := B * log n - τ * k * n

/-- PROVED. For `B, τ, k > 0`, the optimum of `B log n - τ k n` over `(0, ∞)` is
`n* = B/(τ k)`. -/
theorem log_linear_optimum {B τ k : ℝ} (hB : 0 < B) (hτ : 0 < τ) (hk : 0 < k) {m : ℝ}
    (hm : 0 < m) : piLog B τ k m ≤ piLog B τ k (B / (τ * k)) := by
  have hn : 0 < B / (τ * k) := div_pos hB (mul_pos hτ hk)
  have hconc : ConcaveOn ℝ (Ioi 0) (piLog B τ k) := by
    have h1 : ConcaveOn ℝ (Ioi 0) (fun n => B * log n) :=
      strictConcaveOn_log_Ioi.concaveOn.smul hB.le
    have h2 : ConvexOn ℝ (Ioi 0) (fun n : ℝ => τ * k * n) :=
      (convexOn_id (convex_Ioi 0)).smul (mul_pos hτ hk).le
    exact h1.sub h2
  have hd : HasDerivAt (piLog B τ k) 0 (B / (τ * k)) := by
    have h := ((hasDerivAt_log hn.ne').const_mul B).sub ((hasDerivAt_id _).const_mul (τ * k))
    convert h using 1
    · funext y; simp [piLog]
    · field_simp; ring
  exact foc_is_max hconc hn hd hm

/-- PROVED. The exact optimum `B/(τ k)` falls strictly as transmissibility rises. -/
theorem log_linear_strictAnti {B k τ₁ τ₂ : ℝ} (hB : 0 < B) (hk : 0 < k) (hτ : 0 < τ₁)
    (h12 : τ₁ < τ₂) : B / (τ₂ * k) < B / (τ₁ * k) :=
  div_lt_div_of_pos_left hB (mul_pos hτ hk) (by nlinarith)

end Anthro.Epidemics.GroupSize
