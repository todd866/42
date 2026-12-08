/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# The Smith–Fretwell offspring size–number trade-off

Smith & Fretwell (1974, *The optimal balance between size and number of offspring*,
American Naturalist 108, 499–506 [verify]). A parent with budget `R > 0` makes offspring of
size `s > 0`, so `R / s` of them (continuous approximation), each with fitness `f s`.
Parental fitness is `W_R(s) = (R / s) · f s`.

## Main results

* `optimum_independent_of_budget` (PROVED): `s*` maximises `W_R` over sizes `s > 0` iff it
  maximises `W_{R'}`, for any two positive budgets. Richer parents make more offspring, not
  larger ones.
* `marginal_value_necessary` (BRIDGE): at an interior local maximum where `f` is
  differentiable, `f'(s*) = f(s*) / s*`: the tangent to `f` at `s*` passes through the origin.
* `marginal_value_sufficient` (BRIDGE): if `f` is concave on `(0, ∞)` and the marginal value
  condition holds at `s* > 0`, then `s*` maximises `W_R` over all `s > 0`.

Not modelled: integer brood sizes, a minimum viable size, and offspring fitness that depends
on how many siblings there are.
-/

namespace Anthro.LifeHistory.SmithFretwell

open Set

noncomputable section

/-- DEFINITION. Parental fitness: number of offspring `R / s` times offspring fitness. -/
def parentFitness (R : ℝ) (f : ℝ → ℝ) (s : ℝ) : ℝ := R * f s / s

/-- PROVED. The optimal offspring size does not depend on the parent's budget. -/
theorem optimum_independent_of_budget (f : ℝ → ℝ) {R R' : ℝ} (hR : 0 < R) (hR' : 0 < R')
    (s₀ : ℝ) :
    (∀ s, 0 < s → parentFitness R f s ≤ parentFitness R f s₀) ↔
      (∀ s, 0 < s → parentFitness R' f s ≤ parentFitness R' f s₀) := by
  have key : ∀ {Q : ℝ}, 0 < Q → ∀ s,
      (parentFitness Q f s ≤ parentFitness Q f s₀ ↔ f s / s ≤ f s₀ / s₀) := by
    intro Q hQ s
    unfold parentFitness
    rw [mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_iff_of_pos_left hQ
  constructor
  · intro h s hs; exact (key hR' s).mpr ((key hR s).mp (h s hs))
  · intro h s hs; exact (key hR s).mpr ((key hR' s).mp (h s hs))

/-- BRIDGE (Smith & Fretwell 1974). At an interior local maximum `s* > 0` of parental fitness
(budget `R > 0`) where `f` has derivative `f'`, the marginal value condition
`f' = f(s*) / s*` holds. -/
theorem marginal_value_necessary {R : ℝ} (hR : 0 < R) {f : ℝ → ℝ} {s₀ f' : ℝ}
    (hs : 0 < s₀) (hmax : IsLocalMax (parentFitness R f) s₀) (hf : HasDerivAt f f' s₀) :
    f' = f s₀ / s₀ := by
  have hW : HasDerivAt (parentFitness R f) ((R * f' * s₀ - R * f s₀ * 1) / s₀ ^ 2) s₀ :=
    (hf.const_mul R).div (hasDerivAt_id' s₀) hs.ne'
  have h0 := hmax.hasDerivAt_eq_zero hW
  rw [div_eq_zero_iff] at h0
  rcases h0 with h0 | h0
  · rw [eq_div_iff hs.ne']
    have : R * (f' * s₀ - f s₀) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hR.ne'
    · linarith
  · exact absurd h0 (pow_ne_zero 2 hs.ne')

/-- BRIDGE (Smith & Fretwell 1974). If offspring fitness `f` is concave on `(0, ∞)`,
differentiable at `s* > 0` with `f'(s*) = f(s*) / s*`, then `s*` maximises parental
fitness over all positive sizes, for any budget `R ≥ 0`. -/
theorem marginal_value_sufficient {R : ℝ} (hR : 0 ≤ R) {f : ℝ → ℝ} {s₀ f' : ℝ}
    (hs : 0 < s₀) (hconc : ConcaveOn ℝ (Ioi 0) f) (hf : HasDerivAt f f' s₀)
    (hmv : f' = f s₀ / s₀) :
    ∀ s, 0 < s → parentFitness R f s ≤ parentFitness R f s₀ := by
  intro s hspos
  -- tangent-line bound `f s ≤ f s₀ + f' (s - s₀)`
  have htan : f s ≤ f s₀ + f' * (s - s₀) := by
    rcases lt_trichotomy s s₀ with hlt | heq | hgt
    · have := hconc.le_slope_of_hasDerivAt (mem_Ioi.mpr hspos) (mem_Ioi.mpr hs) hlt hf
      rw [slope_def_field] at this
      rw [le_div_iff₀ (by linarith)] at this
      linarith
    · rw [heq]; linarith
    · have := hconc.slope_le_of_hasDerivAt (mem_Ioi.mpr hs) (mem_Ioi.mpr hspos) hgt hf
      rw [slope_def_field] at this
      rw [div_le_iff₀ (by linarith)] at this
      linarith
  rw [hmv] at htan
  have hratio : f s / s ≤ f s₀ / s₀ := by
    rw [div_le_div_iff₀ hspos hs]
    have : f s₀ + f s₀ / s₀ * (s - s₀) = f s₀ * s / s₀ := by field_simp; ring
    rw [this] at htan
    rw [le_div_iff₀ hs] at htan
    linarith
  unfold parentFitness
  rw [mul_div_assoc, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hratio hR

end

end Anthro.LifeHistory.SmithFretwell
