/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# A life-history invariant: age at maturity times adult mortality, stylised

Charnov (1993, *Life History Invariants: Some Explorations of Symmetry in Evolutionary
Ecology*, Oxford University Press [verify]); Charnov (1991, *Evolution of life history
variation among …* [title abridged], PNAS 88, 1134–1137 [verify], used here for its growth law
only). Applied across human populations that differ in adult mortality; see Walker et al.
(2006, *Growth rates and life histories in twenty-two small-scale societies*, American Journal
of Human Biology 18, 295–311 [verify]).

## Model (DEFINITION)

A person grows until maturity at age `α` and then turns the same production into
reproduction. Growth follows `dW/dt = A·W^{3/4}` from `W(0) = 0` (`A > 0`), so
`W(t) = (A t/4)^4`. After maturity, reproduction proceeds at rate `A·W(α)^{3/4}`. Mortality is
`M > 0` at every age, so survival to maturity is `e^{-Mα}` and expected adult life is `1/M`.
Expected lifetime reproduction is

  `R₀(α) = e^{-Mα} · A·W(α)^{3/4} / M = (A⁴/(64 M)) · α³ · e^{-Mα}`.

More generally `F(α) = K · α^b · e^{-Mα}` with `K, b > 0`.

## Main results

* `F_le` / `F_lt` (PROVED): for `α > 0`, `F(α) ≤ F(b/M)`, strictly unless `α = b/M`.
* `alphaM_invariant` (PROVED): any maximiser `α > 0` of `F` satisfies `α · M = b`, whatever
  `K` and `M`: the product is invariant across mortality regimes, and the constant is the
  exponent `b`.
* `growth_hasDerivAt` (PROVED): `W(t) = (A t/4)^4` solves `dW/dt = A·W^{3/4}` for `t ≥ 0`.
* `R0_eq` (PROVED): `R₀` is `F` with `K = A⁴/(64 M)` and `b = 3`.
* `charnov_alphaM` (PROVED): in this model the optimal age at maturity satisfies `α · M = 3`.

This is a special case of Charnov's model: mortality before maturity equals adult mortality,
and offspring size and density dependence are left out. Charnov's own model separates
juvenile from adult mortality, and his constant differs; the invariance of `α·M` holds here
for the stated reason (the optimum scales as `1/M`), but the value `3` belongs to this special
case only.
-/

namespace Anthro.Rearing.Charnov

open Real

/-- DEFINITION. Expected lifetime reproduction with power-law output `K α^b`. -/
noncomputable def F (K b M α : ℝ) : ℝ := K * α ^ b * exp (-(M * α))

/-- PROVED (helper). The log-fitness inequality `b log α − Mα ≤ b log(b/M) − b`, strict unless
`α = b/M`. -/
lemma log_ineq {b M α : ℝ} (hb : 0 < b) (hM : 0 < M) (hα : 0 < α) :
    b * log α - M * α ≤ b * log (b / M) - b ∧
      (α ≠ b / M → b * log α - M * α < b * log (b / M) - b) := by
  have hx : 0 < α * M / b := by positivity
  have hlog : log (α * M / b) = log α + log M - log b := by
    rw [log_div (by positivity) hb.ne', log_mul hα.ne' hM.ne']
  have hbm : log (b / M) = log b - log M := log_div hb.ne' hM.ne'
  have e : b * (α * M / b - 1) = M * α - b := by field_simp
  constructor
  · have h := log_le_sub_one_of_pos hx
    have := mul_le_mul_of_nonneg_left h hb.le
    rw [hlog, e] at this
    rw [hbm]; nlinarith
  · intro hne
    have hx1 : α * M / b ≠ 1 := by
      intro h1; apply hne
      rw [div_eq_one_iff_eq hb.ne'] at h1
      field_simp; linarith
    have h := log_lt_sub_one_of_pos hx hx1
    have := mul_lt_mul_of_pos_left h hb
    rw [hlog, e] at this
    rw [hbm]; nlinarith

/-- PROVED (helper). `F` in exponential form. -/
lemma F_eq_exp {K b M α : ℝ} (hα : 0 < α) : F K b M α = K * exp (b * log α - M * α) := by
  unfold F
  rw [rpow_def_of_pos hα, mul_assoc, ← exp_add]; ring_nf

/-- PROVED. For `α > 0`: `F(α) ≤ F(b/M)`. -/
theorem F_le {K b M α : ℝ} (hK : 0 < K) (hb : 0 < b) (hM : 0 < M) (hα : 0 < α) :
    F K b M α ≤ F K b M (b / M) := by
  have hs : 0 < b / M := div_pos hb hM
  rw [F_eq_exp hα, F_eq_exp hs]
  have h1 := (log_ineq hb hM hα).1
  have e : M * (b / M) = b := by field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr h1) hK.le

/-- PROVED. For `α > 0` with `α ≠ b/M`: `F(α) < F(b/M)`. -/
theorem F_lt {K b M α : ℝ} (hK : 0 < K) (hb : 0 < b) (hM : 0 < M) (hα : 0 < α)
    (hne : α ≠ b / M) : F K b M α < F K b M (b / M) := by
  have hs : 0 < b / M := div_pos hb hM
  rw [F_eq_exp hα, F_eq_exp hs]
  have h1 := (log_ineq hb hM hα).2 hne
  have e : M * (b / M) = b := by field_simp
  rw [e]
  exact mul_lt_mul_of_pos_left (exp_lt_exp.mpr h1) hK

/-- PROVED. Any maximiser `α > 0` of `F` over positive ages satisfies `α · M = b`. -/
theorem alphaM_invariant {K b M α : ℝ} (hK : 0 < K) (hb : 0 < b) (hM : 0 < M) (hα : 0 < α)
    (hmax : ∀ β, 0 < β → F K b M β ≤ F K b M α) : α * M = b := by
  by_contra hne
  have hne' : α ≠ b / M := by
    intro h; apply hne; rw [h]; field_simp
  exact absurd (hmax (b / M) (div_pos hb hM)) (not_le.mpr (F_lt hK hb hM hα hne'))

/-- DEFINITION. Size at age `t` under `dW/dt = A W^{3/4}`, `W(0) = 0`. -/
noncomputable def W (A t : ℝ) : ℝ := (A * t / 4) ^ 4

/-- PROVED (helper). `W(t)^{3/4} = (A t/4)^3` for `A t ≥ 0`. -/
lemma W_rpow {A t : ℝ} (h : 0 ≤ A * t) : W A t ^ ((3 : ℝ) / 4) = (A * t / 4) ^ 3 := by
  have hx : 0 ≤ A * t / 4 := by positivity
  unfold W
  rw [← rpow_natCast (A * t / 4) 4, ← rpow_mul hx]
  norm_num

/-- PROVED. `W(t) = (A t/4)^4` solves `dW/dt = A·W^{3/4}` for `A > 0`, `t ≥ 0`. -/
theorem growth_hasDerivAt {A t : ℝ} (hA : 0 < A) (ht : 0 ≤ t) :
    HasDerivAt (W A) (A * W A t ^ ((3 : ℝ) / 4)) t := by
  rw [W_rpow (by positivity)]
  have h : HasDerivAt (fun t => A * t / 4) (A / 4) t := by
    simpa using ((hasDerivAt_id t).const_mul A).div_const 4
  have := h.pow 4
  unfold W
  convert this using 1
  push_cast; ring

/-- DEFINITION. Expected lifetime reproduction with maturity at `α`. -/
noncomputable def R0 (A M α : ℝ) : ℝ := exp (-(M * α)) * (A * W A α ^ ((3 : ℝ) / 4)) / M

/-- PROVED. `R₀ = F` with `K = A⁴/(64 M)` and `b = 3`, for `α > 0`. -/
theorem R0_eq {A M α : ℝ} (hA : 0 < A) (hα : 0 < α) :
    R0 A M α = F (A ^ 4 / (64 * M)) 3 M α := by
  unfold R0 F
  rw [W_rpow (by positivity), show (α : ℝ) ^ (3 : ℝ) = α ^ (3 : ℕ) by
    rw [← rpow_natCast]; norm_num]
  ring

/-- PROVED. In this model the age at maturity that maximises `R₀` satisfies `α · M = 3`,
whatever the growth constant `A` and the mortality `M`. -/
theorem charnov_alphaM {A M α : ℝ} (hA : 0 < A) (hM : 0 < M) (hα : 0 < α)
    (hmax : ∀ β, 0 < β → R0 A M β ≤ R0 A M α) : α * M = 3 := by
  refine alphaM_invariant (K := A ^ 4 / (64 * M)) (by positivity) (by norm_num) hM hα
    (fun β hβ => ?_)
  rw [← R0_eq hA hβ, ← R0_eq hA hα]
  exact hmax β hβ

end Anthro.Rearing.Charnov
