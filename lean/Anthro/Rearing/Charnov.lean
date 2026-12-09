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

A person is born at size `W₀ = a⁴` (`a ≥ 0`), grows until maturity at age `α`, and then turns
the same production into reproduction. Growth follows `dW/dt = A·W^{3/4}` (`A > 0`), so
`W(t) = (a + A t/4)^4`. After maturity, reproduction proceeds at rate `A·W(α)^{3/4}`. Mortality
is `M > 0` at every age, so survival to maturity is `e^{-Mα}` and expected adult life is `1/M`.
Expected lifetime reproduction is

  `R₀(α) = e^{-Mα} · A·W(α)^{3/4} / M`.

More generally `F(α) = K · α^b · e^{-Mα}` with `K, b > 0`.

## Main results

* `F_le` / `F_lt` (PROVED): for `α > 0`, `F(α) ≤ F(b/M)`, strictly unless `α = b/M`.
* `alphaM_invariant` (PROVED): any maximiser `α > 0` of `F` satisfies `α · M = b`, whatever
  `K` and `M`.
* `growth_hasDerivAt` (PROVED): `W(t) = (a + A t/4)^4` solves `dW/dt = A·W^{3/4}` for `t ≥ 0`.
* `R0_eq` (PROVED): `R₀(α) = e^{4aM/A} · F(α + 4a/A)` with `K = A⁴/(64 M)` and `b = 3`.
* `charnov_alphaM_general` (PROVED): if the optimum is at a positive age (`4a/A < 3/M`), the
  optimal age at maturity satisfies `α · M = 3 (1 − δ^{1/4})`, where `δ = W₀/W(α)` is size at
  birth relative to adult size.
* `charnov_alphaM` (PROVED): from zero size at birth (`a = 0`), `α · M = 3`.

Which case is proved: one mortality rate at every age, the `3/4` growth law, and no offspring
size trade-off or density dependence. Under these assumptions `α · M` is the same in every
population whose relative birth size `δ` is the same, whatever its mortality and growth
constant.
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

/-- DEFINITION. Size at age `t` under `dW/dt = A W^{3/4}`, `W(0) = a⁴`. -/
noncomputable def W (A a t : ℝ) : ℝ := (a + A * t / 4) ^ 4

/-- PROVED (helper). `W(t)^{3/4} = (a + A t/4)^3` when `a + A t/4 ≥ 0`. -/
lemma W_rpow {A a t : ℝ} (h : 0 ≤ a + A * t / 4) :
    W A a t ^ ((3 : ℝ) / 4) = (a + A * t / 4) ^ 3 := by
  unfold W
  rw [← rpow_natCast (a + A * t / 4) 4, ← rpow_mul h]
  norm_num

/-- PROVED. `W(t) = (a + A t/4)^4` solves `dW/dt = A·W^{3/4}` for `A > 0`, `a ≥ 0`, `t ≥ 0`. -/
theorem growth_hasDerivAt {A a t : ℝ} (hA : 0 < A) (ha : 0 ≤ a) (ht : 0 ≤ t) :
    HasDerivAt (W A a) (A * W A a t ^ ((3 : ℝ) / 4)) t := by
  rw [W_rpow (by positivity)]
  have h : HasDerivAt (fun t => a + A * t / 4) (A / 4) t := by
    simpa using (((hasDerivAt_id t).const_mul A).div_const 4).const_add a
  have := h.pow 4
  unfold W
  convert this using 1
  push_cast; ring

/-- DEFINITION. Expected lifetime reproduction with maturity at `α`. -/
noncomputable def R0 (A a M α : ℝ) : ℝ := exp (-(M * α)) * (A * W A a α ^ ((3 : ℝ) / 4)) / M

/-- PROVED. `R₀(α) = e^{4aM/A} · F(α + 4a/A)` with `K = A⁴/(64 M)`, `b = 3`, for `α > 0`. -/
theorem R0_eq {A a M α : ℝ} (hA : 0 < A) (ha : 0 ≤ a) (hα : 0 < α) :
    R0 A a M α = exp (4 * a * M / A) * F (A ^ 4 / (64 * M)) 3 M (α + 4 * a / A) := by
  have hβ : 0 ≤ α + 4 * a / A := by positivity
  unfold R0 F
  rw [W_rpow (by positivity), show (α + 4 * a / A) ^ (3 : ℝ) = (α + 4 * a / A) ^ (3 : ℕ) by
    rw [← rpow_natCast]; norm_num]
  have he : exp (-(M * α)) = exp (4 * a * M / A) * exp (-(M * (α + 4 * a / A))) := by
    rw [← exp_add]; congr 1; field_simp; ring
  rw [he]
  have hx : a + A * α / 4 = A / 4 * (α + 4 * a / A) := by field_simp; ring
  rw [hx]
  ring

/-- PROVED. If the optimum lies at a positive age (`4a/A < 3/M`), the age at maturity that
maximises `R₀` over positive ages satisfies `α · M = 3 (1 − a/(a + A α/4))`, that is
`3 (1 − δ^{1/4})` with `δ = W(0)/W(α)`. -/
theorem charnov_alphaM_general {A a M α : ℝ} (hA : 0 < A) (ha : 0 ≤ a) (hM : 0 < M)
    (hα : 0 < α) (hint : 4 * a / A < 3 / M)
    (hmax : ∀ β, 0 < β → R0 A a M β ≤ R0 A a M α) :
    α * M = 3 * (1 - a / (a + A * α / 4)) := by
  set K := A ^ 4 / (64 * M) with hK
  have hK0 : 0 < K := by positivity
  have hE : 0 < exp (4 * a * M / A) := exp_pos _
  have hβ : 0 < α + 4 * a / A := by positivity
  have hopt : α + 4 * a / A = 3 / M := by
    by_contra hne
    have hlt := F_lt hK0 (by norm_num : (0 : ℝ) < 3) hM hβ hne
    have hpos : 0 < 3 / M - 4 * a / A := by linarith
    have := hmax (3 / M - 4 * a / A) hpos
    rw [R0_eq hA ha hpos, R0_eq hA ha hα, sub_add_cancel] at this
    have := le_of_mul_le_mul_left this hE
    linarith
  have hden : 0 < a + A * α / 4 := by positivity
  have hx : a + A * α / 4 = 3 * A / (4 * M) := by
    have : α = 3 / M - 4 * a / A := by linarith
    rw [this]; field_simp; ring
  rw [hx]
  have : α = 3 / M - 4 * a / A := by linarith
  rw [this]
  field_simp

/-- PROVED. From zero size at birth, the optimal age at maturity satisfies `α · M = 3`,
whatever the growth constant `A` and the mortality `M`. -/
theorem charnov_alphaM {A M α : ℝ} (hA : 0 < A) (hM : 0 < M) (hα : 0 < α)
    (hmax : ∀ β, 0 < β → R0 A 0 M β ≤ R0 A 0 M α) : α * M = 3 := by
  have := charnov_alphaM_general hA le_rfl hM hα (by simp; positivity) hmax
  rw [this]; simp

end Anthro.Rearing.Charnov
