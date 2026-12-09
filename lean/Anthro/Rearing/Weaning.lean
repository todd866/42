/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Weaning age and the interbirth interval, stylised

Sellen (2007, *Evolution of infant and young child feeding: implications for contemporary
public health*, Annual Review of Nutrition 27, 123–148 [verify]); Hawkes, O'Connell, Blurton
Jones, Alvarez & Charnov (1998, *Grandmothering, menopause, and the evolution of human life
histories*, PNAS 95, 1336–1339 [verify]); Kaplan, Hill, Lancaster & Hurtado (2000, *A theory of
human life history evolution: diet, intelligence, and longevity*, Evolutionary Anthropology 9,
156–185 [verify]); Hrdy (2009, *Mothers and Others* [verify]).

## Model (DEFINITION)

A mother nurses one child at a time. Weaning at age `w ≥ 0` frees her to conceive, and the
next birth follows after a fixed interval `c > 0` (recovery and gestation), so the interbirth
interval is `w + c`. A weaned child survives to adulthood with probability
`s(w) = (w + f)/(w + f + h)`: survival rises with the provisioning the child has received,
counted in units of nursing time, and saturates with half-saturation constant `h > 0`.
Alloparental food sharing `0 ≤ f < c` is food from others, in the same units, that the child
receives in addition to milk. The mother's rate of producing surviving children is

  `R(w) = s(w) / (w + c)`.

## Main results

* `R_le` (PROVED): for every `w ≥ 0`, `R(w) ≤ 1/(√h + √(c − f))²`.
* `R_wstar` (PROVED): the bound is attained at `w* = √h·√(c − f) − f`.
* `R_lt` (PROVED): for `w ≥ 0` with `w ≠ w*`, `R(w)` is strictly below the bound, so `w*`
  is the unique optimum when it is feasible.
* `wstar_nonneg_iff` (PROVED): `w* ≥ 0` iff `f² ≤ h (c − f)`; otherwise the optimum is a
  corner (wean at once) that is not formalised here.
* `wstar_strictAnti` (PROVED): the optimal weaning age falls strictly as alloparental food
  sharing `f` rises; so does the optimal interbirth interval `w* + c` (`interval_strictAnti`).
* `Rstar_strictMono` (PROVED): the best attainable rate rises strictly with `f`.
-/

namespace Anthro.Rearing.Weaning

open Real

/-- DEFINITION. Rate of producing surviving children when weaning at `w`. -/
noncomputable def R (c f h w : ℝ) : ℝ := (w + f) / (w + f + h) / (w + c)

/-- DEFINITION. The optimal weaning age `w* = √h·√(c − f) − f`. -/
noncomputable def wstar (c f h : ℝ) : ℝ := √h * √(c - f) - f

/-- DEFINITION. The best attainable rate `1/(√h + √(c − f))²`. -/
noncomputable def Rstar (c f h : ℝ) : ℝ := 1 / (√h + √(c - f)) ^ 2

/-- PROVED (helper). The key inequality in cross-multiplied form. -/
lemma key {c f h w : ℝ} (hfc : f < c) (hh : 0 < h) :
    (w + f) * (√h + √(c - f)) ^ 2 =
      (w + f + h) * (w + c) - (w + f - √h * √(c - f)) ^ 2 := by
  have h1 : √h ^ 2 = h := sq_sqrt hh.le
  have h2 : √(c - f) ^ 2 = c - f := sq_sqrt (by linarith)
  linear_combination (w + c) * h1 + (w + f + √h ^ 2) * h2

/-- PROVED. For every `w ≥ 0`, `R(w) ≤ 1/(√h + √(c − f))²`. -/
theorem R_le {c f h w : ℝ} (hf : 0 ≤ f) (hfc : f < c) (hh : 0 < h) (hw : 0 ≤ w) :
    R c f h w ≤ Rstar c f h := by
  have hs : 0 < √h := sqrt_pos.mpr hh
  have hd1 : 0 < w + f + h := by linarith
  have hd2 : 0 < w + c := by linarith
  have hS : 0 < (√h + √(c - f)) ^ 2 := by positivity
  unfold R Rstar
  rw [div_div, div_le_div_iff₀ (mul_pos hd1 hd2) hS, one_mul, key hfc hh]
  nlinarith [sq_nonneg (w + f - √h * √(c - f))]

/-- PROVED. For `w ≥ 0`, `w ≠ w*`: `R(w)` is strictly below the bound. -/
theorem R_lt {c f h w : ℝ} (hf : 0 ≤ f) (hfc : f < c) (hh : 0 < h) (hw : 0 ≤ w)
    (hne : w ≠ wstar c f h) : R c f h w < Rstar c f h := by
  have hs : 0 < √h := sqrt_pos.mpr hh
  have hd1 : 0 < w + f + h := by linarith
  have hd2 : 0 < w + c := by linarith
  have hS : 0 < (√h + √(c - f)) ^ 2 := by positivity
  have hne' : w + f - √h * √(c - f) ≠ 0 := by
    intro h0; apply hne; unfold wstar; linarith
  unfold R Rstar
  rw [div_div, div_lt_div_iff₀ (mul_pos hd1 hd2) hS, one_mul, key hfc hh]
  have := pow_pos (abs_pos.mpr hne') 2
  rw [sq_abs] at this
  linarith

/-- PROVED. The bound is attained at `w*`. -/
theorem R_wstar {c f h : ℝ} (hfc : f < c) (hh : 0 < h) : R c f h (wstar c f h) = Rstar c f h := by
  have hs : 0 < √h := sqrt_pos.mpr hh
  have hd : 0 < √(c - f) := sqrt_pos.mpr (by linarith)
  have h1 : √h ^ 2 = h := sq_sqrt hh.le
  have h2 : √(c - f) ^ 2 = c - f := sq_sqrt (by linarith)
  have hd1 : √h * √(c - f) - f + f + h ≠ 0 := by nlinarith [mul_pos hs hd]
  have hd2 : √h * √(c - f) - f + c ≠ 0 := by nlinarith [mul_pos hs hd]
  have hS : (√h + √(c - f)) ^ 2 ≠ 0 := by positivity
  unfold R Rstar wstar
  rw [div_div, div_eq_div_iff (mul_ne_zero hd1 hd2) hS]
  linear_combination (√h * √(c - f) + c - f) * h1 + (√h * √(c - f) + √h ^ 2) * h2

/-- PROVED. `w* ≥ 0` iff `f² ≤ h (c − f)`. -/
theorem wstar_nonneg_iff {c f h : ℝ} (hf : 0 ≤ f) (hfc : f < c) (hh : 0 < h) :
    0 ≤ wstar c f h ↔ f ^ 2 ≤ h * (c - f) := by
  unfold wstar
  rw [← sqrt_mul hh.le, sub_nonneg, le_sqrt hf (by nlinarith)]

/-- PROVED. The optimal weaning age falls strictly as alloparental food sharing rises. -/
theorem wstar_strictAnti {c h f₁ f₂ : ℝ} (h12 : f₁ < f₂) :
    wstar c f₂ h < wstar c f₁ h := by
  unfold wstar
  have : √(c - f₂) ≤ √(c - f₁) := sqrt_le_sqrt (by linarith)
  have := mul_le_mul_of_nonneg_left this (sqrt_nonneg h)
  linarith

/-- PROVED. The optimal interbirth interval `w* + c` falls strictly as food sharing rises. -/
theorem interval_strictAnti {c h f₁ f₂ : ℝ} (h12 : f₁ < f₂) :
    wstar c f₂ h + c < wstar c f₁ h + c := by
  linarith [wstar_strictAnti (c := c) (h := h) h12]

/-- PROVED. The best attainable rate rises strictly with food sharing. -/
theorem Rstar_strictMono {c h f₁ f₂ : ℝ} (hh : 0 < h) (h12 : f₁ < f₂) (h2c : f₂ < c) :
    Rstar c f₁ h < Rstar c f₂ h := by
  unfold Rstar
  have hs : 0 < √h := sqrt_pos.mpr hh
  have hlt : √(c - f₂) < √(c - f₁) := sqrt_lt_sqrt (by linarith) (by linarith)
  have h0 : 0 ≤ √(c - f₂) := sqrt_nonneg _
  apply one_div_lt_one_div_of_lt (by positivity)
  apply pow_lt_pow_left₀ (by linarith) (by positivity) (by norm_num)

end Anthro.Rearing.Weaning
