/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Binge and restriction as a two-state switching cycle, stylised

Polivy & Herman (1985, *Dieting and binging: a causal analysis*, American Psychologist 40,
193–201 [verify]); Fairburn, Cooper & Shafran (2003, *Cognitive behaviour therapy for eating
disorders: a "transdiagnostic" theory and treatment*, Behaviour Research and Therapy 41,
509–528 [verify]).

## Model (DEFINITION)

During restriction a hunger drive `h` builds at rate `r > 0` (stricter restriction, larger
`r`) and relaxes at rate `κ > 0`: `dh/dt = r − κ h`, starting from `h₀` after the last
binge. A binge starts when `h` reaches the threshold `θ > h₀`, lasts a fixed time `τ`, and
resets hunger to `h₀`. The binge duration and the reset are assumed, not derived, so the
cycle period is the time to threshold plus `τ` by construction.

## Main results

* `hunger_solves` (PROVED): `h(t) = r/κ + (h₀ − r/κ) e^{−κt}` solves the equation.
* `no_binge` (PROVED): if `r ≤ κθ`, hunger never reaches the threshold.
* `hunger_lt_iff`, `hunger_at_T` (PROVED): if `r > κθ`, hunger is below threshold exactly
  before `T(r) = (log(r − κh₀) − log(r − κθ))/κ` and reaches it at `T(r)`.
* `T_strictAnti`, `hasDerivAt_T` (PROVED): `T` falls strictly as restriction tightens, with
  `dT/dr = (1/(r − κh₀) − 1/(r − κθ))/κ < 0`; hence so does the period `T(r) + τ`
  (`period_strictAnti`, ILLUSTRATION).
-/

namespace Anthro.Appetite.BingeCycle

open Real

/-- DEFINITION. Hunger `t` units after the last binge. -/
noncomputable def hunger (r κ h₀ t : ℝ) : ℝ := r / κ + (h₀ - r / κ) * exp (-(κ * t))

/-- DEFINITION. Time from reset to threshold. -/
noncomputable def T (r κ h₀ θ : ℝ) : ℝ := (log (r - κ * h₀) - log (r - κ * θ)) / κ

/-- DEFINITION. Cycle period: time to threshold plus binge duration `τ`. -/
noncomputable def period (r κ h₀ θ τ : ℝ) : ℝ := T r κ h₀ θ + τ

/-- PROVED. `hunger` starts at `h₀` and solves `dh/dt = r − κ h`. -/
theorem hunger_solves {r κ h₀ : ℝ} (hκ : 0 < κ) (t : ℝ) :
    hunger r κ h₀ 0 = h₀ ∧ HasDerivAt (hunger r κ h₀) (r - κ * hunger r κ h₀ t) t := by
  constructor
  · simp [hunger]
  · have hin : HasDerivAt (fun t : ℝ => -(κ * t)) (-(κ * 1)) t :=
      ((hasDerivAt_id' t).const_mul κ).neg
    have := ((hin.exp).const_mul (h₀ - r / κ)).const_add (r / κ)
    unfold hunger
    convert this using 1
    field_simp
    ring

/-- PROVED (helper). `hunger = (r − (r − κ h₀) e^{−κt})/κ`. -/
lemma hunger_eq {r κ h₀ : ℝ} (hκ : 0 < κ) (t : ℝ) :
    hunger r κ h₀ t = (r - (r - κ * h₀) * exp (-(κ * t))) / κ := by
  unfold hunger; field_simp; ring

/-- PROVED. If `r ≤ κθ` and `h₀ < θ`, hunger stays below threshold at all `t ≥ 0`. -/
theorem no_binge {r κ h₀ θ : ℝ} (hκ : 0 < κ) (hh : h₀ < θ) (hr : r ≤ κ * θ) {t : ℝ}
    (ht : 0 ≤ t) : hunger r κ h₀ t < θ := by
  have he : 0 < exp (-(κ * t)) := exp_pos _
  have he1 : exp (-(κ * t)) ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
  rw [hunger_eq hκ, div_lt_iff₀ hκ]
  have h1 : r * (1 - exp (-(κ * t))) ≤ κ * θ * (1 - exp (-(κ * t))) :=
    mul_le_mul_of_nonneg_right hr (by linarith)
  have h2 : κ * h₀ * exp (-(κ * t)) < κ * θ * exp (-(κ * t)) :=
    mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hh hκ) he
  linarith

/-- PROVED. If `κθ < r` and `h₀ < θ`, hunger is below threshold iff `t < T(r)`. -/
theorem hunger_lt_iff {r κ h₀ θ : ℝ} (hκ : 0 < κ) (hh : h₀ < θ) (hr : κ * θ < r) (t : ℝ) :
    hunger r κ h₀ t < θ ↔ t < T r κ h₀ θ := by
  have ha : 0 < r - κ * h₀ := by nlinarith
  have hb : 0 < r - κ * θ := by linarith
  rw [hunger_eq hκ, div_lt_iff₀ hκ, T, lt_div_iff₀ hκ]
  have e : (r - κ * h₀) * exp (-(κ * t)) = exp (log (r - κ * h₀) - κ * t) := by
    rw [exp_sub, exp_log ha, exp_neg, div_eq_mul_inv]
  constructor
  · intro h
    have h1 : r - κ * θ < exp (log (r - κ * h₀) - κ * t) := by rw [← e]; linarith
    rw [← log_lt_iff_lt_exp hb] at h1
    linarith
  · intro h
    have h1 : log (r - κ * θ) < log (r - κ * h₀) - κ * t := by linarith
    rw [log_lt_iff_lt_exp hb, ← e] at h1
    linarith

/-- PROVED. If `κθ < r`, hunger reaches the threshold at exactly `T(r) > 0`. -/
theorem hunger_at_T {r κ h₀ θ : ℝ} (hκ : 0 < κ) (hh : h₀ < θ) (hr : κ * θ < r) :
    hunger r κ h₀ (T r κ h₀ θ) = θ ∧ 0 < T r κ h₀ θ := by
  have ha : 0 < r - κ * h₀ := by nlinarith
  have hb : 0 < r - κ * θ := by linarith
  constructor
  · rw [hunger_eq hκ, T, mul_div_cancel₀ _ hκ.ne', neg_sub, exp_sub, exp_log ha, exp_log hb]
    field_simp
    ring
  · unfold T
    apply div_pos _ hκ
    rw [sub_pos]
    exact log_lt_log hb (by nlinarith)

/-- PROVED. Stricter restriction shortens the time to binge: `κθ < r₁ < r₂ → T r₂ < T r₁`. -/
theorem T_strictAnti {r₁ r₂ κ h₀ θ : ℝ} (hκ : 0 < κ) (hh : h₀ < θ) (hr : κ * θ < r₁)
    (h12 : r₁ < r₂) : T r₂ κ h₀ θ < T r₁ κ h₀ θ := by
  unfold T
  apply div_lt_div_of_pos_right _ hκ
  have ha1 : 0 < r₁ - κ * h₀ := by nlinarith
  have hb1 : 0 < r₁ - κ * θ := by linarith
  have ha2 : 0 < r₂ - κ * h₀ := by nlinarith
  have hb2 : 0 < r₂ - κ * θ := by linarith
  rw [← log_div ha2.ne' hb2.ne', ← log_div ha1.ne' hb1.ne']
  apply log_lt_log (div_pos ha2 hb2)
  rw [div_lt_div_iff₀ hb2 hb1]
  nlinarith [mul_pos (mul_pos hκ (sub_pos.mpr h12)) (sub_pos.mpr hh)]

/-- PROVED. `dT/dr = (1/(r − κh₀) − 1/(r − κθ))/κ`, which is negative. -/
theorem hasDerivAt_T {r κ h₀ θ : ℝ} (hκ : 0 < κ) (hh : h₀ < θ) (hr : κ * θ < r) :
    HasDerivAt (fun r => T r κ h₀ θ) ((1 / (r - κ * h₀) - 1 / (r - κ * θ)) / κ) r ∧
      (1 / (r - κ * h₀) - 1 / (r - κ * θ)) / κ < 0 := by
  have ha : 0 < r - κ * h₀ := by nlinarith
  have hb : 0 < r - κ * θ := by linarith
  constructor
  · have h1 : HasDerivAt (fun r => r - κ * h₀) 1 r := (hasDerivAt_id r).sub_const _
    have h2 : HasDerivAt (fun r => r - κ * θ) 1 r := (hasDerivAt_id r).sub_const _
    have := ((h1.log ha.ne').sub (h2.log hb.ne')).div_const κ
    unfold T
    convert this using 1
  · apply div_neg_of_neg_of_pos _ hκ
    rw [sub_neg]
    exact one_div_lt_one_div_of_lt hb (by nlinarith)

/-- ILLUSTRATION (adds the constant `τ` to `T_strictAnti`). The cycle period falls strictly
as restriction tightens. -/
theorem period_strictAnti {r₁ r₂ κ h₀ θ τ : ℝ} (hκ : 0 < κ) (hh : h₀ < θ) (hr : κ * θ < r₁)
    (h12 : r₁ < r₂) : period r₂ κ h₀ θ τ < period r₁ κ h₀ θ τ := by
  unfold period
  linarith [T_strictAnti hκ hh hr h12]

end Anthro.Appetite.BingeCycle
