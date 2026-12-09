/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Antibiotic resistance as selection

Andersson & Hughes (2010, *Antibiotic resistance and its cost: is it possible to reverse
resistance?*, Nature Reviews Microbiology 8, 260–271); Bonhoeffer, Lipsitch & Levin (1997,
*Evaluating treatment protocols to prevent antibiotic resistance*, PNAS 94, 12106–12111). The
setting is antibiotic use in human patients and populations.

## Model (DEFINITION)

Two bacterial strains grow exponentially in a host population. Without the drug the sensitive
strain grows at rate `r > 0`; the drug, present a fraction `f ∈ [0, 1]` of the time, lowers its
rate by `r κ`, where `κ > 0` is the kill differential in units of `r`. The resistant strain is
unaffected by the drug and pays a fitness cost `s`: it grows at `r (1 − s)` throughout.
Averaged over exposure the rates are

  `g_S = r (1 − f κ)`,  `g_R = r (1 − s)`.

From starting sizes `R₀, S₀ > 0`, the strains are `R₀ e^{g_R t}` and `S₀ e^{g_S t}`, and the odds
of resistance `R/S` are tracked.

## Main results

* `resistant_wins_iff` (ILLUSTRATION): `g_R > g_S` iff `f > s/κ`.
* `odds_eq` (PROVED): the odds are `(R₀/S₀) · e^{(g_R − g_S) t}`.
* `odds_strictMono_iff` (PROVED): the odds of resistance are strictly increasing in time iff
  the exposure frequency exceeds the cost over the kill differential, `f > s/κ`. Rising odds
  are not fixation; fixation is not stated.
* `odds_strictAnti_iff` (PROVED): after the drug is removed (`f = 0`) the odds fall strictly
  over time iff `s > 0`.
* `odds_tendsto_zero` (PROVED): with `s > 0` and no drug, the odds tend to `0`.
* `odds_halfLife` (PROVED): with `s > 0` and no drug, the odds halve every `log 2 / (r s)`
  exactly. The frequency `R/(R + S)` has no constant half-life; the odds do.
-/

namespace Anthro.Medicine.Resistance

open Real Filter Topology

noncomputable section

/-- DEFINITION. Growth rate of the sensitive strain at exposure frequency `f`, kill
differential `κ`. -/
def gS (r k f : ℝ) : ℝ := r * (1 - f * k)

/-- DEFINITION. Growth rate of the resistant strain with cost `s`. -/
def gR (r s : ℝ) : ℝ := r * (1 - s)

/-- DEFINITION. Odds of resistance at time `t`. -/
def odds (R₀ S₀ r s k f t : ℝ) : ℝ := R₀ * exp (gR r s * t) / (S₀ * exp (gS r k f * t))

/-- ILLUSTRATION (rearrangement). For `r, κ > 0`, the resistant strain grows faster iff
`f > s/κ`. -/
theorem resistant_wins_iff {r s k f : ℝ} (hr : 0 < r) (hk : 0 < k) :
    gS r k f < gR r s ↔ s / k < f := by
  unfold gS gR
  rw [div_lt_iff₀ hk, mul_lt_mul_iff_right₀ hr]
  constructor <;> intro h <;> linarith

/-- PROVED. The odds are `(R₀/S₀) e^{(g_R − g_S) t}`. -/
theorem odds_eq (R₀ S₀ r s k f t : ℝ) :
    odds R₀ S₀ r s k f t = R₀ / S₀ * exp ((gR r s - gS r k f) * t) := by
  unfold odds
  rw [sub_mul, exp_sub]
  field_simp

/-- PROVED. For `R₀, S₀, r, κ > 0`, the odds of resistance rise strictly over time iff
`f > s/κ`. -/
theorem odds_strictMono_iff {R₀ S₀ r s k f : ℝ} (hR : 0 < R₀) (hS : 0 < S₀) (hr : 0 < r)
    (hk : 0 < k) : StrictMono (odds R₀ S₀ r s k f) ↔ s / k < f := by
  have hc : 0 < R₀ / S₀ := div_pos hR hS
  rw [← resistant_wins_iff hr hk]
  simp only [StrictMono, odds_eq]
  constructor
  · intro h
    have := h (show (0 : ℝ) < 1 by norm_num)
    rw [mul_lt_mul_iff_right₀ hc, exp_lt_exp] at this
    linarith
  · intro hg a b hab
    rw [mul_lt_mul_iff_right₀ hc, exp_lt_exp]
    have : 0 < gR r s - gS r k f := by linarith
    nlinarith

/-- PROVED (helper). With no drug, `g_R − g_S = −r s`. -/
lemma diff_no_drug (r s k : ℝ) : gR r s - gS r k 0 = -(r * s) := by
  unfold gR gS; ring

/-- PROVED. With no drug, `r > 0` and `R₀, S₀ > 0`, the odds fall strictly over time iff
`s > 0`. -/
theorem odds_strictAnti_iff {R₀ S₀ r s k : ℝ} (hR : 0 < R₀) (hS : 0 < S₀) (hr : 0 < r) :
    StrictAnti (odds R₀ S₀ r s k 0) ↔ 0 < s := by
  have hc : 0 < R₀ / S₀ := div_pos hR hS
  simp only [StrictAnti, odds_eq, diff_no_drug]
  constructor
  · intro h
    have := h (show (0 : ℝ) < 1 by norm_num)
    rw [mul_lt_mul_iff_right₀ hc, exp_lt_exp] at this
    nlinarith
  · intro hs a b hab
    rw [mul_lt_mul_iff_right₀ hc, exp_lt_exp]
    have : 0 < r * s := mul_pos hr hs
    nlinarith

/-- PROVED. With no drug and `r, s > 0`, the odds tend to `0`. -/
theorem odds_tendsto_zero {R₀ S₀ r s k : ℝ} (hr : 0 < r) (hs : 0 < s) :
    Tendsto (odds R₀ S₀ r s k 0) atTop (𝓝 0) := by
  have h : Tendsto (fun t : ℝ => -(r * s) * t) atTop atBot :=
    tendsto_id.const_mul_atTop_of_neg (by nlinarith [mul_pos hr hs])
  have := (tendsto_exp_atBot.comp h).const_mul (R₀ / S₀)
  rw [mul_zero] at this
  refine this.congr fun t => ?_
  rw [odds_eq, diff_no_drug]; rfl

/-- PROVED. With no drug and `r, s > 0`, the odds halve every `log 2/(r s)` exactly. -/
theorem odds_halfLife {R₀ S₀ r s k : ℝ} (hr : 0 < r) (hs : 0 < s) (t : ℝ) :
    odds R₀ S₀ r s k 0 (t + log 2 / (r * s)) = odds R₀ S₀ r s k 0 t / 2 := by
  have hrs : r * s ≠ 0 := (mul_pos hr hs).ne'
  rw [odds_eq, odds_eq, diff_no_drug]
  have : -(r * s) * (t + log 2 / (r * s)) = -(r * s) * t + -log 2 := by
    field_simp; ring
  rw [this, exp_add, exp_neg, exp_log (by norm_num : (0 : ℝ) < 2)]
  ring

end

end Anthro.Medicine.Resistance
