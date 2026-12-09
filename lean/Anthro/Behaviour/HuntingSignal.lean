/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Tactic

/-!
# Costly signalling of hunting skill

Hawkes (1991, *Showing off: tests of an hypothesis about men's foraging goals*, Ethology and
Sociobiology 12, 29–54 [verify]); Smith & Bliege Bird (2000, *Turtle hunting and tombstone
opening: public generosity as costly signaling*, Evolution and Human Behavior 21, 245–261
[verify]); Zahavi (1975 [verify]); Grafen (1990, *Biological signals as handicaps*, Journal of
Theoretical Biology 144, 517–546 [verify]).

## Model (DEFINITION)

A hunter is of high (`H`) or low (`L`) skill, known to himself. He chooses between ordinary
foraging and a show-off strategy (pursuing large, widely shared game). Showing off costs a
type-`θ` hunter `C θ` relative to ordinary foraging (net of the food it returns; it can be
zero or negative for a skilled hunter). Others observe only the strategy; being believed
high-skill brings a social benefit `B > 0` (allies, deference, marriage prospects), being
believed low-skill brings `0`.

In a separating equilibrium in which showing off reveals high skill, beliefs are correct on
the path: show-off ⇒ believed `H`, ordinary ⇒ believed `L`.

## Main results

* `separating_iff` (PROVED): the incentive inequalities for the honest separating profile
  (high shows off, low does not) hold iff `C_H ≤ B ≤ C_L`.
* `separating_iff_of_free` (PROVED): if `C_H = 0` and `0 ≤ B`, they hold iff
  `B ≤ C_L - C_H`: the cost difference covers the benefit of being believed.
* `reverse_impossible` (PROVED): with `C_H < C_L`, the incentive inequalities for the reversed
  profile (low shows off, high does not) never hold.
* `single_crossing_iff` (PROVED; the linear two-type incentive lemma): with `0 < B` and signal
  intensity `s ≥ 0` costing `c θ · s` (`0 < c_H`, `0 < c_L`), an intensity `s` separates iff
  `B / c_L ≤ s ≤ B / c_H`; some separating intensity exists iff `c_H ≤ c_L`, i.e. iff the
  marginal cost of the signal is no higher for the better type.
-/

namespace Anthro.Behaviour.HuntingSignal

noncomputable section

/-- DEFINITION. Honest separation: the high type prefers showing off (and being believed
`H`) to ordinary foraging (and being believed `L`); the low type the reverse. -/
def IsSeparating (B CH CL : ℝ) : Prop := 0 ≤ B - CH ∧ B - CL ≤ 0

/-- DEFINITION. Reversed separation: the low type shows off and is believed `H`; the high type
forages ordinarily and is believed `L`. -/
def IsReverseSeparating (B CH CL : ℝ) : Prop := 0 ≤ B - CL ∧ B - CH ≤ 0

/-- PROVED. Honest separation holds iff `C_H ≤ B ≤ C_L`. -/
theorem separating_iff (B CH CL : ℝ) : IsSeparating B CH CL ↔ CH ≤ B ∧ B ≤ CL := by
  unfold IsSeparating; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- PROVED. If `C_H = 0` and `0 ≤ B`, the honest-separation inequalities hold iff the cost
difference `C_L - C_H` is at least the benefit `B` of being believed. -/
theorem separating_iff_of_free {B CH CL : ℝ} (hB : 0 ≤ B) (hCH : CH = 0) :
    IsSeparating B CH CL ↔ B ≤ CL - CH := by
  rw [separating_iff, hCH]; constructor
  · rintro ⟨-, h⟩; linarith
  · intro h; exact ⟨hB, by linarith⟩

/-- PROVED. If showing off is cheaper for the skilled (`C_H < C_L`), the reversed profile
never satisfies its incentive inequalities. -/
theorem reverse_impossible {B CH CL : ℝ} (hc : CH < CL) : ¬ IsReverseSeparating B CH CL := by
  unfold IsReverseSeparating; rintro ⟨h1, h2⟩; linarith

/-- DEFINITION. Intensity `s` separates when costs are `c θ · s`: the high type gains
`B - c_H s ≥ 0`, the low type would gain `B - c_L s ≤ 0`. -/
def SeparatesAt (B cH cL s : ℝ) : Prop := 0 ≤ s ∧ 0 ≤ B - cH * s ∧ B - cL * s ≤ 0

/-- PROVED (linear two-type incentive lemma, in the spirit of Spence's model). With `0 < B`
and positive marginal costs, intensity `s` separates iff `B / c_L ≤ s ≤ B / c_H`; some separating intensity exists iff
`c_H ≤ c_L` (single crossing). -/
theorem single_crossing_iff {B cH cL : ℝ} (hB : 0 < B) (hH : 0 < cH) (hL : 0 < cL) :
    (∀ s, SeparatesAt B cH cL s ↔ B / cL ≤ s ∧ s ≤ B / cH) ∧
    ((∃ s, SeparatesAt B cH cL s) ↔ cH ≤ cL) := by
  have key : ∀ s, SeparatesAt B cH cL s ↔ B / cL ≤ s ∧ s ≤ B / cH := by
    intro s
    unfold SeparatesAt
    rw [div_le_iff₀ hL, le_div_iff₀ hH]
    constructor
    · rintro ⟨-, h1, h2⟩; constructor <;> linarith
    · rintro ⟨h1, h2⟩
      refine ⟨?_, by linarith, by linarith⟩
      by_contra hs; push Not at hs; nlinarith
  refine ⟨key, ?_⟩
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨h1, h2⟩ := (key s).mp hs
    have := h1.trans h2
    rw [div_le_div_iff_of_pos_left hB hL hH] at this
    exact this
  · intro h
    refine ⟨B / cL, (key _).mpr ⟨le_rfl, ?_⟩⟩
    exact div_le_div_of_nonneg_left hB.le hH h

end

end Anthro.Behaviour.HuntingSignal
