/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import FortyTwo.Primitives
import Signalling.Games.Rubinstein
import Anthro.Power.Lanchester

/-!
# Thucydides, the Melian Dialogue: Bargaining under Asymmetric Power

**CONJECTURE (`melianDialogueConjecture`):** Reading the conference of *History* V.84–116
(Crawley 1874) between the Athenian envoys and the Melian commissioners as alternating-offers
bargaining (`Signalling.Games.Rubinstein`) in which the besieged commissioners discount the
future far more heavily than the envoys, backed by a square-law military contest
(`Anthro.Power.Lanchester`) that the Melians can win only with a large edge in fighting quality.
The players are persons: the envoys who speak for the generals Cleomedes and Tisias, and the
Melian commissioners who receive them.

## What the formal model proves

1. **Impatience moves the split to the stronger side
   (`envoys_share_rises_as_melians_grow_impatient`).** In the Rubinstein shares, the first
   proposer's share `(1 - δ₂)/(1 - δ₁δ₂)` strictly rises as the responder's discount factor
   `δ₂` falls. Under siege the commissioners' `δ₂` falls.
2. **At the limit the strong take everything (`strong_do_what_they_can`).** If the
   commissioners put no weight on the future (`δ₂ = 0`), every stationary profile gives the
   envoys the whole surplus: *"the strong do what they can and the weak suffer what they
   must"* (V.89).
3. **Hope needs a squared edge (`melian_hope_needs_squared_edge`,
   `no_victory_without_squared_edge`).** Against an attacking force `k` times larger, the
   defenders' square-law winning condition holds iff their per-fighter effectiveness exceeds
   `k²` times the attackers'; without it they cannot eliminate the attackers while surviving.
   The envoys' *"your strongest arguments depend upon hope and the future, and your actual
   resources are too scanty"* (V.111) is this condition stated in prose.

## Where the formal reading stops

The Rubinstein model divides a fixed surplus between two patient bargainers who will agree;
the Melians refuse, and the siege ends in massacre and enslavement (V.116). The model has no
room for the commissioners' appeal to *"what is fair and right"*, for the gods, or for the
dialogue's place in Thucydides' account of Athenian overreach before Sicily. The Spartan
alliance the commissioners invoke (*"bound, if only for very shame, to come to the aid of their
kindred"*, V.104) is read through the outside-option principle as a NAMED PREMISE not proved
here: an outside option changes the split only if its value exceeds what the inside bargain
would give, so a promised ally who, in the envoys' words, judges *"what is expedient just"*
adds nothing to the Melian position.
-/

namespace FortyTwo.Literature.MelianDialogue

noncomputable section

open FortyTwo.Primitives
open Unification.Signalling.GameTheory.Rubinstein
open Unification.Anthro.Power

/-- Epistemic tag: identifying the Melian conference with Rubinstein bargaining and Lanchester's
square law is a conjecture. -/
def melianDialogueConjecture : ClaimStatus := .conjecture

/-- **The envoys' share rises as the commissioners grow impatient:** for `0 ≤ δ₁ < 1` and
`0 ≤ δ₂ < δ₂' < 1`, `share₁ δ₁ δ₂' < share₁ δ₁ δ₂`. -/
theorem envoys_share_rises_as_melians_grow_impatient {δ₁ δ₂ δ₂' : ℝ} (h1 : 0 ≤ δ₁) (h1' : δ₁ < 1)
    (h2 : 0 ≤ δ₂) (h22 : δ₂ < δ₂') (h2' : δ₂' < 1) :
    share₁ δ₁ δ₂' < share₁ δ₁ δ₂ := by
  have hD : 0 < 1 - δ₁ * δ₂ := one_sub_mul_pos h1 h1' h2 (by linarith)
  have hD' : 0 < 1 - δ₁ * δ₂' := one_sub_mul_pos h1 h1' (by linarith) h2'
  unfold share₁
  rw [div_lt_div_iff₀ hD' hD]
  nlinarith

/-- **The strong do what they can:** if the commissioners put no weight on the future
(`δ₂ = 0`), every profile meeting the stationary conditions gives the envoys the whole
surplus and the commissioners nothing as responders (`isStationaryEq_iff`). -/
theorem strong_do_what_they_can {δ₁ : ℝ} (h1 : 0 ≤ δ₁) (h1' : δ₁ < 1) (s : Stationary)
    (hs : IsStationaryEq δ₁ 0 s) : s.x₁ = 1 ∧ s.r₂ = 0 := by
  obtain ⟨hx1, -, -, hr2⟩ := (isStationaryEq_iff h1 h1' le_rfl one_pos s).mp hs
  refine ⟨?_, ?_⟩
  · rw [hx1]; unfold share₁; simp
  · rw [hr2]; simp

/-- **Hope needs a squared edge:** against an attacking force `k` times the defenders' size
(`y₀ = k·x₀`), the defenders' square-law winning condition `b·y₀² < a·x₀²` holds iff
`k²·b < a` (`square_law_size_vs_quality`). -/
theorem melian_hope_needs_squared_edge {a b k x₀ : ℝ} (hx₀ : x₀ ≠ 0) :
    b * (k * x₀) ^ 2 < a * x₀ ^ 2 ↔ k ^ 2 * b < a :=
  square_law_size_vs_quality hx₀

/-- **No victory without the edge:** under the square law, if the defenders' effectiveness is
at most `k²` times the attackers' against a force `k` times larger, there is no time at which
the attackers are eliminated while defenders remain (`square_law_winner_converse`). -/
theorem no_victory_without_squared_edge {a b k : ℝ} {x y : ℝ → ℝ} (ha : 0 < a)
    (hx : ∀ t, HasDerivAt x (-b * y t) t) (hy : ∀ t, HasDerivAt y (-a * x t) t)
    (hsize : y 0 = k * x 0) (hx0 : x 0 ≠ 0) (hedge : a ≤ k ^ 2 * b) :
    ¬ ∃ T, y T = 0 ∧ 0 < x T := by
  rintro ⟨T, hyT, hxT⟩
  have hwin := square_law_winner_converse ha hx hy hyT hxT
  rw [hsize] at hwin
  have := (melian_hope_needs_squared_edge (a := a) (b := b) hx0).mp hwin
  linarith

/-- **V.89 and V.111 in one statement:** with no weight on the future the commissioners get
nothing at the table, and without a `k²` edge in quality they cannot win in the field. -/
theorem melian_position {δ₁ : ℝ} (h1 : 0 ≤ δ₁) (h1' : δ₁ < 1) (s : Stationary)
    (hs : IsStationaryEq δ₁ 0 s) {a b k : ℝ} {x y : ℝ → ℝ} (ha : 0 < a)
    (hx : ∀ t, HasDerivAt x (-b * y t) t) (hy : ∀ t, HasDerivAt y (-a * x t) t)
    (hsize : y 0 = k * x 0) (hx0 : x 0 ≠ 0) (hedge : a ≤ k ^ 2 * b) :
    s.x₁ = 1 ∧ ¬ ∃ T, y T = 0 ∧ 0 < x T :=
  ⟨(strong_do_what_they_can h1 h1' s hs).1, no_victory_without_squared_edge ha hx hy hsize hx0 hedge⟩

end

end FortyTwo.Literature.MelianDialogue
