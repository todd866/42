/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import FortyTwo.Primitives
import Signalling.Games.Rubinstein
import Anthro.Power.Lanchester

/-!
# Thucydides, the Melian Dialogue: Bargaining under Asymmetric Power

**THESIS (`melianDialogueConjecture`, tagged `ClaimStatus.conjecture`):** the reading below is a thesis; each cited theorem is PROVED or BRIDGE only in the model it states, as labelled. Reading the conference of *History* V.84–116
(Crawley 1874) between the Athenian envoys and the Melian commissioners as alternating-offers
bargaining (`Signalling.Games.Rubinstein`) in which the besieged commissioners discount the
future far more heavily than the envoys, backed by a square-law military contest
(`Anthro.Power.Lanchester`) that the Melians can win only with a large edge in fighting quality.
The players are persons: the envoys who speak for the generals Cleomedes and Tisias, and the
Melian commissioners who receive them.

## What the formal model proves

1. **Impatience moves the split to the first proposer
   (`first_proposer_share_rises_with_responder_impatience`).** PROVED (cf. `share₁`): the first
   proposer's share `(1 - δ₂)/(1 - δ₁δ₂)` strictly rises as the responder's discount factor
   `δ₂` falls. That under siege the commissioners' `δ₂` falls, and that the envoys are the first
   proposer, is THESIS.
2. **At the limit the first proposer takes everything (`strong_do_what_they_can`).** PROVED
   (cf. `isStationaryEq_iff`): if the responder puts no weight on the future (`δ₂ = 0`), every
   stationary equilibrium gives the first proposer the whole surplus. Reading this as the
   envoys' position: *"the strong do what they can and the weak suffer what they
   must"* (V.89).
3. **Hope needs a squared edge (`square_law_win_iff_squared_edge`,
   `no_elimination_without_squared_edge`).** PROVED (cf. `square_law_size_vs_quality`,
   `square_law_winner_converse`): against an attacking force `k` times larger, the first
   inequality `b·(k·x₀)² < a·x₀²` (the defenders' square-law winning condition) holds iff
   `k²·b < a`; and if `a ≤ k²·b` there is no time at which the attackers are eliminated while
   defenders remain. Reading `a` and `b` as the Melians' and Athenians' effectiveness is THESIS.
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

/-- PROVED. **The first proposer's share rises as the responder grows impatient:** for
`0 ≤ δ₁ < 1` and `0 ≤ δ₂ < δ₂' < 1`, `share₁ δ₁ δ₂' < share₁ δ₁ δ₂`. -/
theorem first_proposer_share_rises_with_responder_impatience {δ₁ δ₂ δ₂' : ℝ} (h1 : 0 ≤ δ₁) (h1' : δ₁ < 1)
    (h2 : 0 ≤ δ₂) (h22 : δ₂ < δ₂') (h2' : δ₂' < 1) :
    share₁ δ₁ δ₂' < share₁ δ₁ δ₂ := by
  have hD : 0 < 1 - δ₁ * δ₂ := one_sub_mul_pos h1 h1' h2 (by linarith)
  have hD' : 0 < 1 - δ₁ * δ₂' := one_sub_mul_pos h1 h1' (by linarith) h2'
  unfold share₁
  rw [div_lt_div_iff₀ hD' hD]
  nlinarith

/-- PROVED (cf. `isStationaryEq_iff`). If the responder puts no weight on the future
(`δ₂ = 0`), every stationary equilibrium (`IsStationaryEq`) gives the first proposer the whole
surplus and the responder nothing as responder. -/
theorem strong_do_what_they_can {δ₁ : ℝ} (h1 : 0 ≤ δ₁) (h1' : δ₁ < 1) (s : Stationary)
    (hs : IsStationaryEq δ₁ 0 s) : s.x₁ = 1 ∧ s.r₂ = 0 := by
  obtain ⟨hx1, -, -, hr2⟩ := (isStationaryEq_iff h1 h1' le_rfl one_pos s).mp hs
  refine ⟨?_, ?_⟩
  · rw [hx1]; unfold share₁; simp
  · rw [hr2]; simp

/-- PROVED (cf. `square_law_size_vs_quality`). Against an attacking force `k` times the
defenders' size (`y₀ = k·x₀`), `b·y₀² < a·x₀²` holds iff `k²·b < a`. -/
theorem square_law_win_iff_squared_edge {a b k x₀ : ℝ} (hx₀ : x₀ ≠ 0) :
    b * (k * x₀) ^ 2 < a * x₀ ^ 2 ↔ k ^ 2 * b < a :=
  square_law_size_vs_quality hx₀

/-- PROVED (cf. `square_law_winner_converse`). Under the square law, if `a ≤ k²·b` against a
force `k` times larger, there is no time at which the attackers are eliminated while defenders
remain. -/
theorem no_elimination_without_squared_edge {a b k : ℝ} {x y : ℝ → ℝ} (ha : 0 < a)
    (hx : ∀ t, HasDerivAt x (-b * y t) t) (hy : ∀ t, HasDerivAt y (-a * x t) t)
    (hsize : y 0 = k * x 0) (hx0 : x 0 ≠ 0) (hedge : a ≤ k ^ 2 * b) :
    ¬ ∃ T, y T = 0 ∧ 0 < x T := by
  rintro ⟨T, hyT, hxT⟩
  have hwin := square_law_winner_converse ha hx hy hyT hxT
  rw [hsize] at hwin
  have := (square_law_win_iff_squared_edge (a := a) (b := b) hx0).mp hwin
  linarith

/-- PROVED (combines the two results above). With `δ₂ = 0` every stationary equilibrium gives
the first proposer the whole surplus, and with `a ≤ k²·b` the attackers are never eliminated
while defenders remain. Reading these as V.89 and V.111 is THESIS. -/
theorem zero_weight_split_and_square_law_edge {δ₁ : ℝ} (h1 : 0 ≤ δ₁) (h1' : δ₁ < 1) (s : Stationary)
    (hs : IsStationaryEq δ₁ 0 s) {a b k : ℝ} {x y : ℝ → ℝ} (ha : 0 < a)
    (hx : ∀ t, HasDerivAt x (-b * y t) t) (hy : ∀ t, HasDerivAt y (-a * x t) t)
    (hsize : y 0 = k * x 0) (hx0 : x 0 ≠ 0) (hedge : a ≤ k ^ 2 * b) :
    s.x₁ = 1 ∧ ¬ ∃ T, y T = 0 ∧ 0 < x T :=
  ⟨(strong_do_what_they_can h1 h1' s hs).1, no_elimination_without_squared_edge ha hx hy hsize hx0 hedge⟩

end

end FortyTwo.Literature.MelianDialogue
