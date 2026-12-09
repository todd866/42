/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Tactic

/-!
# Calculated ambiguity against clear red lines

A stated deterrence model with uncertain resolve, after discussions of ambiguity in statecraft
(e.g. H. Kissinger, *Diplomacy*, 1994 [verify]); the model is not his. A challenger and a
defender, each a person.

Model (DEFINITION).
* *Clear red line.* Below the line the challenger can take `h > 0` unopposed (the defender has
  said where it will not act). Crossing the line takes a further `g > 0`; the defender then
  responds with probability `ρ`, costing the challenger `k > 0`. The challenger's best value is
  `h + max(0, (1 - ρ)g - ρk)`.
* *Ambiguity.* No safe zone: any move, taking `h + g`, draws a response with probability `σ`. The
  challenger's best value is `max(0, (1 - σ)(h + g) - σk)`.

Deterrence is better when the challenger's best value is lower.

* `ambiguity_better_iff` (PROVED): if the red line deters crossing (`(1 - ρ)g ≤ ρk`), ambiguity
  deters better iff `g < σ(g + h + k)`, i.e. iff the response probability under ambiguity exceeds
  `g/(g + h + k)`.
* `clarity_better_low_sigma` (PROVED): if `σ ≤ g/(g + h + k)`, the clear line deters at least as
  well.

Reading (THESIS): ambiguity trades the certain loss of everything below a clear line for a
weaker but wider threat; it pays when the defender's response, though uncertain, is likely enough.
-/

namespace FortyTwo.Law.War.Ambiguity

/-- **DEFINITION. The challenger's value under a clear line.** -/
noncomputable def clearValue (h g k ρ : ℝ) : ℝ := h + max 0 ((1 - ρ) * g - ρ * k)

/-- **DEFINITION. The challenger's value under ambiguity.** -/
noncomputable def ambiguousValue (h g k σ : ℝ) : ℝ := max 0 ((1 - σ) * (h + g) - σ * k)

/-- **PROVED. When ambiguity deters better.** With `h > 0` and a line that deters crossing
(`(1 - ρ)g ≤ ρk`): the challenger's value under ambiguity is strictly lower iff
`g < σ(g + h + k)`. -/
theorem ambiguity_better_iff {h g k ρ σ : ℝ} (hh : 0 < h) (hdet : (1 - ρ) * g ≤ ρ * k) :
    ambiguousValue h g k σ < clearValue h g k ρ ↔ g < σ * (g + h + k) := by
  unfold ambiguousValue clearValue
  have hc : max 0 ((1 - ρ) * g - ρ * k) = 0 := max_eq_left (by linarith)
  rw [hc, add_zero, max_lt_iff]
  constructor
  · rintro ⟨_, h2⟩; nlinarith
  · intro h2; exact ⟨hh, by nlinarith⟩

/-- **PROVED. A low response probability favours clarity.** -/
theorem clarity_better_low_sigma {h g k ρ σ : ℝ} (hh : 0 < h) (hdet : (1 - ρ) * g ≤ ρ * k)
    (hσ : σ * (g + h + k) ≤ g) :
    clearValue h g k ρ ≤ ambiguousValue h g k σ := by
  rw [← not_lt, ambiguity_better_iff hh hdet, not_lt]; exact hσ

end FortyTwo.Law.War.Ambiguity
