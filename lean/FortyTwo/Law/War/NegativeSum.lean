/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Tactic

/-!
# War is a negative-sum game

The anchor for the war modules. Two leaders (persons) dispute a good of value `1`. Any division
gives them shares summing to `1`. Fighting gives leader 1 the good with probability `p`, costs the
leaders `c₁, c₂ ≥ 0`, and destroys value `d₁, d₂ ≥ 0` that would otherwise have gone to each side
(DEFINITION): expected war payoffs `w₁ = p - c₁ - d₁` and `w₂ = 1 - p - c₂ - d₂`.

* `war_total` (PROVED): the total under fighting is `1 - (c₁ + c₂) - (d₁ + d₂)`.
* `negative_sum` (PROVED): if `c₁ + c₂ + d₁ + d₂ > 0`, fighting totals strictly less than any
  division.
* `range_of_negative_sum` (PROVED): whenever the war payoffs total less than the good and each
  is below `1`, some division in `[0, 1]` gives *each* leader strictly more than war. This is the
  bargaining range; Fearon's result (`Bargaining.bargaining_range_nonempty`) is the case
  `d₁ = d₂ = 0`, `c₁, c₂ > 0` (`fearon_from_negative_sum`).

Hence the question of the other war modules: why do rational persons play a negative-sum game?
Three answers are formalised: private information with incentives to misrepresent
(`PrivateInfo`), commitment problems under shifting power (`Commitment`), and indivisibility,
which is a failure of lotteries and side payments (`Bargaining`).
-/

namespace FortyTwo.Law.War.NegativeSum

/-- **PROVED. The total under fighting.** -/
theorem war_total (p c₁ c₂ d₁ d₂ : ℝ) :
    (p - c₁ - d₁) + (1 - p - c₂ - d₂) = 1 - (c₁ + c₂) - (d₁ + d₂) := by ring

/-- **PROVED. War is negative-sum.** If fighting costs or destroys anything, the war payoffs
total strictly less than the shares of any division `x, 1 - x`. -/
theorem negative_sum {p c₁ c₂ d₁ d₂ : ℝ} (h : 0 < c₁ + c₂ + d₁ + d₂) (x : ℝ) :
    (p - c₁ - d₁) + (1 - p - c₂ - d₂) < x + (1 - x) := by linarith

/-- **PROVED. A negative-sum war leaves a bargaining range.** If `w₁ + w₂ < 1`, `w₁ < 1` and
`w₂ < 1`, there is `x ∈ [0, 1]` with `w₁ < x` and `w₂ < 1 - x`. -/
theorem range_of_negative_sum {w₁ w₂ : ℝ} (h : w₁ + w₂ < 1) (h₁ : w₁ < 1) (h₂ : w₂ < 1) :
    ∃ x, 0 ≤ x ∧ x ≤ 1 ∧ w₁ < x ∧ w₂ < 1 - x := by
  set a := max w₁ 0
  set b := min (1 - w₂) 1
  have hab : a < b := by
    rcases le_total w₁ 0 with h0 | h0
    · rw [show a = 0 from max_eq_right h0]
      exact lt_min (by linarith) one_pos
    · rw [show a = w₁ from max_eq_left h0]
      exact lt_min (by linarith) h₁
  refine ⟨(a + b) / 2, ?_, ?_, ?_, ?_⟩
  · have : 0 ≤ a := le_max_right _ _
    linarith
  · have : b ≤ 1 := min_le_right _ _
    linarith
  · have : w₁ ≤ a := le_max_left _ _
    linarith
  · have : b ≤ 1 - w₂ := min_le_left _ _
    linarith

/-- **PROVED. Fearon's bargaining range from the negative-sum theorem.** With `p ∈ [0, 1]`,
`c₁, c₂ > 0` and no destruction, a split in `[0, 1]` that both strictly prefer to war exists. -/
theorem fearon_from_negative_sum {p c₁ c₂ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hc₁ : 0 < c₁)
    (hc₂ : 0 < c₂) : ∃ x, 0 ≤ x ∧ x ≤ 1 ∧ p - c₁ < x ∧ 1 - p - c₂ < 1 - x :=
  range_of_negative_sum (by linarith) (by linarith) (by linarith)

/-- **PROVED. With destruction too.** With `p ∈ [0, 1]` and each side bearing some loss
(`c₁ + d₁ > 0`, `c₂ + d₂ > 0`), some split in `[0, 1]` beats war for both. (If one side bore no
loss and were certain to win, it could not be made strictly better off.) -/
theorem range_with_destruction {p c₁ c₂ d₁ d₂ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (h₁ : 0 < c₁ + d₁) (h₂ : 0 < c₂ + d₂) :
    ∃ x, 0 ≤ x ∧ x ≤ 1 ∧ p - c₁ - d₁ < x ∧ 1 - p - c₂ - d₂ < 1 - x :=
  range_of_negative_sum (by linarith) (by linarith) (by linarith)

end FortyTwo.Law.War.NegativeSum
