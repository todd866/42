/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Tactic

/-!
# War is inefficient: the bargaining range, and indivisibility

After J. D. Fearon (1995), "Rationalist Explanations for War", *International Organization*
49(3), 379–414 [verify]. Two leaders (persons) dispute a good of size `1`. A split gives leader 1
the share `x ∈ [0, 1]` and leader 2 the share `1 - x`. If they fight, leader 1 wins with
probability `p ∈ [0, 1]`; the expected war payoffs are `p - c₁` and `1 - p - c₂` with costs
`c₁, c₂ ≥ 0` borne by each side (DEFINITION). Both are risk-neutral (NAMED PREMISE).

* `PeaceIn` (DEFINITION), `peace_iff` (DEFINITION, unfolding): both weakly prefer the split `x` to
  war iff `p - c₁ ≤ x ≤ p + c₂`.
* `bargaining_range_nonempty` (PROVED, cf. Fearon 1995; the risk-neutral, linear case of his
  result): with `p ∈ [0, 1]` and positive costs there is a split in `[0, 1]` that both leaders
  strictly prefer to war.

## Indivisibility

If the good can only go whole to one side (`x ∈ {0, 1}`):

* `indivisible_empty_iff` (PROVED): with `p ∈ [0, 1]` and `c₁, c₂ ≥ 0`, no allocation is weakly
  preferred to war by both iff `c₁ < p < 1 - c₂`; `indivisible_can_fail` (PROVED): this happens with positive costs (for
  example `p = 1/2`, `c₁ = c₂ = 1/10`).
* `lottery_restores` (PROVED): a lottery that gives the good to leader 1 with probability `p` is
  strictly preferred to war by both whenever costs are positive.
* `side_payment_restores` (PROVED): giving the good to leader 1 against a payment of `1 - p` to
  leader 2 does the same.

Reading (THESIS): "indivisibility" as a cause of war is a failure of lotteries and side payments,
not a property of the good.
-/

namespace FortyTwo.Law.War.Bargaining

/-- **DEFINITION. Both leaders weakly prefer the split `x` to war.** -/
def PeaceIn (p c₁ c₂ x : ℝ) : Prop := p - c₁ ≤ x ∧ 1 - p - c₂ ≤ 1 - x

/-- **DEFINITION (unfolding). The bargaining range** is `[p - c₁, p + c₂]`. -/
theorem peace_iff {p c₁ c₂ x : ℝ} : PeaceIn p c₁ c₂ x ↔ p - c₁ ≤ x ∧ x ≤ p + c₂ := by
  unfold PeaceIn; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩

/-- **PROVED, cf. Fearon 1995 (the risk-neutral, linear case). A split both strictly prefer to war
exists.** With
`p ∈ [0, 1]` and `c₁, c₂ > 0`, the split `x = p` lies in `[0, 1]` and gives each leader strictly
more than their expected war payoff. -/
theorem bargaining_range_nonempty {p c₁ c₂ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hc₁ : 0 < c₁)
    (hc₂ : 0 < c₂) : ∃ x, 0 ≤ x ∧ x ≤ 1 ∧ p - c₁ < x ∧ 1 - p - c₂ < 1 - x :=
  ⟨p, hp0, hp1, by linarith, by linarith⟩

/-- **PROVED. With an indivisible good, the range is empty iff `c₁ < p < 1 - c₂`** (for
`p ∈ [0, 1]`, `c₁, c₂ ≥ 0`). -/
theorem indivisible_empty_iff {p c₁ c₂ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hc₁ : 0 ≤ c₁)
    (hc₂ : 0 ≤ c₂) :
    (¬ PeaceIn p c₁ c₂ 0 ∧ ¬ PeaceIn p c₁ c₂ 1) ↔ c₁ < p ∧ p < 1 - c₂ := by
  simp only [PeaceIn, not_and_or, not_le]
  constructor
  · rintro ⟨h0 | h0, h1 | h1⟩ <;> constructor <;> linarith
  · rintro ⟨h1, h2⟩; exact ⟨Or.inl (by linarith), Or.inr (by linarith)⟩

/-- **PROVED. Indivisibility can rule out peace with positive costs**: `p = 1/2`,
`c₁ = c₂ = 1/10`. -/
theorem indivisible_can_fail :
    ¬ PeaceIn (1 / 2) (1 / 10) (1 / 10) 0 ∧ ¬ PeaceIn (1 / 2) (1 / 10) (1 / 10) 1 :=
  (indivisible_empty_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mpr
    ⟨by norm_num, by norm_num⟩

/-- **PROVED. A lottery restores the range.** Giving the whole good to leader 1 with probability
`p` (and to leader 2 otherwise) has expected values `p` and `1 - p`, strictly above the war
payoffs when costs are positive. -/
theorem lottery_restores {p c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    p - c₁ < p * 1 + (1 - p) * 0 ∧ 1 - p - c₂ < p * 0 + (1 - p) * 1 := by
  constructor <;> linarith

/-- **PROVED. A side payment restores the range.** Leader 1 takes the good and pays `t = 1 - p`
to leader 2: payoffs `1 - t = p` and `t = 1 - p`, strictly above war with positive costs. -/
theorem side_payment_restores {p c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    p - c₁ < 1 - (1 - p) ∧ 1 - p - c₂ < 1 - p := by
  constructor <;> linarith

end FortyTwo.Law.War.Bargaining
