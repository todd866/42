/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Tactic

/-!
# Commitment problems: preventive war under shifting power

After Fearon (1995) [verify] and R. Powell (2006), "War as a Commitment Problem", *International
Organization* 60(1) [verify]; stylised. Two leaders (persons) divide a good of size `1` each
period, discount factor `δ ∈ [0, 1)`.

Model (DEFINITION).
* Today leader 1 wins a war with probability `p`; from tomorrow on, with probability `p' ≤ p`
  (leader 1 is declining, leader 2 rising), `0 ≤ p' ≤ p ≤ 1`.
* A war fought today settles the division for good: per-period payoffs `p - c₁` and
  `1 - p - c₂`, so values `(p - c₁)/(1 - δ)` and `(1 - p - c₂)/(1 - δ)`, costs `c₁, c₂ ≥ 0`.
* If they keep the peace today with split `x`, then from tomorrow the rising leader makes the
  offers and gives leader 1 exactly his war value at the new balance, `p' - c₁` per period
  (NAMED PREMISE: the stronger side holds the bargaining power after the shift; leader 2 keeps
  `1 - p' + c₁`). This is all leader 2 can credibly promise.

Results.
* `peace_iff` (PROVED): some split `x ∈ [0, 1]` today keeps both at least as well off as war iff
  `δ(p - p') ≤ (1 - δ)(1 - p + c₁)`.
* `preventive_war_iff` (PROVED): war is strictly better for the declining leader than the most
  the rising leader can offer (the whole good today, his war value afterwards) iff
  `δ(p - p') > (1 - δ)(1 - p + c₁)`. This is the exact preventive-war condition of this model.
* `no_shift_no_war` (PROVED): with no shift (`p' = p ≤ 1`), `c₁ ≥ 0` and `δ < 1`, the inequality
  in `peace_iff` holds (so, under that theorem's hypotheses, peace is possible).

Divergence from the requested form `p - p' > (c₁ + c₂)(1 - δ)/δ`: in this model `c₂` does not
appear. The constraint that binds is that the rising leader cannot transfer more than the whole
good today; leader 2's own participation never binds (it would require `c₁ + c₂ < 0`).
Reading (THESIS): a declining leader fights not for what is at stake today but against promises
about tomorrow that cannot be enforced.
-/

namespace FortyTwo.Law.War.Commitment

/-- **DEFINITION. Peace with split `x` today is weakly preferred to war by both.** -/
def PeaceWith (p p' c₁ c₂ δ x : ℝ) : Prop :=
  (p - c₁) / (1 - δ) ≤ x + δ * (p' - c₁) / (1 - δ) ∧
    (1 - p - c₂) / (1 - δ) ≤ (1 - x) + δ * (1 - p' + c₁) / (1 - δ)

/-- **ILLUSTRATION (algebra).** `PeaceWith` cleared of the factor `1/(1 - δ)`. -/
lemma peaceWith_iff {p p' c₁ c₂ δ x : ℝ} (hδ1 : δ < 1) :
    PeaceWith p p' c₁ c₂ δ x ↔
      (p - c₁) - δ * (p' - c₁) ≤ (1 - δ) * x ∧
        (1 - p - c₂) - δ * (1 - p' + c₁) ≤ (1 - δ) * (1 - x) := by
  have h1 : 0 < 1 - δ := by linarith
  unfold PeaceWith
  have e1 : x + δ * (p' - c₁) / (1 - δ) = ((1 - δ) * x + δ * (p' - c₁)) / (1 - δ) := by
    field_simp
  have e2 : (1 - x) + δ * (1 - p' + c₁) / (1 - δ) =
      ((1 - δ) * (1 - x) + δ * (1 - p' + c₁)) / (1 - δ) := by field_simp
  rw [e1, e2, div_le_div_iff_of_pos_right h1, div_le_div_iff_of_pos_right h1]
  constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith

/-- **PROVED. When peace is possible.** With `0 ≤ p' ≤ p`, `c₁, c₂ ≥ 0`, `0 ≤ δ < 1`: a split
`x ∈ [0, 1]` both weakly prefer to war exists iff `δ(p - p') ≤ (1 - δ)(1 - p + c₁)`. -/
theorem peace_iff {p p' c₁ c₂ δ : ℝ} (hp' : 0 ≤ p') (hpp : p' ≤ p) (hc₁ : 0 ≤ c₁)
    (hc₂ : 0 ≤ c₂) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    (∃ x, 0 ≤ x ∧ x ≤ 1 ∧ PeaceWith p p' c₁ c₂ δ x) ↔
      δ * (p - p') ≤ (1 - δ) * (1 - p + c₁) := by
  have h1 : 0 < 1 - δ := by linarith
  constructor
  · rintro ⟨x, _, hx1, hx⟩
    rw [peaceWith_iff hδ1] at hx
    have : (1 - δ) * x ≤ 1 - δ := by nlinarith
    nlinarith [hx.1]
  · intro h
    set N := (p - c₁) - δ * (p' - c₁) with hN
    rcases le_total N 0 with hN0 | hN0
    · refine ⟨0, le_rfl, zero_le_one, ?_⟩
      rw [peaceWith_iff hδ1]
      constructor
      · rw [hN] at hN0; linarith
      · have : δ * p' ≤ p := le_trans (mul_le_of_le_one_left hp' hδ1.le) hpp
        nlinarith
    · refine ⟨N / (1 - δ), div_nonneg hN0 h1.le, ?_, ?_⟩
      · rw [div_le_one h1]; nlinarith
      · rw [peaceWith_iff hδ1, mul_div_cancel₀ _ h1.ne']
        refine ⟨le_rfl, ?_⟩
        rw [mul_sub, mul_one, mul_div_cancel₀ _ h1.ne']
        nlinarith

/-- **PROVED. The preventive-war condition.** War today is worth strictly more to the declining
leader than the most the rising leader can offer (the whole good today and his war value at `p'`
afterwards) iff `δ(p - p') > (1 - δ)(1 - p + c₁)`. -/
theorem preventive_war_iff {p p' c₁ δ : ℝ} (hδ1 : δ < 1) :
    1 + δ * (p' - c₁) / (1 - δ) < (p - c₁) / (1 - δ) ↔
      (1 - δ) * (1 - p + c₁) < δ * (p - p') := by
  have h1 : 0 < 1 - δ := by linarith
  have e : 1 + δ * (p' - c₁) / (1 - δ) = ((1 - δ) + δ * (p' - c₁)) / (1 - δ) := by field_simp
  rw [e, div_lt_div_iff_of_pos_right h1]
  constructor <;> intro h <;> nlinarith

/-- **PROVED. No shift, no preventive war.** With `p' = p ≤ 1`, `c₁ ≥ 0` and `δ < 1`, the
inequality in `peace_iff` holds. -/
theorem no_shift_no_war {p c₁ δ : ℝ} (hp1 : p ≤ 1) (hc₁ : 0 ≤ c₁) (hδ1 : δ < 1) :
    δ * (p - p) ≤ (1 - δ) * (1 - p + c₁) := by
  rw [sub_self, mul_zero]
  exact mul_nonneg (by linarith) (by linarith)

end FortyTwo.Law.War.Commitment
