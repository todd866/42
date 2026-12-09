/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Tactic

/-!
# Linkage: bundling issues widens the bargaining range

A stylised version of linkage as discussed in H. Kissinger, *Diplomacy* (1994) [verify]; the
model is not his. Two leaders (persons) negotiate over two issues.

## Gains form

A deal gives leader `s ∈ {1, 2}` the gain `u s k` on issue `k ∈ {1, 2}` relative to the status quo
(any sign). Taken *issue by issue*, each issue's part of the deal must be accepted by both;
taken as a *bundle*, each leader accepts iff the total gain is nonnegative (DEFINITION).

* `issuewise_imp_bundle` (PROVED): every deal acceptable issue by issue is acceptable as a bundle.
* `bundle_only_iff` (DEFINITION, unfolding): a deal is acceptable as a bundle but not issue by
  issue iff both totals are nonnegative and some single-issue gain is negative.

## Valuation form

Each issue is a good of size `1`, held half-and-half in the status quo. Leader 1 values issue `A`
at `a₁` and issue `B` at `b₁` (per whole unit), leader 2 at `a₂` and `b₂`, all `≥ 0`. The linked
deal gives issue `A` wholly to leader 1 and issue `B` wholly to leader 2.

* `linked_deal_iff` (PROVED): the linked deal is accepted as a bundle iff `b₁ ≤ a₁` and
  `a₂ ≤ b₂`: each side cares at least as much about the issue it gains.
* `linked_deal_fails_issuewise` (PROVED): issue by issue it fails whenever `b₁ > 0` or `a₂ > 0`.
-/

namespace FortyTwo.Law.War.Linkage

/-- **DEFINITION. Issue-by-issue acceptance.** -/
def Issuewise (u₁₁ u₁₂ u₂₁ u₂₂ : ℝ) : Prop := 0 ≤ u₁₁ ∧ 0 ≤ u₂₁ ∧ 0 ≤ u₁₂ ∧ 0 ≤ u₂₂

/-- **DEFINITION. Bundle acceptance.** -/
def Bundle (u₁₁ u₁₂ u₂₁ u₂₂ : ℝ) : Prop := 0 ≤ u₁₁ + u₁₂ ∧ 0 ≤ u₂₁ + u₂₂

/-- **PROVED. Bundling never shrinks the range.** -/
theorem issuewise_imp_bundle {u₁₁ u₁₂ u₂₁ u₂₂ : ℝ} (h : Issuewise u₁₁ u₁₂ u₂₁ u₂₂) :
    Bundle u₁₁ u₁₂ u₂₁ u₂₂ := by
  obtain ⟨a, b, c, d⟩ := h; exact ⟨by linarith, by linarith⟩

/-- **DEFINITION (unfolding). Deals that only the bundle admits.** -/
theorem bundle_only_iff {u₁₁ u₁₂ u₂₁ u₂₂ : ℝ} :
    (Bundle u₁₁ u₁₂ u₂₁ u₂₂ ∧ ¬ Issuewise u₁₁ u₁₂ u₂₁ u₂₂) ↔
      Bundle u₁₁ u₁₂ u₂₁ u₂₂ ∧ (u₁₁ < 0 ∨ u₂₁ < 0 ∨ u₁₂ < 0 ∨ u₂₂ < 0) := by
  unfold Issuewise
  simp only [not_and_or, not_le]

/-- **PROVED. The linked deal is accepted as a bundle iff each side values the issue it gains at
least as much as the issue it gives up.** Gains: leader 1 gets `a₁/2` on `A` and loses `b₁/2` on `B`; leader 2 loses `a₂/2` on `A`
and gets `b₂/2` on `B`. -/
theorem linked_deal_iff {a₁ b₁ a₂ b₂ : ℝ} :
    Bundle (a₁ / 2) (-(b₁ / 2)) (-(a₂ / 2)) (b₂ / 2) ↔ b₁ ≤ a₁ ∧ a₂ ≤ b₂ := by
  unfold Bundle
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- **PROVED. Issue by issue the linked deal fails** when leader 1 values `B` or leader 2 values
`A` at all. -/
theorem linked_deal_fails_issuewise {a₁ b₁ a₂ b₂ : ℝ} (h : 0 < b₁ ∨ 0 < a₂) :
    ¬ Issuewise (a₁ / 2) (-(b₁ / 2)) (-(a₂ / 2)) (b₂ / 2) := by
  unfold Issuewise
  rintro ⟨_, h2, h3, _⟩
  rcases h with h | h <;> linarith

end FortyTwo.Law.War.Linkage
