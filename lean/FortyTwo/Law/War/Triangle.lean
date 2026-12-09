/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Tactic

/-!
# Triangular diplomacy: the pivot's bargaining share

A stylised version of triangular diplomacy as discussed in H. Kissinger, *Diplomacy* (1994) and
*World Order* (2014) [verify]; the model is not his. Three powers, each led by a person: a pivot
`P` and two others `A` and `B`. The bargains are struck by their leaders; the letters label
payoffs.

Model (DEFINITION, stated here: an outside-option model). Each pair has a relationship worth
`r_PA`, `r_PB`, `r_AB ≥ 0` to each member of the pair. When `P` and `A` bargain over a joint
surplus `S`, each side's disagreement payoff is what it can get from the third power: `r_PB` for
the pivot, `r_AB` for `A`. They split by the Nash bargaining solution with those disagreement
payoffs (NAMED PREMISE).

* `nash_split` (PROVED): the pivot's share `y* = (S + r_PB - r_AB)/2` maximises the Nash product
  `(y - r_PB)(S - y - r_AB)`.
* `pivot_gains_iff` (PROVED): the pivot gets strictly more than half of `S` iff `r_AB < r_PB`.
* `pivot_both` (PROVED): if the pivot's relations with each of the others are better than their
  relation with each other (`r_AB < r_PA` and `r_AB < r_PB`), the pivot gets strictly more than
  half in its bargain with `A` and in its bargain with `B`.
* `pivot_edge` (PROVED): its edge over the equal split is exactly `(r_PB - r_AB)/2`.
-/

namespace FortyTwo.Law.War.Triangle

/-- **DEFINITION. The pivot's Nash share** against a partner, with outside options `oP`, `oX`. -/
noncomputable def share (S oP oX : ℝ) : ℝ := (S + oP - oX) / 2

/-- **PROVED. The Nash share maximises the Nash product.** -/
theorem nash_split (S oP oX y : ℝ) :
    (y - oP) * (S - y - oX) ≤ (share S oP oX - oP) * (S - share S oP oX - oX) := by
  unfold share; nlinarith [sq_nonneg (y - (S + oP - oX) / 2)]

/-- **PROVED. The pivot gains iff its outside option beats its partner's.** -/
theorem pivot_gains_iff {S rPB rAB : ℝ} : S / 2 < share S rPB rAB ↔ rAB < rPB := by
  unfold share; constructor <;> intro h <;> linarith

/-- **PROVED. The pivot's edge** over the equal split is `(r_PB - r_AB)/2`. -/
theorem pivot_edge (S rPB rAB : ℝ) : share S rPB rAB - S / 2 = (rPB - rAB) / 2 := by
  unfold share; ring

/-- **PROVED. A pivot better related to each than they are to each other gains in both
bargains.** Bargaining with `A` its outside option is `r_PB` against `A`'s `r_AB`; bargaining
with `B` its outside option is `r_PA` against `B`'s `r_AB`. -/
theorem pivot_both {S rPA rPB rAB : ℝ} (hA : rAB < rPA) (hB : rAB < rPB) :
    S / 2 < share S rPB rAB ∧ S / 2 < share S rPA rAB :=
  ⟨pivot_gains_iff.mpr hB, pivot_gains_iff.mpr hA⟩

end FortyTwo.Law.War.Triangle
