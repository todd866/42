/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Anthro.Legibility.Segmentary

/-!
# How many persons a feud draws in (segmentary lineages)

Reuses `Anthro/Legibility/Segmentary.lean`. When a person `x` kills or wounds a person `y`,
each person sides with `x` or with `y` according to the segment they share with that party, at
the level just below `x` and `y`'s closest shared ancestor (`j + 1` generations up). The persons
drawn into the feud are the two sides.

## Results

* `feud_participants_card`: in a uniform tree (`b` children per node) a feud between persons
  whose closest shared ancestor is `j + 1` generations up draws in exactly `2·b^j` persons.
* `feud_scale_strictMono`: for `b ≥ 2`, of two feuds of one person, the one with the more
  distant opponent draws in strictly more persons.
* `binary_feud_is_whole_segment`: with `b = 2` the feud draws in exactly the whole segment of the
  closest shared ancestor.
* `feud_leaves_bystanders`: with `b > 2` it draws in strictly fewer persons than that segment
  (`2·b^j < b^(j+1)`): the other branches under the shared ancestor stand aside.
-/

namespace Unification.Anthro.Honour.FeudScale

open Finset Unification.Anthro.Legibility.Segmentary

variable {D b : ℕ}

/-- The persons drawn into a feud between `x` and `y` split at level `j`. -/
def participants (D b j : ℕ) (x y : Fin D → Fin b) : Finset (Fin D → Fin b) :=
  group (uniform D b) j x ∪ group (uniform D b) j y

/-- **Feud size: exactly `2·b^j` persons.** -/
theorem feud_participants_card {j : ℕ} (hj : j + 1 ≤ D) {x y : Fin D → Fin b}
    (hsplit : (uniform D b).anc j x ≠ (uniform D b).anc j y)
    (hjoin : (uniform D b).anc (j + 1) x = (uniform D b).anc (j + 1) y) :
    #(participants D b j x y) = 2 * b ^ j :=
  (uniform_quarrel hj hsplit hjoin).2.2

/-- **Feud size grows with genealogical distance**: if `x`'s closest shared ancestor with `y`
is `j+1` generations up and with `z` is `j'+1` generations up, `j < j'`, `b ≥ 2`, then a feud
between `x` and `z` draws in strictly more persons than one between `x` and `y`. -/
theorem feud_scale_strictMono (hb : 2 ≤ b) {j j' : ℕ} (hjj : j < j') (hj' : j' + 1 ≤ D)
    {x y z : Fin D → Fin b}
    (hy : (uniform D b).anc j x ≠ (uniform D b).anc j y)
    (hy' : (uniform D b).anc (j + 1) x = (uniform D b).anc (j + 1) y)
    (hz : (uniform D b).anc j' x ≠ (uniform D b).anc j' z)
    (hz' : (uniform D b).anc (j' + 1) x = (uniform D b).anc (j' + 1) z) :
    #(participants D b j x y) < #(participants D b j' x z) := by
  rw [feud_participants_card (by omega) hy hy', feud_participants_card hj' hz hz']
  exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right (by omega) hjj) (by norm_num)

/-- **With two branches per node, the feud draws in the whole shared segment.** -/
theorem binary_feud_is_whole_segment {j : ℕ} (hj : j + 1 ≤ D) {x y : Fin D → Fin 2}
    (hsplit : (uniform D 2).anc j x ≠ (uniform D 2).anc j y)
    (hjoin : (uniform D 2).anc (j + 1) x = (uniform D 2).anc (j + 1) y) :
    participants D 2 j x y = group (uniform D 2) (j + 1) x := by
  apply eq_of_subset_of_card_le (sides_subset (uniform D 2) hjoin)
  have h := feud_participants_card hj hsplit hjoin
  unfold participants at h
  rw [h, card_uniform_group hj x, pow_succ]
  omega

/-- **With more than two branches, bystander branches stay out.** -/
theorem feud_leaves_bystanders (hb : 2 < b) {j : ℕ} (hj : j + 1 ≤ D) {x y : Fin D → Fin b}
    (hsplit : (uniform D b).anc j x ≠ (uniform D b).anc j y)
    (hjoin : (uniform D b).anc (j + 1) x = (uniform D b).anc (j + 1) y) :
    #(participants D b j x y) < #(group (uniform D b) (j + 1) x) := by
  rw [feud_participants_card hj hsplit hjoin, card_uniform_group hj x, pow_succ]
  have : 0 < b ^ j := Nat.pow_pos (by omega)
  nlinarith

end Unification.Anthro.Honour.FeudScale


open Lean in
run_cmd do
  let declarations := (← getEnv).constants.foldStage2
    (fun names name _ => names.push name) (#[] : Array Name)
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut used : Array Name := #[]
  for name in declarations do
    let axioms ← collectAxioms name
    let unexpected := axioms.filter fun axiomName => !allowed.contains axiomName
    unless unexpected.isEmpty do
      throwError "collectAxioms {name}: unexpected axioms {unexpected.toList}"
    for axiomName in axioms do
      unless used.contains axiomName do
        used := used.push axiomName
  let found := allowed.filter used.contains
  logInfo m!"Lean.collectAxioms: {declarations.size} declarations, axioms {found.toList}, 0 unexpected"
