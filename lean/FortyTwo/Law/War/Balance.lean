/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Anthro.Power.ReverseDominance

/-!
# Balance of power as deterrence

A stylised version of the balance-of-power idea discussed in H. Kissinger, *A World Restored*
(1957), *Diplomacy* (1994) and *World Order* (2014) [verify]; the model is not his. `n` powers,
each led by a person, have capabilities `x i ≥ 0`. The index `i` labels a capability; the persons
who decide are the leaders.

* `Attacks` (DEFINITION): the leader of power `i` attacks iff `i`'s capability exceeds the sum of
  all the others, the largest coalition they can form against it. NAMED PREMISE (coordination): the
  other leaders do form that coalition when attacked, as in the coordination premise of
  `Anthro.Power.ReverseDominance` (whose `stable_winning_iff` gives the conditions under which such
  a coalition is stable when joining is costly).
* `Balanced` (DEFINITION): no power exceeds the sum of the rest.
* `balanced_iff_deters` (DEFINITION, unfolding): `Balanced x ↔ ∀ i, ¬ Attacks x i`. Reading this
  as deterrence rests on the coordination premise, not on the theorem.
* `balanced_iff_half` (PROVED): balanced iff no power holds more than half of the total.
* `pairs_not_deterred` (PROVED): balance against single aggressors does not deter coalitions:
  three powers of capability `1` are balanced, yet for distinct `i, j, k`, `x i + x j > x k`.
* `equal_defenders_winning` (PROVED): if the others all have capability `e`, a defending coalition
  that wins in the sense of `ReverseDominance.Winning` (strength `x i < (n - 1)·e`) means the
  leader of `i` does not attack.
-/

namespace FortyTwo.Law.War.Balance

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → ℝ)

/-- **DEFINITION.** The combined capability of every power other than `i`. -/
def others (i : ι) : ℝ := ∑ j ∈ univ.erase i, x j

/-- **DEFINITION. The leader of power `i` attacks** iff `i` outweighs the coalition of all the
others. -/
def Attacks (i : ι) : Prop := others x i < x i

/-- **DEFINITION. A balanced configuration**: no power exceeds the sum of the rest. -/
def Balanced : Prop := ∀ i, x i ≤ others x i

/-- **DEFINITION (unfolding).** `Balanced x ↔ ∀ i, ¬ Attacks x i`. Reading this as deterrence uses
the coordination premise. -/
theorem balanced_iff_deters : Balanced x ↔ ∀ i, ¬ Attacks x i := by
  unfold Balanced Attacks; simp only [not_lt]

/-- **PROVED. Balanced iff no power holds more than half the total.** -/
theorem balanced_iff_half : Balanced x ↔ ∀ i, 2 * x i ≤ ∑ j, x j := by
  unfold Balanced others
  refine forall_congr' fun i => ?_
  rw [← add_sum_erase _ _ (mem_univ i)]
  constructor <;> intro h <;> linarith

/-- **PROVED. Balance does not deter pairs.** Three powers of capability `1` are balanced, yet
any two distinct powers together outweigh the third. -/
theorem pairs_not_deterred :
    Balanced (fun _ : Fin 3 => (1 : ℝ)) ∧
      ∀ i j k : Fin 3, i ≠ j → k ≠ i → k ≠ j →
        (fun _ : Fin 3 => (1 : ℝ)) k <
          (fun _ : Fin 3 => (1 : ℝ)) i + (fun _ : Fin 3 => (1 : ℝ)) j := by
  refine ⟨fun i => ?_, fun _ _ _ _ _ _ => by norm_num⟩
  unfold others
  rw [sum_const, card_erase_of_mem (mem_univ i)]
  simp

open Unification.Anthro.Power.ReverseDominance in
/-- **PROVED. Link to reverse dominance.** If every power other than `i` has capability `e`, and
those `n - 1` powers form a winning coalition against `i` in the sense of `Winning`
(`x i < (n - 1)·e`), then the leader of `i` does not attack. -/
theorem equal_defenders_winning (i : ι) {e : ℝ} (he : ∀ j, j ≠ i → x j = e)
    (hw : Winning (x i) e (Fintype.card ι - 1)) : ¬ Attacks x i := by
  unfold Attacks others Winning at *
  rw [not_lt]
  have : ∑ j ∈ univ.erase i, x j = ∑ j ∈ univ.erase i, e :=
    sum_congr rfl (fun j hj => he j (ne_of_mem_erase hj))
  rw [this, sum_const, card_erase_of_mem (mem_univ i), nsmul_eq_mul, card_univ]
  exact hw.le

end FortyTwo.Law.War.Balance
