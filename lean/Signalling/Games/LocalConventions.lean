/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Data.ZMod.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Unification.Spine.RingContagion

set_option linter.unusedSectionVars false

/-!
# Conventions on a cycle: the risk-dominant convention spreads from two neighbours

`N ≥ 3` individuals sit on a cycle (`ZMod N`), each playing the symmetric `2 × 2` coordination
game (`a = u(A,A)`, `b = u(A,B)`, `c = u(B,A)`, `d = u(B,B)`, `c < a`, `b < d`) with its two
neighbours, and all revise simultaneously to the best reply to their neighbours' current
actions (`step`; ties keep `B`).

* `step_eq`: if `A` is risk dominant (`d − b < a − c`), an individual plays `A` next period iff
  at least one neighbour plays `A` now: one `A` neighbour out of two already makes `A` the best
  reply.
* `block_spread`: a contiguous block of at least `k* = 2` individuals playing `A` grows by one
  at each end every period; `spread_all`: after `N` periods everyone plays `A`, which is then
  absorbing (`allA_fixed`).
* `single_seed_reverts`: `2` is the smallest contiguous block that persists and grows: a single
  `A` among `B`s itself switches to `B` next period (both its neighbours play `B`). A single
  seed need not die out: on a cycle of `3` the seed at `0` takes over
  (`three_cycle_takeover`). The single-seed orbit on cycles longer than `3` is not
  formalised.

The lemmas are deterministic contagion without mutation and are not claimed to be the theorems
of the papers below.

## References
* G. Ellison, *Learning, local interaction, and coordination*, Econometrica 61 (1993),
  1047–1071.
* L. E. Blume, *The statistical mechanics of strategic interaction*, Games and Economic
  Behavior 5 (1993), 387–424. [verify]
-/

namespace Unification.Signalling.GameTheory.LocalConventions

variable {N : ℕ} (a b c d : ℝ)

/-- DEFINITION. Payoff to playing `A` (`true`) or `B` (`false`) against one neighbour. -/
def pay (x y : Bool) : ℝ :=
  match x, y with
  | true, true => a
  | true, false => b
  | false, true => c
  | false, false => d

/-- DEFINITION. Simultaneous best reply to the two neighbours (`A` iff strictly better). -/
noncomputable def step (s : ZMod N → Bool) (i : ZMod N) : Bool :=
  by classical exact decide (pay a b c d false (s (i - 1)) + pay a b c d false (s (i + 1)) <
    pay a b c d true (s (i - 1)) + pay a b c d true (s (i + 1)))

variable {a b c d}

private lemma step_eq_twoNeighborBestReply (a b c d : ℝ) :
    step (N := N) a b c d = Unification.Spine.RingContagion.twoNeighborBestReply a b c d := by
  funext s i
  unfold step Unification.Spine.RingContagion.twoNeighborBestReply
  congr 1

/-- PROVED. If `A` is risk dominant, an individual plays `A` next iff a neighbour plays `A`.
Proof: the general lemma `Unification.Spine.RingContagion.twoNeighborBestReply_eq_orStep` in the upstream package `whole`. -/
theorem step_eq (hac : c < a) (hbd : b < d) (hrd : d - b < a - c) (s : ZMod N → Bool)
    (i : ZMod N) : step a b c d s i = (s (i - 1) || s (i + 1)) := by
  rw [step_eq_twoNeighborBestReply]
  exact congrFun (Unification.Spine.RingContagion.twoNeighborBestReply_eq_orStep hac hbd hrd s) i

/-- DEFINITION. Positions `j, j+1, …, j+m−1` all play `A`. -/
def Block (s : ZMod N → Bool) (j : ZMod N) (m : ℕ) : Prop := ∀ t : ℕ, t < m → s (j + t) = true

private lemma step_eq_orStep (hac : c < a) (hbd : b < d) (hrd : d - b < a - c) :
    step (N := N) a b c d = Unification.Spine.RingContagion.orStep := by
  funext s
  rw [step_eq_twoNeighborBestReply]
  exact Unification.Spine.RingContagion.twoNeighborBestReply_eq_orStep hac hbd hrd s

/-- PROVED. A block of at least two `A`s grows by one at each end.
Proof: the general lemma `Unification.Spine.RingContagion.orStep_block_spread` in the upstream package `whole`. -/
theorem block_spread (hac : c < a) (hbd : b < d) (hrd : d - b < a - c) {s : ZMod N → Bool}
    {j : ZMod N} {m : ℕ} (hm : 2 ≤ m) (hb : Block s j m) :
    Block (step a b c d s) (j - 1) (m + 2) := by
  rw [step_eq_orStep hac hbd hrd]
  exact Unification.Spine.RingContagion.orStep_block_spread hm hb

/-- PROVED. After `r` periods the block covers `m + 2r` positions.
Proof: the general lemma `Unification.Spine.RingContagion.orStep_block_iterate` in the upstream package `whole`. -/
theorem block_iterate (hac : c < a) (hbd : b < d) (hrd : d - b < a - c) {s : ZMod N → Bool}
    {j : ZMod N} {m : ℕ} (hm : 2 ≤ m) (hb : Block s j m) (r : ℕ) :
    Block ((step a b c d)^[r] s) (j - r) (m + 2 * r) := by
  rw [step_eq_orStep hac hbd hrd]
  exact Unification.Spine.RingContagion.orStep_block_iterate hm hb r

/-- PROVED. A block of length at least `N` is the whole cycle.
Proof: the general lemma `Unification.Spine.RingContagion.block_all` in the upstream package `whole`. -/
theorem block_all [NeZero N] {s : ZMod N → Bool} {j : ZMod N} {m : ℕ} (hmN : N ≤ m)
    (hb : Block s j m) (i : ZMod N) : s i = true :=
  Unification.Spine.RingContagion.block_all hmN hb i

/-- PROVED. From a contiguous seed of at least two `A`s, everyone plays `A` after `N` periods.
Proof: the general lemma `Unification.Spine.RingContagion.orStep_spread_all` in the upstream package `whole`. -/
theorem spread_all [NeZero N] (hac : c < a) (hbd : b < d) (hrd : d - b < a - c)
    {s : ZMod N → Bool} {j : ZMod N} {m : ℕ} (hm : 2 ≤ m) (hb : Block s j m) (i : ZMod N) :
    ((step a b c d)^[N] s) i = true := by
  rw [step_eq_orStep hac hbd hrd]
  exact Unification.Spine.RingContagion.orStep_spread_all hm hb i

/-- PROVED. All-`A` is absorbing.
Proof: the general lemma `Unification.Spine.RingContagion.orStep_allTrue_fixed` in the upstream package `whole`. -/
theorem allA_fixed (hac : c < a) (hbd : b < d) (hrd : d - b < a - c) :
    step a b c d (fun _ : ZMod N => true) = fun _ => true := by
  rw [step_eq_orStep hac hbd hrd]
  exact Unification.Spine.RingContagion.orStep_allTrue_fixed

/-- PROVED. `2` is the smallest contiguous block that persists: on a cycle of at least `3`, a
single `A` among `B`s plays `B` next period.
Proof: the general lemma `Unification.Spine.RingContagion.orStep_single_reverts` in the upstream package `whole`. -/
theorem single_seed_reverts (hbd : b < d) (hN : 3 ≤ N) (j : ZMod N) :
    step a b c d (fun i => decide (i = j)) j = false := by
  have hor := Unification.Spine.RingContagion.orStep_single_reverts hN j
  unfold Unification.Spine.RingContagion.orStep at hor
  have ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp hor
  have h1' : j - 1 ≠ j := of_decide_eq_false h1
  have h2' : j + 1 ≠ j := of_decide_eq_false h2
  unfold step
  simp [h1', h2', pay]
  linarith

/-- ILLUSTRATION. On a cycle of `3` a single seed still takes over: after one period its two
neighbours form an adjacent pair, which spreads. -/
theorem three_cycle_takeover (hac : c < a) (hbd : b < d) (hrd : d - b < a - c) (i : ZMod 3) :
    ((step a b c d)^[4] (fun k : ZMod 3 => decide (k = 0))) i = true := by
  have h1 : Block (step a b c d (fun k : ZMod 3 => decide (k = 0))) 1 2 := by
    intro t ht
    rw [step_eq hac hbd hrd]
    interval_cases t <;> decide
  rw [show 4 = 3 + 1 from rfl, Function.iterate_add_apply]
  exact spread_all hac hbd hrd (le_refl 2) h1 i

end Unification.Signalling.GameTheory.LocalConventions

#print axioms Unification.Signalling.GameTheory.LocalConventions.step_eq
#print axioms Unification.Signalling.GameTheory.LocalConventions.block_spread
#print axioms Unification.Signalling.GameTheory.LocalConventions.spread_all
#print axioms Unification.Signalling.GameTheory.LocalConventions.single_seed_reverts
