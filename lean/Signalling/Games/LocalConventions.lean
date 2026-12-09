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

/-- PROVED. If `A` is risk dominant, an individual plays `A` next iff a neighbour plays `A`. -/
theorem step_eq (hac : c < a) (hbd : b < d) (hrd : d - b < a - c) (s : ZMod N → Bool)
    (i : ZMod N) : step a b c d s i = (s (i - 1) || s (i + 1)) := by
  unfold step
  cases h1 : s (i - 1) <;> cases h2 : s (i + 1) <;>
    simp only [pay, Bool.or_false, Bool.or_true] <;>
    first
      | exact decide_eq_true (by linarith)
      | exact decide_eq_false (by intro h; linarith)

/-- DEFINITION. Positions `j, j+1, …, j+m−1` all play `A`. -/
def Block (s : ZMod N → Bool) (j : ZMod N) (m : ℕ) : Prop := ∀ t : ℕ, t < m → s (j + t) = true

/-- PROVED. A block of at least two `A`s grows by one at each end. -/
theorem block_spread (hac : c < a) (hbd : b < d) (hrd : d - b < a - c) {s : ZMod N → Bool}
    {j : ZMod N} {m : ℕ} (hm : 2 ≤ m) (hb : Block s j m) :
    Block (step a b c d s) (j - 1) (m + 2) := by
  intro t ht
  rw [step_eq hac hbd hrd]
  rcases Nat.lt_or_ge t 2 with h | h
  · -- left end and first element: the right neighbour `j + t` is in the block
    have := hb t (by omega)
    simp only [Bool.or_eq_true]
    right
    have e : j - 1 + (t : ZMod N) + 1 = j + t := by ring
    rw [e]; exact this
  · -- otherwise the left neighbour `j + (t - 2)` is in the block
    have := hb (t - 2) (by omega)
    simp only [Bool.or_eq_true]
    left
    have e : j - 1 + (t : ZMod N) - 1 = j + ((t - 2 : ℕ) : ZMod N) := by
      rw [Nat.cast_sub h]; push_cast; ring
    rw [e]; exact this

/-- PROVED. After `r` periods the block covers `m + 2r` positions. -/
theorem block_iterate (hac : c < a) (hbd : b < d) (hrd : d - b < a - c) {s : ZMod N → Bool}
    {j : ZMod N} {m : ℕ} (hm : 2 ≤ m) (hb : Block s j m) (r : ℕ) :
    Block ((step a b c d)^[r] s) (j - r) (m + 2 * r) := by
  induction r with
  | zero => simpa using hb
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    have := block_spread hac hbd hrd (by omega) ih
    have e : j - (r : ZMod N) - 1 = j - ((r + 1 : ℕ) : ZMod N) := by push_cast; ring
    rw [e] at this
    simpa [Nat.mul_succ, Nat.add_assoc] using this

/-- PROVED. A block of length at least `N` is the whole cycle. -/
theorem block_all [NeZero N] {s : ZMod N → Bool} {j : ZMod N} {m : ℕ} (hmN : N ≤ m)
    (hb : Block s j m) (i : ZMod N) : s i = true := by
  have := hb (i - j).val (lt_of_lt_of_le (ZMod.val_lt _) hmN)
  rwa [ZMod.natCast_zmod_val, add_sub_cancel] at this

/-- PROVED. From a contiguous seed of at least two `A`s, everyone plays `A` after `N` periods. -/
theorem spread_all [NeZero N] (hac : c < a) (hbd : b < d) (hrd : d - b < a - c)
    {s : ZMod N → Bool} {j : ZMod N} {m : ℕ} (hm : 2 ≤ m) (hb : Block s j m) (i : ZMod N) :
    ((step a b c d)^[N] s) i = true :=
  block_all (by omega) (block_iterate hac hbd hrd hm hb N) i

/-- PROVED. All-`A` is absorbing. -/
theorem allA_fixed (hac : c < a) (hbd : b < d) (hrd : d - b < a - c) :
    step a b c d (fun _ : ZMod N => true) = fun _ => true := by
  funext i; rw [step_eq hac hbd hrd]; rfl

/-- PROVED. `2` is the smallest contiguous block that persists: on a cycle of at least `3`, a
single `A` among `B`s plays `B` next period. -/
theorem single_seed_reverts (hbd : b < d) (hN : 3 ≤ N) (j : ZMod N) :
    step a b c d (fun i => decide (i = j)) j = false := by
  have h1 : (j - 1) ≠ j := by
    intro h
    have : (1 : ZMod N) = 0 := by linear_combination -h
    have hN' : Fact (1 < N) := ⟨by omega⟩
    exact one_ne_zero this
  have h2 : (j + 1) ≠ j := by
    intro h
    have : (1 : ZMod N) = 0 := by linear_combination h
    have hN' : Fact (1 < N) := ⟨by omega⟩
    exact one_ne_zero this
  unfold step
  simp [h1, h2, pay]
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
