/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

set_option linter.unusedSectionVars false

/-!
# The cost of a reputation for toughness: only partners without alternatives deal with you

A partner chooses whom to deal with. A deal with a *tough* individual leaves the partner `uT`; a
deal with a *fair* one leaves `uF > uT` (the tough one keeps more of the surplus); the partner's
outside option is `w`. Each partner takes the best available option (ties broken against the
deal).

* `avoid_tough_if_fair`: when a fair individual is available, no partner deals with the tough one.
* `tough_clients_desperate`: when only the tough one is available, a partner deals with it iff
  `w < uT`: partners with good outside options (`w ≥ uT`) avoid it.
* `tough_clientele_subset`: the tough individual's clientele is contained in the fair one's
  (`w < uT` implies `w < uF`), and is strictly smaller when some partner has `uT ≤ w < uF`.
* `tough_mean_outside`: the mean outside option among the tough individual's clients is below
  `uT`: its partners are drawn from the bottom of the distribution of alternatives.

This is the cost side of the benefit in `KrepsWilson` and `FudenbergLevine`. No adverse-selection
result about counterparties is in the `law` branch at its commit `f050585`, so this is
stated here minimally.

## References
* G. A. Akerlof, *The market for "lemons": quality uncertainty and the market mechanism*,
  Quarterly Journal of Economics 84 (1970), 488–500 (selection by outside options).
-/

open Finset

namespace Unification.Signalling.GameTheory.ToughPartners

/-- DEFINITION. A partner's choice. -/
inductive Choice
  | tough
  | fair
  | outside
  deriving DecidableEq

/-- DEFINITION. The best available option; ties are broken against dealing. -/
noncomputable def choose (uT uF w : ℝ) (fairAvail : Bool) : Choice :=
  by classical exact
  if fairAvail then (if w < uF then .fair else .outside)
  else (if w < uT then .tough else .outside)

variable {uT uF : ℝ}

/-- PROVED. With a fair individual available, no partner deals with the tough one. -/
theorem avoid_tough_if_fair (w : ℝ) : choose uT uF w true ≠ .tough := by
  unfold choose; simp only [↓reduceIte]; split_ifs <;> simp

/-- PROVED. With only the tough individual available, a partner deals with it iff its outside
option is below `uT`. -/
theorem tough_clients_desperate (w : ℝ) : choose uT uF w false = .tough ↔ w < uT := by
  unfold choose; simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs with h <;> simp [h]

/-- PROVED. The tough individual's clientele is contained in the fair one's. -/
theorem tough_clientele_subset (huTF : uT < uF) (w : ℝ) (h : choose uT uF w false = .tough) :
    choose uT uF w true = .fair := by
  rw [tough_clients_desperate] at h
  unfold choose; simp [show w < uF by linarith]

/-- PROVED. A partner with `uT ≤ w < uF` deals with a fair individual but not with a tough one. -/
theorem lost_partner {w : ℝ} (h1 : uT ≤ w) (h2 : w < uF) :
    choose uT uF w true = .fair ∧ choose uT uF w false = .outside := by
  unfold choose; simp [h2, not_lt.mpr h1]

/-- PROVED. Over any finite population of partners with outside options `w`, the mean outside
option among the tough individual's clients is below `uT`. -/
theorem tough_mean_outside {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (hne : (s.filter fun j => choose uT uF (w j) false = .tough).Nonempty) :
    (∑ j ∈ s.filter (fun j => choose uT uF (w j) false = .tough), w j) /
        (s.filter fun j => choose uT uF (w j) false = .tough).card < uT := by
  set C := s.filter fun j => choose uT uF (w j) false = .tough
  have hcard : (0 : ℝ) < C.card := by exact_mod_cast hne.card_pos
  rw [div_lt_iff₀ hcard]
  have : ∑ j ∈ C, w j < ∑ _j ∈ C, uT :=
    sum_lt_sum_of_nonempty hne fun j hj =>
      (tough_clients_desperate (w j)).mp (mem_filter.mp hj).2
  simpa [mul_comm] using this

end Unification.Signalling.GameTheory.ToughPartners

#print axioms Unification.Signalling.GameTheory.ToughPartners.tough_clients_desperate
#print axioms Unification.Signalling.GameTheory.ToughPartners.tough_mean_outside
