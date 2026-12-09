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
outside option `w` is always available. An option is a best choice (`IsBest`) when it is available
and no available option leaves the partner more.

* `avoid_tough_if_fair`: when a fair individual is available, dealing with the tough one is never
  a best choice (this uses `uT < uF`).
* `tough_best_iff`: when only the tough one is available, dealing with it is a best choice iff
  `w ≤ uT`; `good_options_avoid`: partners with `w > uT` never deal with it.
* `tough_clientele_subset`, `lost_partner`: whoever would deal with the tough individual would
  deal with a fair one, and partners with `uT < w ≤ uF` deal only with a fair one.
* `tough_mean_outside`: the mean outside option of those who would deal with the tough
  individual is at most `uT`: its partners come from the bottom of the distribution of
  alternatives.

A choice model without capacities or matching frictions. It is the cost side of the benefit in
`KrepsWilson` and `FudenbergLevine`.

## References
* G. A. Akerlof, *The market for "lemons": quality uncertainty and the market mechanism*,
  Quarterly Journal of Economics 84 (1970), 488–500 (selection on the other side's options).
-/

open Finset

namespace Unification.Signalling.GameTheory.ToughPartners

/-- DEFINITION. A partner's options. -/
inductive Choice
  | tough
  | fair
  | outside
  deriving DecidableEq

/-- DEFINITION. What each option leaves the partner. -/
def value (uT uF w : ℝ) : Choice → ℝ
  | .tough => uT
  | .fair => uF
  | .outside => w

/-- DEFINITION. Which options are available: the outside option always is. -/
def Avail (toughAvail fairAvail : Bool) : Choice → Prop
  | .tough => toughAvail = true
  | .fair => fairAvail = true
  | .outside => True

/-- DEFINITION. `c` is a best available choice. -/
def IsBest (uT uF w : ℝ) (toughAvail fairAvail : Bool) (c : Choice) : Prop :=
  Avail toughAvail fairAvail c ∧
    ∀ c', Avail toughAvail fairAvail c' → value uT uF w c' ≤ value uT uF w c

variable {uT uF : ℝ}

/-- PROVED. With a fair individual available, dealing with the tough one is never best. -/
theorem avoid_tough_if_fair (huTF : uT < uF) (w : ℝ) (tA : Bool) :
    ¬ IsBest uT uF w tA true .tough := by
  rintro ⟨_, h⟩
  have := h .fair rfl
  simp [value] at this
  linarith

/-- PROVED. With only the tough individual available, dealing with it is best iff `w ≤ uT`. -/
theorem tough_best_iff (w : ℝ) : IsBest uT uF w true false .tough ↔ w ≤ uT := by
  constructor
  · rintro ⟨_, h⟩
    simpa [value] using h .outside trivial
  · intro hw
    refine ⟨rfl, fun c' hc' => ?_⟩
    cases c' with
    | tough => exact le_rfl
    | fair => exact absurd hc' (by simp [Avail])
    | outside => simpa [value] using hw

/-- PROVED. Partners with an outside option above `uT` never deal with the tough individual. -/
theorem good_options_avoid {w : ℝ} (hw : uT < w) (tA fA : Bool) : ¬ IsBest uT uF w tA fA .tough := by
  rintro ⟨_, h⟩
  have := h .outside trivial
  simp [value] at this
  linarith

/-- PROVED. Whoever would deal with the tough individual (alone) would deal with a fair one
(alone). -/
theorem tough_clientele_subset (huTF : uT < uF) {w : ℝ} (h : IsBest uT uF w true false .tough) :
    IsBest uT uF w false true .fair := by
  have hw := (tough_best_iff w).mp h
  refine ⟨rfl, fun c' hc' => ?_⟩
  cases c' with
  | tough => exact absurd hc' (by simp [Avail])
  | fair => exact le_rfl
  | outside => simp [value]; linarith

/-- PROVED. Partners with `uT < w ≤ uF` deal with a fair individual but not with a tough one. -/
theorem lost_partner {w : ℝ} (h1 : uT < w) (h2 : w ≤ uF) :
    IsBest uT uF w false true .fair ∧ ¬ IsBest uT uF w true false .tough := by
  refine ⟨⟨rfl, fun c' hc' => ?_⟩, good_options_avoid h1 true false⟩
  cases c' with
  | tough => exact absurd hc' (by simp [Avail])
  | fair => exact le_rfl
  | outside => simpa [value] using h2

open Classical in
/-- PROVED. Over any finite population of partners with outside options `w`, the mean outside
option among those who would deal with the tough individual is at most `uT`. -/
theorem tough_mean_outside {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (hne : (s.filter fun j => IsBest uT uF (w j) true false .tough).Nonempty) :
    (∑ j ∈ s.filter (fun j => IsBest uT uF (w j) true false .tough), w j) /
        (s.filter fun j => IsBest uT uF (w j) true false .tough).card ≤ uT := by
  set C := s.filter fun j => IsBest uT uF (w j) true false .tough
  have hcard : (0 : ℝ) < C.card := by exact_mod_cast hne.card_pos
  rw [div_le_iff₀ hcard]
  have : ∑ j ∈ C, w j ≤ ∑ _j ∈ C, uT :=
    sum_le_sum fun j hj => (tough_best_iff (w j)).mp (mem_filter.mp hj).2
  simpa [mul_comm] using this

end Unification.Signalling.GameTheory.ToughPartners

#print axioms Unification.Signalling.GameTheory.ToughPartners.avoid_tough_if_fair
#print axioms Unification.Signalling.GameTheory.ToughPartners.tough_best_iff
#print axioms Unification.Signalling.GameTheory.ToughPartners.tough_mean_outside
