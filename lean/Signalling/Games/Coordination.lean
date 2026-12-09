/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

set_option linter.unusedSectionVars false

/-!
# Pure coordination with `N` actions: every match is an equilibrium, and picking one fails

Two individuals each choose one of `N` actions. If they choose the same action `i` both get
`d i > 0`; otherwise both get `0`.

* `diag_strict`: every matched profile `(i, i)` is a strict Nash equilibrium.
* `pureNE_iff`: the pure Nash equilibria are exactly the matched profiles.
* `coordination_prob`: if each individual picks one of the `N` equilibrium actions uniformly
  and independently, they land on an equilibrium with probability exactly `1/N`, and miss
  with probability `1 − 1/N`.

What this does not say: if the diagonal payoffs are distinct, one equilibrium is
payoff-dominant, and individuals who share that selection rule coordinate. The `1/N` is for
individuals who have no common rule to select among the equilibria.

Author's reading (THESIS): the selection problem grows with dimension; with many available
actions and no shared low-dimensional record to select by, coordination fails almost surely.

## References
* T. C. Schelling, *The Strategy of Conflict*, Harvard University Press (1960) (focal points).
* J. C. Harsanyi & R. Selten, *A General Theory of Equilibrium Selection in Games*, MIT Press
  (1988).
* V. P. Crawford & H. Haller, *Learning how to cooperate: optimal play in repeated
  coordination games*, Econometrica 58 (1990), 571–595. [verify]
-/

open Finset

namespace Unification.Signalling.GameTheory.Coordination

noncomputable section

variable {N : ℕ}

/-- DEFINITION. Common payoff of the pure coordination game. -/
def u (d : Fin N → ℝ) (i j : Fin N) : ℝ := if i = j then d i else 0

/-- DEFINITION. `(i, j)` is a pure Nash equilibrium: neither individual gains by switching. -/
def IsPureNE (d : Fin N → ℝ) (i j : Fin N) : Prop :=
  (∀ k, u d k j ≤ u d i j) ∧ (∀ k, u d i k ≤ u d i j)

/-- PROVED. Every matched profile is a strict Nash equilibrium. -/
theorem diag_strict {d : Fin N → ℝ} (hd : ∀ i, 0 < d i) (i : Fin N) :
    (∀ k, k ≠ i → u d k i < u d i i) ∧ (∀ k, k ≠ i → u d i k < u d i i) := by
  constructor <;> intro k hk <;> simp [u, hk, Ne.symm hk, hd i]

/-- PROVED. The pure Nash equilibria are exactly the matched profiles. -/
theorem pureNE_iff {d : Fin N → ℝ} (hd : ∀ i, 0 < d i) (i j : Fin N) :
    IsPureNE d i j ↔ i = j := by
  constructor
  · intro h
    by_contra hij
    have := h.1 j
    simp [u, hij] at this
    linarith [hd j]
  · rintro rfl
    obtain ⟨h1, h2⟩ := diag_strict hd i
    refine ⟨fun k => ?_, fun k => ?_⟩
    · by_cases hk : k = i
      · rw [hk]
      · exact (h1 k hk).le
    · by_cases hk : k = i
      · rw [hk]
      · exact (h2 k hk).le

instance (d : Fin N → ℝ) : DecidablePred (fun p : Fin N × Fin N => IsPureNE d p.1 p.2) :=
  fun _ => Classical.dec _

/-- PROVED. Two individuals who each pick an equilibrium action uniformly and independently
reach an equilibrium with probability exactly `1/N`. -/
theorem coordination_prob {d : Fin N → ℝ} (hd : ∀ i, 0 < d i) (hN : 0 < N) :
    ((univ.filter fun p : Fin N × Fin N => IsPureNE d p.1 p.2).card : ℝ) /
        Fintype.card (Fin N × Fin N) = 1 / N := by
  have hfilter : (univ.filter fun p : Fin N × Fin N => IsPureNE d p.1 p.2) =
      univ.filter fun p : Fin N × Fin N => p.1 = p.2 := by
    ext p; simp [pureNE_iff hd]
  have hdiag : (univ.filter fun p : Fin N × Fin N => p.1 = p.2).card = N := by
    have : (univ.filter fun p : Fin N × Fin N => p.1 = p.2) = univ.image fun i => (i, i) := by
      ext ⟨a, b⟩; simp [eq_comm]
    rw [this, Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1)]
    simp
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [hfilter, hdiag, Fintype.card_prod, Fintype.card_fin]
  push_cast
  field_simp

/-- PROVED. They miss with probability `1 − 1/N`, which tends to `1`. -/
theorem miscoordination_prob {d : Fin N → ℝ} (hd : ∀ i, 0 < d i) (hN : 0 < N) :
    ((univ.filter fun p : Fin N × Fin N => ¬ IsPureNE d p.1 p.2).card : ℝ) /
        Fintype.card (Fin N × Fin N) = 1 - 1 / N := by
  have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin N × Fin N)))
    (fun p => IsPureNE d p.1 p.2)
  have hcard : (0 : ℝ) < Fintype.card (Fin N × Fin N) := by
    rw [Fintype.card_prod, Fintype.card_fin]; positivity
  rw [← coordination_prob hd hN, eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hcard.ne']
  rw [Finset.card_univ] at h
  exact_mod_cast (by rw [add_comm]; exact h)

end

end Unification.Signalling.GameTheory.Coordination

#print axioms Unification.Signalling.GameTheory.Coordination.diag_strict
#print axioms Unification.Signalling.GameTheory.Coordination.pureNE_iff
#print axioms Unification.Signalling.GameTheory.Coordination.coordination_prob
#print axioms Unification.Signalling.GameTheory.Coordination.miscoordination_prob
