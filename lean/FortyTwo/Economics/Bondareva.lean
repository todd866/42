/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib

/-!
# The core and balancedness (Bondareva–Shapley, one direction)

A transferable-utility game on a finite set `N` of players (individuals) gives each coalition
`S` a worth `v S`. The *core* is the set of divisions `x` of `v N` that no coalition can improve
on by itself: `∑_{i ∈ S} x i ≥ v S` for every `S`. A family of nonnegative weights `λ_S` on
coalitions is *balanced* if every player's coalitions carry total weight one; the game is
*balanced* if `∑_S λ_S v S ≤ v N` for every balanced family.

## Main result

* `balanced_of_core_nonempty` (PROVED-WEAKER): a nonempty core implies the game is balanced.
  This is the easy half of the Bondareva–Shapley theorem.

## Not proved

The converse (balanced implies nonempty core) needs linear-programming duality or Farkas'
lemma for a finitely generated cone. Mathlib has Farkas' lemma for proper (closed) cones
(`ProperCone.hyperplane_separation`, `Mathlib/Analysis/Convex/Cone/Dual.lean`) but no lemma
that a finitely generated cone is closed, nor finite-dimensional LP duality; the converse is
left open here.

## References

* O. N. Bondareva (1963), "Some applications of linear programming methods to the theory of
  cooperative games", *Problemy Kibernetiki* 10, 119–139 [verify].
* L. S. Shapley (1967), "On balanced sets and cores", *Naval Research Logistics Quarterly*
  14, 453–460 [verify].
-/

namespace FortyTwo.Economics.Bondareva

open Finset

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- DEFINITION. The core: divisions of `v N` that every coalition weakly accepts. -/
def Core (v : Finset N → ℝ) : Set (N → ℝ) :=
  {x | ∑ i, x i = v univ ∧ ∀ S : Finset N, v S ≤ ∑ i ∈ S, x i}

/-- DEFINITION. Balanced weights: nonnegative, and every player's coalitions weigh one in
total. -/
def BalancedWeights (w : Finset N → ℝ) : Prop :=
  (∀ S, 0 ≤ w S) ∧ ∀ i : N, ∑ S : Finset N, (if i ∈ S then w S else 0) = 1

/-- DEFINITION. A balanced game: no balanced family of coalitions is worth more than `N`. -/
def Balanced (v : Finset N → ℝ) : Prop :=
  ∀ w, BalancedWeights w → ∑ S : Finset N, w S * v S ≤ v univ

/-- PROVED-WEAKER (one direction of Bondareva 1963 and Shapley 1967). If the core is
nonempty, the game is balanced. The converse is not proved here. -/
theorem balanced_of_core_nonempty (v : Finset N → ℝ) (h : (Core v).Nonempty) : Balanced v := by
  obtain ⟨x, hsum, hcore⟩ := h
  intro w ⟨hw0, hw1⟩
  calc ∑ S : Finset N, w S * v S ≤ ∑ S : Finset N, w S * ∑ i ∈ S, x i :=
        Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (hcore S) (hw0 S)
    _ = ∑ S : Finset N, ∑ i : N, (if i ∈ S then w S else 0) * x i := by
        refine Finset.sum_congr rfl fun S _ => ?_
        simp_rw [ite_mul, zero_mul]
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]
    _ = ∑ i : N, (∑ S : Finset N, (if i ∈ S then w S else 0)) * x i := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => by rw [Finset.sum_mul]
    _ = v univ := by simp_rw [hw1, one_mul]; exact hsum

end FortyTwo.Economics.Bondareva
