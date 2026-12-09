/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.Probability.Independence.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

set_option linter.unusedSectionVars false

/-!
# The best reply to i.i.d. continuous payoffs is uniformly distributed

A player's payoffs against a fixed profile of the others are a vector `x ∈ ℝⁿ`; its best reply
is the index of the largest entry. `Wins i` is the event that entry `i` is strictly largest.

* `argmax_uniform`: if the law of `x` is exchangeable (invariant under every permutation of
  the coordinates) and ties have probability `0`, each index is the strict argmax with
  probability exactly `1/n`.
* `pi_exchangeable`: i.i.d. coordinates (`Measure.pi` of one law) are exchangeable.
* `pi_no_ties`: if every single point has probability `0` under that law (a continuous law,
  for instance any law with a density), ties have probability `0`.
* `iid_argmax_uniform`: so with i.i.d. continuous payoffs the best reply is uniform.

This derives the per-player uniformity assumed in `RandomGames` and `NoEquilibrium`. The
independence of best replies across different profiles of the others and across players, and
the expected count of `1` from the payoffs, are in `IndependentReplies` (two players) and `ManyPlayerReplies` (any finite number).

## References
* M. Dresher, *Probability of a pure equilibrium point in n-person games*, J. Comb. Theory 8
  (1970), 134–145. [verify]
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Unification.Signalling.GameTheory.ArgmaxUniform

variable {n : ℕ}

/-- DEFINITION. Entry `i` is strictly the largest. -/
def Wins (i : Fin n) : Set (Fin n → ℝ) := {x | ∀ j, j ≠ i → x j < x i}

/-- DEFINITION. Two entries are equal. -/
def Ties : Set (Fin n → ℝ) := {x | ∃ i j, i ≠ j ∧ x i = x j}

/-- DEFINITION. The law is invariant under every permutation of the coordinates. -/
def Exchangeable (μ : Measure (Fin n → ℝ)) : Prop :=
  ∀ σ : Equiv.Perm (Fin n), μ.map (fun x => x ∘ σ) = μ

theorem measurable_perm (σ : Equiv.Perm (Fin n)) : Measurable fun x : Fin n → ℝ => x ∘ σ :=
  measurable_pi_iff.mpr fun k => measurable_pi_apply (σ k)

theorem measurableSet_wins (i : Fin n) : MeasurableSet (Wins i) := by
  have : Wins i = ⋂ j, {x : Fin n → ℝ | j ≠ i → x j < x i} := by ext x; simp [Wins]
  rw [this]
  refine MeasurableSet.iInter fun j => ?_
  by_cases h : j = i
  · simp [h]
  · simp only [ne_eq, h, not_false_eq_true, forall_const]
    exact measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i)

theorem wins_preimage (i j : Fin n) :
    (fun x : Fin n → ℝ => x ∘ Equiv.swap i j) ⁻¹' Wins i = Wins j := by
  ext x
  simp only [mem_preimage, Wins, Set.mem_ofPred_eq, Function.comp, Equiv.swap_apply_left]
  constructor
  · intro h k hk
    have := h (Equiv.swap i j k) (by
      intro hki
      apply hk
      have := congrArg (Equiv.swap i j) hki
      simpa using this)
    simpa using this
  · intro h k hk
    apply h
    intro hkj
    apply hk
    have := congrArg (Equiv.swap i j) hkj
    simpa using this

theorem wins_disjoint {i j : Fin n} (hij : i ≠ j) : Disjoint (Wins i) (Wins j) := by
  rw [Set.disjoint_left]
  intro x hi hj
  have h1 := hi j (Ne.symm hij)
  have h2 := hj i hij
  linarith

theorem compl_ties_subset (hn : 0 < n) : (Ties : Set (Fin n → ℝ))ᶜ ⊆ ⋃ i, Wins i := by
  intro x hx
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ x Finset.univ_nonempty
  refine Set.mem_iUnion.mpr ⟨i, fun j hj => ?_⟩
  rcases (hi j (Finset.mem_univ _)).lt_or_eq with h | h
  · exact h
  · exact absurd ⟨j, i, hj, h⟩ hx

/-- BRIDGE. If the law of the payoff vector is exchangeable and ties have probability `0`,
each index is the strict argmax with probability exactly `1/n`. -/
theorem argmax_uniform (hn : 0 < n) {μ : Measure (Fin n → ℝ)} [IsProbabilityMeasure μ]
    (hex : Exchangeable μ) (hties : μ Ties = 0) (i : Fin n) : μ (Wins i) = (n : ℝ≥0∞)⁻¹ := by
  have heq : ∀ j, μ (Wins j) = μ (Wins i) := by
    intro j
    rw [← wins_preimage i j, ← Measure.map_apply (measurable_perm _) (measurableSet_wins i),
      hex]
  have hunion : μ (⋃ j, Wins j) = n * μ (Wins i) := by
    rw [measure_iUnion (fun a b hab => wins_disjoint hab) measurableSet_wins]
    rw [tsum_fintype, Finset.sum_congr rfl fun j _ => heq j, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have hge : 1 ≤ μ (⋃ j, Wins j) := by
    calc (1 : ℝ≥0∞) = μ univ := measure_univ.symm
      _ ≤ μ ((⋃ j, Wins j) ∪ Ties) := measure_mono fun x _ => by
          by_cases hx : x ∈ Ties
          · exact Or.inr hx
          · exact Or.inl (compl_ties_subset hn hx)
      _ ≤ μ (⋃ j, Wins j) + μ Ties := measure_union_le _ _
      _ = μ (⋃ j, Wins j) := by rw [hties, add_zero]
  have hle : μ (⋃ j, Wins j) ≤ 1 := prob_le_one
  have h1 : (n : ℝ≥0∞) * μ (Wins i) = 1 := by rw [← hunion]; exact le_antisymm hle hge
  exact ENNReal.eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact h1)

/-! ### I.i.d. coordinates -/

variable (ν : Measure ℝ) [IsProbabilityMeasure ν]

/-- BRIDGE. I.i.d. coordinates are exchangeable. -/
theorem pi_exchangeable : Exchangeable (Measure.pi fun _ : Fin n => ν) := by
  intro σ
  have h := measurePreserving_arrowCongr' (fun _ : Fin n => ν) (fun _ : Fin n => ν) σ.symm
    (MeasurableEquiv.refl ℝ) (fun _ => MeasurePreserving.id ν)
  have hfun : (MeasurableEquiv.arrowCongr' σ.symm (MeasurableEquiv.refl ℝ) :
      (Fin n → ℝ) → (Fin n → ℝ)) = fun x => x ∘ σ := by
    funext x k
    simp [MeasurableEquiv.arrowCongr', Equiv.arrowCongr', Equiv.arrowCongr]
  rw [← hfun]
  exact h.map_eq

/-- BRIDGE. If every point has probability `0` under the common law, ties have probability
`0`. -/
theorem pi_no_ties [NullSingletonClass ν] : (Measure.pi fun _ : Fin n => ν) Ties = 0 := by
  set μ := Measure.pi fun _ : Fin n => ν
  have hpair : ∀ i j : Fin n, i ≠ j → μ {x | x i = x j} = 0 := by
    intro i j hij
    have hind : IndepFun (fun x : Fin n → ℝ => x i) (fun x => x j) μ := by
      have := iIndepFun_pi (μ := fun _ : Fin n => ν) (X := fun _ : Fin n => (id : ℝ → ℝ))
        (fun _ => measurable_id.aemeasurable)
      exact this.indepFun hij
    have hmap := (indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable
      (measurable_pi_apply j).aemeasurable).mp hind
    have heval : ∀ k : Fin n, μ.map (fun x => x k) = ν := by
      intro k
      have := Measure.pi_map_eval (μ := fun _ : Fin n => ν) k
      simp only [measure_univ, Finset.prod_const_one, one_smul] at this
      exact this
    rw [heval, heval] at hmap
    have hD : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} := measurableSet_eq_fun measurable_fst
      measurable_snd
    have hset : {x : Fin n → ℝ | x i = x j} =
        (fun x : Fin n → ℝ => (x i, x j)) ⁻¹' {p : ℝ × ℝ | p.1 = p.2} := rfl
    rw [hset, ← Measure.map_apply ((measurable_pi_apply i).prodMk (measurable_pi_apply j)) hD,
      hmap, Measure.prod_apply hD]
    have : ∀ y : ℝ, ν (Prod.mk y ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = 0 := by
      intro y
      have : Prod.mk y ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {y} := by
        ext z; simp [eq_comm]
      rw [this, measure_singleton]
    simp [measure_singleton]
  have : (Ties : Set (Fin n → ℝ)) = ⋃ i, ⋃ j, ⋃ (_ : i ≠ j), {x | x i = x j} := by
    ext x; simp [Ties]
  rw [this]
  refine measure_iUnion_null fun i => measure_iUnion_null fun j => measure_iUnion_null fun hij => ?_
  exact hpair i j hij

/-- BRIDGE. With i.i.d. payoffs from a law giving every point probability `0`, each of the `n` actions is the
unique best reply with probability exactly `1/n`. -/
theorem iid_argmax_uniform [NullSingletonClass ν] (hn : 0 < n) (i : Fin n) :
    (Measure.pi fun _ : Fin n => ν) (Wins i) = (n : ℝ≥0∞)⁻¹ :=
  argmax_uniform hn (pi_exchangeable ν) (pi_no_ties ν) i

end Unification.Signalling.GameTheory.ArgmaxUniform

#print axioms Unification.Signalling.GameTheory.ArgmaxUniform.argmax_uniform
#print axioms Unification.Signalling.GameTheory.ArgmaxUniform.pi_exchangeable
#print axioms Unification.Signalling.GameTheory.ArgmaxUniform.pi_no_ties
#print axioms Unification.Signalling.GameTheory.ArgmaxUniform.iid_argmax_uniform
