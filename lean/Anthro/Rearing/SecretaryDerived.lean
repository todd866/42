/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Anthro.Mating.Secretary
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field

/-!
# The secretary success probability, derived from random orders

`Anthro.Mating.Secretary` took the classical success probability as its model. Here it is
derived. Candidates occupy positions `0, …, n` (there are `n + 1` of them) and have distinct
ranks `0, …, n`, the best being rank `n`. An order of arrival is a permutation `σ` sending a
position to the rank of the candidate there; every order is equally likely, so a probability
is a count of permutations divided by `(n + 1)!`.

The rule with cutoff `m` passes over positions `0, …, m - 1` and takes the first later
candidate who beats everyone before (a *record*). It succeeds when that candidate is the best.

## Main results

* `success_iff` (PROVED): for `m ≥ 1` the rule succeeds iff the best is at some position
  `k ≥ m` and the best of positions `0, …, k - 1` is among the first `m`.
* `card_E` (PROVED): the best is at a given position in `n!` orders.
* `card_B` (PROVED): for `j < k`, in `n!/k` of the orders with the best at `k`, the best of the
  first `k` sits at `j` (each of the `k` places is equally likely: a symmetry argument).
* `succProb_eq` (BRIDGE, Lindley 1961): for `1 ≤ m ≤ n`, the success probability over uniformly
  random orders equals `P(m) = (m/(n+1)) · ∑_{k=m}^{n} 1/k`, the formula used in
  `Anthro.Mating.Secretary`.
* `succProb_zero` (PROVED): with no candidates passed over, success has probability
  `1/(n+1)`, matching `P(0)`.
* `succProb_optimal` (BRIDGE, Lindley 1961): for `n ≥ 1`, the cutoff `m*` of
  `Anthro.Mating.Secretary` maximises the derived success probability over every cutoff
  `m ≤ n`.
-/

namespace Anthro.Rearing.SecretaryDerived

open Finset Anthro.Mating.Secretary

noncomputable section

open Classical

variable {n : ℕ}

/-- DEFINITION. Position `j` holds a record: its candidate beats everyone before. -/
def Record (σ : Equiv.Perm (Fin (n + 1))) (j : Fin (n + 1)) : Prop :=
  ∀ i, i < j → σ i < σ j

/-- DEFINITION. The rule with cutoff `m` succeeds: the first record at a position `≥ m` exists
and holds the best candidate (rank `n`). -/
def Success (m : ℕ) (σ : Equiv.Perm (Fin (n + 1))) : Prop :=
  ∃ j : Fin (n + 1), m ≤ j.val ∧ Record σ j ∧
    (∀ j' : Fin (n + 1), m ≤ j'.val → j' < j → ¬ Record σ j') ∧ σ j = Fin.last n

/-- DEFINITION. Success probability over uniformly random orders of `n + 1` candidates. -/
def succProb (n m : ℕ) : ℝ :=
  ((univ.filter (Success (n := n) m)).card : ℝ) / (n + 1).factorial

/-- DEFINITION. Orders with the best at position `k`. -/
def E (k : Fin (n + 1)) : Finset (Equiv.Perm (Fin (n + 1))) :=
  univ.filter fun σ => σ k = Fin.last n

/-- DEFINITION. Orders with the best at `k` and the best of positions before `k` at `j`. -/
def B (k j : Fin (n + 1)) : Finset (Equiv.Perm (Fin (n + 1))) :=
  univ.filter fun σ => σ k = Fin.last n ∧ j < k ∧ ∀ i, i < k → σ i ≤ σ j

/-- PROVED (helper). Swapping two positions before `k` moves the best-before-`k` between
them. -/
lemma mem_B_swap {k j j' : Fin (n + 1)} (hj : j < k) (hj' : j' < k)
    {σ : Equiv.Perm (Fin (n + 1))} (hσ : σ ∈ B k j) : σ * Equiv.swap j j' ∈ B k j' := by
  simp only [B, mem_filter, mem_univ, true_and] at hσ ⊢
  obtain ⟨h1, -, h3⟩ := hσ
  refine ⟨?_, hj', fun i hi => ?_⟩
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hj.ne' hj'.ne']; exact h1
  · rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_right]
    apply h3
    rcases eq_or_ne i j with rfl | h
    · rw [Equiv.swap_apply_left]; exact hj'
    rcases eq_or_ne i j' with rfl | h'
    · rw [Equiv.swap_apply_right]; exact hj
    rw [Equiv.swap_apply_of_ne_of_ne h h']; exact hi

/-- PROVED (helper). Right-multiplying twice by a swap is the identity. -/
lemma mul_swap_swap (σ : Equiv.Perm (Fin (n + 1))) (a b : Fin (n + 1)) :
    σ * Equiv.swap a b * Equiv.swap a b = σ := by
  rw [mul_assoc, Equiv.swap_mul_self, mul_one]

/-- PROVED (helper). All places before `k` are equally likely for the best-before-`k`. -/
lemma card_B_eq {k j j' : Fin (n + 1)} (hj : j < k) (hj' : j' < k) :
    (B k j).card = (B k j').card := by
  apply card_nbij' (fun σ => σ * Equiv.swap j j') (fun σ => σ * Equiv.swap j j')
  · intro σ hσ; exact mem_B_swap hj hj' hσ
  · intro σ hσ
    have := mem_B_swap hj' hj hσ
    rwa [Equiv.swap_comm] at this
  · intro σ _; exact mul_swap_swap σ j j'
  · intro σ _; exact mul_swap_swap σ j j'

/-- PROVED (helper). All positions are equally likely for the best. -/
lemma card_E_eq (k k' : Fin (n + 1)) : (E k).card = (E k').card := by
  apply card_nbij' (fun σ => σ * Equiv.swap k k') (fun σ => σ * Equiv.swap k k')
  · intro σ hσ
    simp only [E, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hσ ⊢
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right]; exact hσ
  · intro σ hσ
    simp only [E, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hσ ⊢
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]; exact hσ
  · intro σ _; exact mul_swap_swap σ k k'
  · intro σ _; exact mul_swap_swap σ k k'

/-- PROVED. The best is at a given position in exactly `n!` of the `(n + 1)!` orders. -/
theorem card_E (k : Fin (n + 1)) : (E k).card = n.factorial := by
  have h := card_eq_sum_card_fiberwise (s := (univ : Finset (Equiv.Perm (Fin (n + 1)))))
    (t := univ) (f := fun σ => σ.symm (Fin.last n)) (fun _ _ => mem_coe.mpr (mem_univ _))
  have hf : ∀ k' : Fin (n + 1),
      (univ.filter fun σ : Equiv.Perm (Fin (n + 1)) => σ.symm (Fin.last n) = k') = E k' := by
    intro k'; ext σ
    simp only [E, mem_filter, mem_univ, true_and, Equiv.symm_apply_eq]
    exact eq_comm
  simp only [hf, card_E_eq _ k, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
    Fintype.card_perm, Nat.factorial_succ] at h
  exact (Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n) h).symm

/-- PROVED (helper). The orders with the best at `k ≥ 1` split by where the best-before-`k`
sits. -/
lemma E_eq_biUnion {k : Fin (n + 1)} (hk : 0 < k.val) :
    E k = (univ.filter fun j : Fin (n + 1) => j.val < k.val).biUnion (B k) := by
  ext σ
  simp only [E, B, mem_filter, mem_univ, true_and, mem_biUnion]
  constructor
  · intro h
    obtain ⟨a, ha, hmax⟩ := exists_max_image (univ.filter fun i : Fin (n + 1) => i < k) σ
      ⟨⟨0, by omega⟩, mem_filter.mpr ⟨mem_univ _, Fin.lt_iff_val_lt_val.mpr hk⟩⟩
    simp only [mem_filter, mem_univ, true_and] at ha hmax
    exact ⟨a, ha, h, ha, fun i hi => hmax i hi⟩
  · rintro ⟨_, _, h, _⟩; exact h

/-- PROVED (helper). Distinct places for the best-before-`k` give disjoint sets. -/
lemma B_disjoint (k : Fin (n + 1)) (s : Finset (Fin (n + 1))) :
    (s : Set (Fin (n + 1))).PairwiseDisjoint (B k) := by
  intro j _ j' _ hne
  rw [Function.onFun, disjoint_left]
  intro σ h h'
  simp only [B, mem_filter, mem_univ, true_and] at h h'
  exact hne (σ.injective (le_antisymm (h'.2.2 j h.2.1) (h.2.2 j' h'.2.1)))

/-- PROVED. For `j < k`, `k · card (B k j) = n!`: the best-before-`k` is at `j` in a fraction
`1/k` of the orders with the best at `k`. -/
theorem card_B {k j : Fin (n + 1)} (hj : j < k) : k.val * (B k j).card = n.factorial := by
  have hk : 0 < k.val := lt_of_le_of_lt (Nat.zero_le _) hj
  rw [← card_E k, E_eq_biUnion hk, card_biUnion (B_disjoint k _)]
  rw [sum_congr rfl (fun j' hj' => card_B_eq (k := k) (j := j')
    (by simp only [mem_filter, mem_univ, true_and] at hj'; exact hj') hj)]
  rw [sum_const, smul_eq_mul, Fin.card_filter_val_lt, min_eq_right (by omega)]

/-- PROVED. For a cutoff `m ≥ 1`, the rule succeeds iff the best is at a position `k ≥ m` and
the best of the positions before `k` is among the first `m`. -/
theorem success_iff {m : ℕ} (hm : 1 ≤ m) (σ : Equiv.Perm (Fin (n + 1))) :
    Success m σ ↔ ∃ k : Fin (n + 1), m ≤ k.val ∧ ∃ j : Fin (n + 1), j.val < m ∧ σ ∈ B k j := by
  simp only [B, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨k, hmk, -, hfirst, htop⟩
    obtain ⟨a, ha, hmax⟩ := exists_max_image (univ.filter fun i : Fin (n + 1) => i < k) σ
      ⟨⟨0, by omega⟩,
        mem_filter.mpr ⟨mem_univ _, Fin.lt_iff_val_lt_val.mpr (show 0 < k.val by omega)⟩⟩
    simp only [mem_filter, mem_univ, true_and] at ha hmax
    refine ⟨k, hmk, a, ?_, htop, ha, hmax⟩
    by_contra hcon
    push Not at hcon
    apply hfirst a hcon ha
    intro i hi
    exact lt_of_le_of_ne (hmax i (hi.trans ha)) (fun e => hi.ne (σ.injective e))
  · rintro ⟨k, hmk, j, hjm, htop, hjk, hmax⟩
    refine ⟨k, hmk, fun i hi => ?_, fun j' hmj' hj'k hrec => ?_, htop⟩
    · rw [htop]
      exact lt_of_le_of_ne (Fin.le_last _) (fun e => hi.ne (σ.injective (e.trans htop.symm)))
    · have h1 := hrec j (by rw [Fin.lt_iff_val_lt_val]; omega)
      exact absurd (hmax j' hj'k) (not_le.mpr h1)

/-- PROVED (helper). Converting a sum over positions `k ≥ m` to a sum over `Ico m (n+1)`. -/
lemma sum_fin_filter (m : ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ (univ.filter fun k : Fin (n + 1) => m ≤ k.val), f k.val =
      ∑ j ∈ Ico m (n + 1), f j := by
  rw [sum_filter, Fin.sum_univ_eq_sum_range (fun j => if m ≤ j then f j else 0), ← sum_filter]
  congr 1; ext j; simp only [mem_filter, mem_range, mem_Ico]; omega

/-- BRIDGE (Lindley 1961). For `1 ≤ m ≤ n`, the probability over uniformly random orders that
the rule with cutoff `m` picks the best of `n + 1` candidates is `P(m)`. -/
theorem succProb_eq {m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) : succProb n m = P (n + 1) m := by
  have hS : (univ.filter (Success (n := n) m)) =
      (univ.filter fun k : Fin (n + 1) => m ≤ k.val).biUnion
        (fun k => (univ.filter fun j : Fin (n + 1) => j.val < m).biUnion (B k)) := by
    ext σ
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, success_iff hm]
  have hdisj : ((univ.filter fun k : Fin (n + 1) => m ≤ k.val) : Set (Fin (n + 1))).PairwiseDisjoint
      (fun k => (univ.filter fun j : Fin (n + 1) => j.val < m).biUnion (B k)) := by
    intro k _ k' _ hne
    rw [Function.onFun, disjoint_left]
    intro σ h h'
    simp only [mem_biUnion, B, mem_filter, mem_univ, true_and] at h h'
    obtain ⟨_, _, h1, _⟩ := h
    obtain ⟨_, _, h2, _⟩ := h'
    exact hne (σ.injective (h1.trans h2.symm))
  have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hinner : ∀ k ∈ (univ.filter fun k : Fin (n + 1) => m ≤ k.val),
      (((univ.filter fun j : Fin (n + 1) => j.val < m).biUnion (B k)).card : ℝ) =
        m * (n.factorial / k.val) := by
    intro k hk
    simp only [mem_filter, mem_univ, true_and] at hk
    have hkR : (0 : ℝ) < k.val := by exact_mod_cast (by omega : 0 < k.val)
    rw [card_biUnion (B_disjoint k _), Nat.cast_sum]
    rw [sum_congr rfl (g := fun _ => (n.factorial : ℝ) / k.val) (fun j hj => by
      simp only [mem_filter, mem_univ, true_and] at hj
      have := card_B (k := k) (j := j) (by rw [Fin.lt_iff_val_lt_val]; omega)
      rw [eq_div_iff hkR.ne']
      exact_mod_cast (by rw [mul_comm]; exact this))]
    rw [sum_const, Fin.card_filter_val_lt, min_eq_right (by omega), nsmul_eq_mul]
  unfold succProb P T
  rw [if_neg (by omega), hS, card_biUnion hdisj, Nat.cast_sum, sum_congr rfl hinner,
    sum_fin_filter (n := n) m (fun j => m * (n.factorial / (j : ℝ))), sum_div, mul_sum]
  apply sum_congr rfl
  intro k hk
  rw [Nat.factorial_succ]; push_cast
  field_simp

/-- PROVED. With no candidates passed over the rule takes the first, and succeeds with
probability `1/(n+1)`, matching `P(0)`. -/
theorem succProb_zero : succProb n 0 = P (n + 1) 0 := by
  have hS : (univ.filter (Success (n := n) 0)) = E 0 := by
    ext σ
    simp only [Success, E, mem_filter, mem_univ, true_and, zero_le, true_and]
    constructor
    · rintro ⟨j, -, hfirst, htop⟩
      rcases eq_or_ne j 0 with rfl | h
      · exact htop
      · exact absurd (fun i hi => absurd hi (Fin.not_lt_zero i))
          (hfirst 0 trivial (Fin.pos_iff_ne_zero.mpr h))
    · intro h
      exact ⟨0, fun i hi => absurd hi (Fin.not_lt_zero i),
        fun j' _ hj' => absurd hj' (Fin.not_lt_zero j'), h⟩
  unfold succProb P
  rw [if_pos rfl, hS, card_E, Nat.factorial_succ]
  have : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  push_cast
  field_simp

/-- BRIDGE (Lindley 1961). For `n ≥ 1` candidates beyond the first, the cutoff `m*` maximises
the success probability over uniformly random orders among all cutoffs `m ≤ n`. -/
theorem succProb_optimal (hn : 1 ≤ n) {m : ℕ} (hm : m ≤ n) :
    succProb n m ≤ succProb n (mstar (n + 1)) := by
  have hn2 : 2 ≤ n + 1 := by omega
  obtain ⟨h1, -, h3, -⟩ := mstar_spec hn2
  have hP : ∀ m', m' ≤ n → succProb n m' = P (n + 1) m' := by
    intro m' hm'
    rcases Nat.eq_zero_or_pos m' with rfl | hpos
    · exact succProb_zero
    · exact succProb_eq hpos hm'
  rw [hP m hm, hP _ (by omega)]
  exact mstar_isMax hn2 (by omega)

end

end Anthro.Rearing.SecretaryDerived
