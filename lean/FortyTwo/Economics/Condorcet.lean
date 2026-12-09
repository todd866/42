/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib

/-!
# The Condorcet jury theorem, and the correlated-voter caveat

`n` voters each vote on a question with a right answer. An outcome is the set `t` of voters who
vote correctly; a joint distribution is a function `μ` on these sets. The majority is correct
when more than half the voters are, `n < 2 |t|`; the *majority accuracy* of `μ` is the
probability of that event.

## Main results

* `iidProb_eq`: if voters are independent and each is correct with probability `p`, the
  probability of the outcome `t` is `p^|t| (1-p)^(n-|t|)`.
* `accuracy_iid`: for `n = 2m + 1` the majority accuracy is the binomial tail
  `∑_{k ≥ m+1} C(n,k) p^k (1-p)^(n-k)` (`majAcc p m`).
* `majAcc_succ_sub`: `majAcc p (m+1) - majAcc p m = C(2m+1, m) (p(1-p))^(m+1) (2p - 1)`.
* `condorcet_strictMono`: for `1/2 < p < 1`, accuracy strictly increases with the (odd) number
  of voters; `condorcet_tendsto_one`: for `1/2 < p ≤ 1`, it tends to `1`.
* `correlated_accuracy`: if voters are perfectly correlated (all right or all wrong together)
  and each is right with probability `p`, the majority is right with probability exactly `p`,
  for every `n ≥ 1`. Independence is what does the work in the jury theorem.

## References

* Marquis de Condorcet (1785), *Essai sur l'application de l'analyse à la probabilité des
  décisions rendues à la pluralité des voix*, Paris.
* B. Grofman, G. Owen and S. L. Feld (1983), "Thirteen theorems in search of the truth",
  *Theory and Decision* 15(3), 261–278 [verify: the increasing-in-n statement].
* K. K. Ladha (1992), "The Condorcet jury theorem, free speech, and correlated votes",
  *American Journal of Political Science* 36(3), 617–634 (on correlation).
-/

namespace FortyTwo.Economics.Condorcet

open Finset Filter Topology

/-- DEFINITION. Majority accuracy of a distribution `μ` on sets of correct voters. -/
def accuracy (n : ℕ) (μ : Finset (Fin n) → ℝ) : ℝ :=
  ∑ t : Finset (Fin n), if n < 2 * t.card then μ t else 0

/-- DEFINITION. Independent voters, each correct with probability `p`: the probability that
the set of correct voters is exactly `t`. -/
def iidProb (p : ℝ) (n : ℕ) (t : Finset (Fin n)) : ℝ := ∏ i, if i ∈ t then p else 1 - p

/-- PROVED (helper). The independent probability depends only on how many are correct. -/
lemma iidProb_eq (p : ℝ) (n : ℕ) (t : Finset (Fin n)) :
    iidProb p n t = p ^ t.card * (1 - p) ^ (n - t.card) := by
  unfold iidProb
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  congr 2
  · congr 1; ext i; simp
  · rw [Finset.filter_not, Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
    simp only [Finset.card_univ, Fintype.card_fin]
    congr 2; ext i; simp

/-- DEFINITION. The binomial upper tail `∑_{k ≥ j} C(n,k) p^k (1-p)^(n-k)`. -/
def tail (p : ℝ) (n j : ℕ) : ℝ :=
  ∑ k ∈ range (n + 1), if j ≤ k then (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) else 0

/-- DEFINITION. Majority accuracy with `2m + 1` independent voters. -/
def majAcc (p : ℝ) (m : ℕ) : ℝ := tail p (2 * m + 1) (m + 1)

/-- PROVED (helper). With `n = 2m + 1` independent voters, the majority accuracy is the
binomial tail. -/
theorem accuracy_iid (p : ℝ) (m : ℕ) :
    accuracy (2 * m + 1) (iidProb p (2 * m + 1)) = majAcc p m := by
  unfold accuracy majAcc tail
  simp_rw [iidProb_eq]
  rw [← Finset.powerset_univ]
  rw [Finset.sum_powerset_apply_card
    (f := fun k => if 2 * m + 1 < 2 * k then p ^ k * (1 - p) ^ (2 * m + 1 - k) else 0)]
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : m + 1 ≤ k
  · rw [if_pos (by omega), if_pos h]; ring
  · rw [if_neg (by omega), if_neg h, mul_zero]

/-- PROVED (helper). Conditioning on the last voter: `tail (n+1) (j+1) = p tail n j +
(1-p) tail n (j+1)`. -/
lemma tail_succ (p : ℝ) (n j : ℕ) :
    tail p (n + 1) (j + 1) = p * tail p n j + (1 - p) * tail p n (j + 1) := by
  unfold tail
  rw [Finset.sum_range_succ', if_neg (by omega), add_zero]
  have e1 : ∀ i ∈ range (n + 1),
      (if j + 1 ≤ i + 1 then
          ((n + 1).choose (i + 1) : ℝ) * p ^ (i + 1) * (1 - p) ^ (n + 1 - (i + 1))
        else 0) =
      p * (if j ≤ i then (n.choose i : ℝ) * p ^ i * (1 - p) ^ (n - i) else 0) +
        (if j ≤ i then (n.choose (i + 1) : ℝ) * p ^ (i + 1) * (1 - p) ^ (n - i) else 0) := by
    intro i _
    by_cases h : j ≤ i
    · rw [if_pos (by omega), if_pos h, if_pos h, Nat.choose_succ_succ', Nat.add_sub_add_right]
      push_cast; ring
    · rw [if_neg (by omega), if_neg h, if_neg h]; ring
  rw [Finset.sum_congr rfl e1, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  rw [Finset.mul_sum, Finset.sum_range_succ, Nat.choose_succ_self, Nat.cast_zero, zero_mul,
    zero_mul, ite_self, add_zero, Finset.sum_range_succ', if_neg (by omega), mul_zero, add_zero]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  by_cases h : j ≤ i
  · rw [if_pos h, if_pos (by omega)]
    have : n - i = n - (i + 1) + 1 := by omega
    rw [this, pow_succ]; ring
  · rw [if_neg h, if_neg (by omega), mul_zero]

/-- PROVED (helper). Consecutive tails differ by one binomial term. -/
lemma tail_sub_tail (p : ℝ) {n k : ℕ} (hk : k ≤ n) :
    tail p n k - tail p n (k + 1) = (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) := by
  unfold tail
  rw [← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single k]
  · rw [if_pos le_rfl, if_neg (by omega), sub_zero]
  · intro i _ hik
    by_cases h : k + 1 ≤ i
    · rw [if_pos (by omega), if_pos h, sub_self]
    · rw [if_neg (by omega), if_neg h, sub_self]
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h

/-- PROVED. Adding two voters changes majority accuracy by
`C(2m+1, m) (p(1-p))^(m+1) (2p - 1)`. -/
theorem majAcc_succ_sub (p : ℝ) (m : ℕ) :
    majAcc p (m + 1) - majAcc p m =
      ((2 * m + 1).choose m : ℝ) * (p * (1 - p)) ^ (m + 1) * (2 * p - 1) := by
  unfold majAcc
  have h1 : tail p (2 * (m + 1) + 1) (m + 1 + 1) =
      p * tail p (2 * m + 2) (m + 1) + (1 - p) * tail p (2 * m + 2) (m + 2) := by
    rw [show 2 * (m + 1) + 1 = (2 * m + 2) + 1 by ring]; exact tail_succ p _ _
  have h2 : tail p (2 * m + 2) (m + 1) =
      p * tail p (2 * m + 1) m + (1 - p) * tail p (2 * m + 1) (m + 1) := tail_succ p _ _
  have h3 : tail p (2 * m + 2) (m + 2) =
      p * tail p (2 * m + 1) (m + 1) + (1 - p) * tail p (2 * m + 1) (m + 2) := tail_succ p _ _
  have h4 := tail_sub_tail p (n := 2 * m + 1) (k := m) (by omega)
  have h5 := tail_sub_tail p (n := 2 * m + 1) (k := m + 1) (by omega)
  rw [show 2 * m + 1 - m = m + 1 by omega] at h4
  rw [show 2 * m + 1 - (m + 1) = m by omega, Nat.choose_symm_half] at h5
  rw [h1, h2, h3, mul_pow]
  linear_combination p ^ 2 * h4 - (1 - p) ^ 2 * h5

/-- BRIDGE (Condorcet 1785; increasing form as in Grofman, Owen and Feld 1983 [verify]),
proved here. With independent voters each correct with probability `1/2 < p < 1`, majority
accuracy strictly increases in the odd number of voters `2m + 1`. -/
theorem condorcet_strictMono {p : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1) :
    StrictMono (fun m => accuracy (2 * m + 1) (iidProb p (2 * m + 1))) := by
  refine strictMono_nat_of_lt_succ fun m => ?_
  simp only [accuracy_iid]
  have := majAcc_succ_sub p m
  have hc : (0 : ℝ) < ((2 * m + 1).choose m : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have hq : 0 < p * (1 - p) := mul_pos (by linarith) (by linarith)
  have : 0 < ((2 * m + 1).choose m : ℝ) * (p * (1 - p)) ^ (m + 1) * (2 * p - 1) :=
    mul_pos (mul_pos hc (pow_pos hq _)) (by linarith)
  linarith

/-- PROVED (helper). The tail from `0` is the whole binomial sum, `1`. -/
lemma tail_zero (p : ℝ) (n : ℕ) : tail p n 0 = 1 := by
  unfold tail
  simp only [zero_le, ite_true]
  have h := add_pow p (1 - p) n
  rw [show p + (1 - p) = 1 by ring, one_pow] at h
  refine Eq.trans ?_ h.symm
  exact Finset.sum_congr rfl fun k _ => by ring

/-- PROVED (helper). For `1/2 ≤ p ≤ 1` and `k ≤ m ≤ n`, `p^k (1-p)^(n-k) ≤ p^m (1-p)^(n-m)`. -/
lemma term_mono {p : ℝ} (hp : 1 / 2 ≤ p) (hp1 : p ≤ 1) {n k m : ℕ} (hkm : k ≤ m) (hmn : m ≤ n) :
    p ^ k * (1 - p) ^ (n - k) ≤ p ^ m * (1 - p) ^ (n - m) := by
  induction m, hkm using Nat.le_induction with
  | base => exact le_rfl
  | succ m hkm ih =>
    refine (ih (by omega)).trans ?_
    have : n - m = n - (m + 1) + 1 := by omega
    rw [this, pow_succ, pow_succ]
    have h0 : 0 ≤ p ^ m * (1 - p) ^ (n - (m + 1)) :=
      mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)
    nlinarith

/-- PROVED (helper). `1 - majAcc p m ≤ 2 (4 p (1-p))^m` for `1/2 ≤ p ≤ 1`. -/
lemma one_sub_majAcc_le {p : ℝ} (hp : 1 / 2 ≤ p) (hp1 : p ≤ 1) (m : ℕ) :
    1 - majAcc p m ≤ 2 * (4 * (p * (1 - p))) ^ m := by
  have hq0 : 0 ≤ 1 - p := by linarith
  have hp0 : 0 ≤ p := by linarith
  have e : 1 - majAcc p m =
      ∑ k ∈ range (2 * m + 2),
        if k < m + 1 then ((2 * m + 1).choose k : ℝ) * p ^ k * (1 - p) ^ (2 * m + 1 - k)
        else 0 := by
    rw [show (1 : ℝ) - majAcc p m = tail p (2 * m + 1) 0 - majAcc p m by rw [tail_zero]]
    unfold majAcc tail
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h : k < m + 1
    · rw [if_pos (Nat.zero_le _), if_neg (by omega), if_pos h, sub_zero]
    · rw [if_pos (Nat.zero_le _), if_pos (by omega), if_neg h, sub_self]
  rw [e]
  have hb : ∀ k ∈ range (2 * m + 2),
      (if k < m + 1 then ((2 * m + 1).choose k : ℝ) * p ^ k * (1 - p) ^ (2 * m + 1 - k) else 0)
        ≤ ((2 * m + 1).choose k : ℝ) * (p * (1 - p)) ^ m := by
    intro k _
    split_ifs with h
    · rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      refine (term_mono hp hp1 (n := 2 * m + 1) (by omega : k ≤ m) (by omega)).trans ?_
      rw [show 2 * m + 1 - m = m + 1 by omega, pow_succ, mul_pow]
      have : 0 ≤ p ^ m * (1 - p) ^ m := mul_nonneg (pow_nonneg hp0 _) (pow_nonneg hq0 _)
      nlinarith
    · exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (mul_nonneg hp0 hq0) _)
  refine (Finset.sum_le_sum hb).trans (le_of_eq ?_)
  rw [← Finset.sum_mul]
  have hs : (∑ k ∈ range (2 * m + 1 + 1), ((2 * m + 1).choose k : ℝ)) = 2 ^ (2 * m + 1) := by
    exact_mod_cast Nat.sum_range_choose (2 * m + 1)
  rw [hs]
  simp only [mul_pow]
  rw [pow_succ, pow_mul]
  ring

/-- BRIDGE (Condorcet 1785), proved here. With independent voters each correct with
probability `1/2 < p ≤ 1`, majority accuracy tends to `1` as the odd number of voters grows. -/
theorem condorcet_tendsto_one {p : ℝ} (hp : 1 / 2 < p) (hp1 : p ≤ 1) :
    Tendsto (fun m => accuracy (2 * m + 1) (iidProb p (2 * m + 1))) atTop (𝓝 1) := by
  simp only [accuracy_iid]
  have hr0 : 0 ≤ 4 * (p * (1 - p)) := by nlinarith
  have hr1 : 4 * (p * (1 - p)) < 1 := by nlinarith
  have hlim : Tendsto (fun m : ℕ => 1 - 2 * (4 * (p * (1 - p))) ^ m) atTop (𝓝 1) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul 2
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlim tendsto_const_nhds
    (fun m => by have := one_sub_majAcc_le hp.le hp1 m; simp only; linarith) (fun m => ?_)
  -- accuracy is at most the whole sum, `1`
  simp only
  refine le_trans ?_ (le_of_eq (tail_zero p (2 * m + 1)))
  unfold majAcc tail
  refine Finset.sum_le_sum fun k _ => ?_
  rw [if_pos (Nat.zero_le _)]
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) _))
      (pow_nonneg (by linarith) _)

/-! ### The correlated-voter caveat -/

/-- DEFINITION. Perfectly correlated voters: all correct with probability `p`, all wrong
with probability `1 - p`. -/
def perfectlyCorrelated (p : ℝ) (n : ℕ) (t : Finset (Fin n)) : ℝ :=
  if t = univ then p else if t = ∅ then 1 - p else 0

/-- PROVED (helper). For `n ≥ 1`, the perfectly correlated distribution is a probability
distribution in which each voter is correct with probability `p`. -/
lemma perfectlyCorrelated_spec (p : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (∑ t, perfectlyCorrelated p n t = 1) ∧
      ∀ i, ∑ t, (if i ∈ t then perfectlyCorrelated p n t else 0) = p := by
  have hne : (univ : Finset (Fin n)) ≠ ∅ := by
    rw [← Finset.nonempty_iff_ne_empty]; exact ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  constructor
  · rw [← Finset.sum_subset (Finset.subset_univ {univ, ∅})]
    · rw [Finset.sum_pair hne]; simp [perfectlyCorrelated, Ne.symm hne]
    · intro t _ ht
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
      simp [perfectlyCorrelated, ht.1, ht.2]
  · intro i
    rw [Finset.sum_eq_single univ]
    · simp [perfectlyCorrelated]
    · intro t _ ht
      by_cases hi : i ∈ t
      · have : t ≠ ∅ := Finset.ne_empty_of_mem hi
        simp [perfectlyCorrelated, ht, this]
      · simp [hi]
    · simp

/-- PROVED (the correlated-voter caveat). If the joint distribution puts all its weight on
"everyone right" and "everyone wrong", and each voter is right with probability `p`, then the
majority is right with probability exactly `p`, for every number of voters `n ≥ 1`. -/
theorem correlated_accuracy {p : ℝ} {n : ℕ} (hn : 1 ≤ n) (μ : Finset (Fin n) → ℝ)
    (hsupp : ∀ t, t ≠ univ → t ≠ ∅ → μ t = 0)
    (hmarg : ∀ i, ∑ t, (if i ∈ t then μ t else 0) = p) : accuracy n μ = p := by
  have hne : (univ : Finset (Fin n)) ≠ ∅ := by
    rw [← Finset.nonempty_iff_ne_empty]; exact ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hu : accuracy n μ = μ univ := by
    unfold accuracy
    rw [Finset.sum_eq_single univ]
    · rw [if_pos (by simp; omega)]
    · intro t _ ht
      by_cases he : t = ∅
      · subst he; simp
      · rw [hsupp t ht he, ite_self]
    · simp
  have hm : ∑ t, (if (⟨0, hn⟩ : Fin n) ∈ t then μ t else 0) = μ univ := by
    rw [Finset.sum_eq_single univ]
    · simp
    · intro t _ ht
      by_cases he : t = ∅
      · subst he; simp
      · rw [hsupp t ht he, ite_self]
    · simp
  rw [hu, ← hm, hmarg]

end FortyTwo.Economics.Condorcet
