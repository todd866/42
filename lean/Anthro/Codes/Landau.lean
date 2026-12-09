/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Tactic

/-!
# Linear dominance from pairwise contests: Landau's `h`

Landau (1951, *On dominance relations and the structure of … societies: I. Effect of
inherent characteristics* [title abridged], Bulletin of Mathematical Biophysics 13, 1–19
[verify]; cited for the index, applied here to human groups); Kendall & Babington Smith (1940, *On the method of
paired comparisons*, Biometrika 31, 324–345 [verify]) for the count of cyclic triads.

## Model (DEFINITION)

A tournament on `n` people: for every pair exactly one wins (`beats`). The score of `i` is the
number of people `i` beats. Landau's index is

  `h = 12 / (n³ - n) · ∑ᵢ (sᵢ - (n - 1)/2)²`.

## Main results

* `sum_score` (BRIDGE): scores sum to `n (n - 1) / 2`.
* `three_Q_add_cyclic` (BRIDGE, Kendall–Babington Smith): with `Q = ∑ sᵢ (sᵢ - 1)` and
  `C = ∑ cyc`, `3 Q + C = n (n - 1)(n - 2)`. `cyc` is `1` on all six orderings of a cyclic
  triad, so `C = 6 c` with `c` the number of circular triads, and this is the usual
  `c = n (n - 1)(n - 2)/6 - Q/2`.
* `landau_nonneg`, `landau_le_one` (BRIDGE): `0 ≤ h ≤ 1` for `n ≥ 2`.
* `landau_eq_one_iff` (BRIDGE): `h = 1` iff the tournament is transitive (a linear order).
* `transitive_beats_iff_score` (BRIDGE): in a transitive tournament, `i` beats `j` iff
  `sⱼ < sᵢ`; so the score function determines a transitive tournament
  (`transitive_ext_of_score`, PROVED). For non-transitive tournaments this fails (reversing a cyclic
  triple keeps every score); that is not formalised here.
-/

namespace Anthro.Codes.Landau

open Finset

noncomputable section

/-- DEFINITION. A tournament: irreflexive, asymmetric, and complete on distinct pairs. -/
structure Tournament (n : ℕ) where
  beats : Fin n → Fin n → Bool
  irrefl : ∀ i, beats i i = false
  asymm : ∀ i j, beats i j = true → beats j i = false
  total : ∀ i j, i ≠ j → beats i j = true ∨ beats j i = true

variable {n : ℕ} (T : Tournament n)

namespace Tournament

/-- DEFINITION. Indicator that `i` beats `j`. -/
def ind (i j : Fin n) : ℝ := if T.beats i j then 1 else 0

/-- DEFINITION. Score: number of people `i` beats. -/
def score (i : Fin n) : ℝ := ∑ j, T.ind i j

/-- DEFINITION. Transitivity: the tournament is a linear order. -/
def IsTransitive : Prop := ∀ i j k, T.beats i j = true → T.beats j k = true → T.beats i k = true

/-- DEFINITION. `i → j → k → i` is a cyclic triple. -/
def Cyclic (i j k : Fin n) : Prop :=
  T.beats i j = true ∧ T.beats j k = true ∧ T.beats k i = true

/-- PROVED (helper). -/
lemma flip {i j : Fin n} (h : i ≠ j) : T.beats j i = !T.beats i j := by
  rcases T.total i j h with h1 | h1
  · rw [h1, T.asymm i j h1]; rfl
  · rw [h1, T.asymm j i h1]; rfl

/-- PROVED (helper). -/
lemma ind_add (i j : Fin n) : T.ind i j + T.ind j i = if i = j then 0 else 1 := by
  by_cases h : i = j
  · subst h; simp [ind, T.irrefl]
  · rw [ite_eq_right h]
    unfold ind
    rw [T.flip h]
    cases T.beats i j <;> simp

/-- PROVED (helper). -/
lemma sum_ne_one (i : Fin n) : ∑ j : Fin n, (if i = j then (0 : ℝ) else 1) = n - 1 := by
  have : ∀ j : Fin n, (if i = j then (0 : ℝ) else 1) = 1 - if i = j then 1 else 0 := by
    intro j; split_ifs <;> ring
  simp_rw [this]
  rw [sum_sub_distrib, sum_ite_eq univ i]
  simp

/-- BRIDGE. Scores sum to `n (n - 1) / 2`. -/
theorem sum_score : ∑ i, T.score i = n * (n - 1) / 2 := by
  have h2 : 2 * ∑ i, T.score i = ∑ i, ∑ j, (T.ind i j + T.ind j i) := by
    unfold score
    simp_rw [sum_add_distrib]
    rw [sum_comm (f := fun i j => T.ind j i)]
    ring
  simp_rw [T.ind_add, sum_ne_one] at h2
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  linarith

/-- DEFINITION. Ordered pairs of distinct people both beaten by `i`. -/
def G (i j k : Fin n) : ℝ := if j = k then 0 else T.ind i j * T.ind i k

/-- PROVED (helper). -/
lemma ind_sq (i j : Fin n) : T.ind i j * T.ind i j = T.ind i j := by
  unfold ind; split_ifs <;> norm_num

/-- PROVED (helper). -/
lemma score_sq_sub (i : Fin n) : T.score i ^ 2 - T.score i = ∑ j, ∑ k, T.G i j k := by
  have e : ∀ j k, T.G i j k =
      T.ind i j * T.ind i k - if j = k then T.ind i j * T.ind i k else 0 := by
    intro j k; unfold G; split_ifs <;> ring
  simp_rw [e, sum_sub_distrib, sum_ite_eq univ]
  simp only [mem_univ, ite_true]
  unfold score
  rw [sq, sum_mul_sum]
  simp_rw [T.ind_sq]

/-- DEFINITION. Indicator of three distinct people. -/
def D (i j k : Fin n) : ℝ := if i = j ∨ j = k ∨ i = k then 0 else 1

open scoped Classical in
/-- DEFINITION. Indicator that the distinct triple `(i, j, k)` is cyclic in either direction. -/
def cyc (i j k : Fin n) : ℝ :=
  if (i ≠ j ∧ j ≠ k ∧ i ≠ k) ∧ (T.Cyclic i j k ∨ T.Cyclic i k j) then 1 else 0

/-- PROVED (helper). Every distinct triple has exactly one person beating the other two,
unless it is cyclic. -/
lemma source_count (i j k : Fin n) : T.G i j k + T.G j k i + T.G k i j + T.cyc i j k = D i j k := by
  by_cases hij : i = j
  · subst hij; simp [G, D, cyc, ind, T.irrefl]
  by_cases hjk : j = k
  · subst hjk; simp [G, D, cyc, ind, T.irrefl]
  by_cases hik : i = k
  · subst hik; simp [G, D, cyc, ind, T.irrefl]
  have f1 := T.flip hij
  have f2 := T.flip hjk
  have f3 := T.flip hik
  unfold G D cyc Cyclic ind
  simp only [hij, hjk, hik, Ne.symm hik, f1, f2, f3, ite_false, false_or]
  cases T.beats i j <;> cases T.beats j k <;> cases T.beats i k <;> simp [hij, hjk, hik]

/-- PROVED (helper). -/
lemma sum_D : ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, D i j k = n * (n - 1) * (n - 2) := by
  have e : ∀ i j k : Fin n, D i j k =
      if i = j then 0 else 1 - (if j = k then 1 else 0) - (if i = k then 1 else 0) := by
    intro i j k; unfold D
    by_cases h1 : i = j <;> by_cases h2 : j = k <;> by_cases h3 : i = k <;> simp_all
  simp_rw [e]
  have inner : ∀ i j : Fin n, ∑ k : Fin n,
      (if i = j then (0 : ℝ) else 1 - (if j = k then 1 else 0) - (if i = k then 1 else 0)) =
      if i = j then 0 else (n : ℝ) - 2 := by
    intro i j
    split_ifs with h
    · simp
    · rw [sum_sub_distrib, sum_sub_distrib, sum_ite_eq univ j, sum_ite_eq univ i]
      simp; ring
  simp_rw [inner]
  have : ∀ i : Fin n, ∑ j : Fin n, (if i = j then (0 : ℝ) else (n : ℝ) - 2) =
      ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
    intro i
    have h := sum_ne_one i
    rw [← h, sum_mul]
    exact sum_congr rfl fun j _ => by split_ifs <;> ring
  simp_rw [this]
  simp; ring

/-- DEFINITION. `Q = ∑ᵢ sᵢ (sᵢ - 1)`. -/
def Q : ℝ := ∑ i, (T.score i ^ 2 - T.score i)

/-- BRIDGE (Kendall & Babington Smith 1940). `3 Q + C = n (n - 1)(n - 2)`, with `C = ∑ cyc`
six times the number `c` of circular triads (`cyc` counts all six orderings of each); that is,
`c = n (n - 1)(n - 2)/6 - Q/2`. -/
theorem three_Q_add_cyclic :
    3 * T.Q + ∑ i, ∑ j, ∑ k, T.cyc i j k = n * (n - 1) * (n - 2) := by
  rw [← sum_D]
  simp_rw [← T.source_count]
  simp only [sum_add_distrib]
  have r1 : ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, T.G j k i = ∑ i, ∑ j, ∑ k, T.G i j k := by
    rw [sum_comm]; refine sum_congr rfl fun j _ => ?_; rw [sum_comm]
  have r2 : ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, T.G k i j = ∑ i, ∑ j, ∑ k, T.G i j k := by
    rw [← r1]
    rw [sum_comm]; refine sum_congr rfl fun j _ => ?_; rw [sum_comm]
  rw [r1, r2]
  unfold Q
  simp_rw [T.score_sq_sub]
  ring

/-- PROVED (helper). -/
lemma cyc_nonneg (i j k : Fin n) : 0 ≤ T.cyc i j k := by unfold cyc; split_ifs <;> norm_num

/-- PROVED (helper). `3 Q ≤ n (n - 1)(n - 2)`. -/
lemma three_Q_le : 3 * T.Q ≤ n * (n - 1) * (n - 2) := by
  have := T.three_Q_add_cyclic
  have : 0 ≤ ∑ i, ∑ j, ∑ k, T.cyc i j k :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => sum_nonneg fun k _ => T.cyc_nonneg i j k
  linarith

/-- PROVED (helper). Transitive iff no distinct cyclic triple. -/
lemma transitive_iff_no_cyclic :
    T.IsTransitive ↔ ∀ i j k : Fin n, ¬ T.Cyclic i j k := by
  constructor
  · rintro h i j k ⟨h1, h2, h3⟩
    have := h i j k h1 h2
    rw [T.asymm i k this] at h3
    exact Bool.false_ne_true h3
  · intro h i j k h1 h2
    have hik : i ≠ k := by
      rintro rfl; rw [T.asymm i j h1] at h2; exact Bool.false_ne_true h2
    rcases T.total i k hik with h3 | h3
    · exact h3
    · exact absurd ⟨h1, h2, h3⟩ (h i j k)

/-- PROVED (helper). -/
lemma transitive_iff_cyc_zero :
    T.IsTransitive ↔ ∑ i, ∑ j, ∑ k, T.cyc i j k = 0 := by
  rw [transitive_iff_no_cyclic]
  have hn := T.cyc_nonneg
  simp only [sum_eq_zero_iff_of_nonneg
      (fun i _ => sum_nonneg fun j _ => sum_nonneg fun k _ => hn i j k),
    sum_eq_zero_iff_of_nonneg (fun j _ => sum_nonneg fun k _ => hn _ j k),
    sum_eq_zero_iff_of_nonneg (fun k _ => hn _ _ k), mem_univ, true_implies]
  constructor
  · intro h i j k
    unfold cyc
    rw [ite_eq_right]
    rintro ⟨-, hc | hc⟩
    · exact h i j k hc
    · exact h i k j hc
  · intro h i j k hc
    have hij : i ≠ j := by rintro rfl; have := hc.1; simp [T.irrefl] at this
    have hjk : j ≠ k := by rintro rfl; have := hc.2.1; simp [T.irrefl] at this
    have hik : i ≠ k := by rintro rfl; have := hc.2.2; simp [T.irrefl] at this
    have := h i j k
    unfold cyc at this
    rw [ite_eq_left ⟨⟨hij, hjk, hik⟩, Or.inl hc⟩] at this
    exact one_ne_zero this

end Tournament

/-- DEFINITION. Landau's index of a score vector on `n` people. -/
def landau (n : ℕ) (s : Fin n → ℝ) : ℝ :=
  12 / ((n : ℝ) ^ 3 - n) * ∑ i, (s i - ((n : ℝ) - 1) / 2) ^ 2

/-- PROVED (helper). -/
lemma denom_pos {n : ℕ} (hn : 2 ≤ n) : 0 < (n : ℝ) ^ 3 - n := by
  have : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have e : (n : ℝ) ^ 3 - n = n * ((n - 1) * (n + 1)) := by ring
  rw [e]
  exact mul_pos (by linarith) (mul_pos (by linarith) (by linarith))

/-- BRIDGE. Landau's index is non-negative (`n ≥ 2`). -/
theorem landau_nonneg {n : ℕ} (hn : 2 ≤ n) (s : Fin n → ℝ) : 0 ≤ landau n s :=
  mul_nonneg (div_nonneg (by norm_num) (denom_pos hn).le) (sum_nonneg fun i _ => sq_nonneg _)

namespace Tournament

/-- PROVED (helper). -/
lemma sum_dev_sq :
    ∑ i, (T.score i - ((n : ℝ) - 1) / 2) ^ 2 = T.Q + n * (n - 1) / 2 - n * (n - 1) ^ 2 / 4 := by
  have e : ∀ i, (T.score i - ((n : ℝ) - 1) / 2) ^ 2 =
      (T.score i ^ 2 - T.score i) + (2 - (n : ℝ)) * T.score i + ((n : ℝ) - 1) ^ 2 / 4 := by
    intro i; ring
  rw [sum_congr rfl fun i _ => e i, sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul, T.sum_score]
  unfold Q
  ring

/-- PROVED (helper). -/
lemma landau_eq (hn : 2 ≤ n) :
    landau n T.score - 1 = 4 * (3 * T.Q - n * (n - 1) * (n - 2)) / ((n : ℝ) ^ 3 - n) := by
  unfold landau
  rw [T.sum_dev_sq]
  have h := (denom_pos hn).ne'
  set d := (n : ℝ) ^ 3 - n with hd
  set X := T.Q + n * (n - 1) / 2 - n * (n - 1) ^ 2 / 4
  have h12 : 12 / d * X * d = 12 * X := by field_simp
  rw [eq_div_iff h, sub_mul, h12, hd]
  ring

/-- BRIDGE (Landau 1951). `h ≤ 1` (`n ≥ 2`). -/
theorem landau_le_one (hn : 2 ≤ n) : landau n T.score ≤ 1 := by
  have h := T.landau_eq hn
  have : 4 * (3 * T.Q - n * (n - 1) * (n - 2)) / ((n : ℝ) ^ 3 - n) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith [T.three_Q_le]) (denom_pos hn).le
  linarith

/-- BRIDGE (Landau 1951). `h = 1` iff the tournament is transitive (`n ≥ 2`). -/
theorem landau_eq_one_iff (hn : 2 ≤ n) : landau n T.score = 1 ↔ T.IsTransitive := by
  rw [T.transitive_iff_cyc_zero]
  have h := T.landau_eq hn
  have hc := T.three_Q_add_cyclic
  have hd := (denom_pos hn).ne'
  constructor
  · intro h1
    rw [h1, sub_self, eq_comm, div_eq_zero_iff] at h
    rcases h with h | h
    · linarith
    · exact absurd h hd
  · intro h0
    have : 3 * T.Q - n * (n - 1) * (n - 2) = 0 := by linarith
    rw [this, mul_zero, zero_div] at h
    linarith

/-- BRIDGE. In a transitive tournament, `i` beats `j` iff `j`'s score is lower. -/
theorem transitive_beats_iff_score (hT : T.IsTransitive) (i j : Fin n) :
    T.beats i j = true ↔ T.score j < T.score i := by
  have key : ∀ a b, T.beats a b = true → T.score b < T.score a := by
    intro a b hab
    unfold score
    apply sum_lt_sum
    · intro k _
      unfold ind
      by_cases hbk : T.beats b k = true
      · rw [ite_eq_left hbk, ite_eq_left (hT a b k hab hbk)]
      · rw [ite_eq_right hbk]; split_ifs <;> norm_num
    · refine ⟨b, mem_univ _, ?_⟩
      unfold ind; rw [T.irrefl, ite_eq_left hab]; norm_num
  refine ⟨key i j, fun h => ?_⟩
  by_cases hij : i = j
  · subst hij; exact absurd h (lt_irrefl _)
  rcases T.total i j hij with h1 | h1
  · exact h1
  · exact absurd (key j i h1) (not_lt.mpr h.le)

/-- PROVED. Two transitive tournaments with the same scores are equal. -/
theorem transitive_ext_of_score (T' : Tournament n) (hT : T.IsTransitive)
    (hT' : T'.IsTransitive) (hs : ∀ i, T.score i = T'.score i) (i j : Fin n) :
    T.beats i j = T'.beats i j := by
  have h1 := T.transitive_beats_iff_score hT i j
  have h2 := T'.transitive_beats_iff_score hT' i j
  rw [hs, hs] at h1
  cases hb : T.beats i j <;> cases hb' : T'.beats i j <;>
    first | (simp_all; done) | (simp_all; linarith)

end Tournament

end

end Anthro.Codes.Landau
