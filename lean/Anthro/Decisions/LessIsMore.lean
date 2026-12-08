/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Unification.Anthro.ErrorManagement

/-!
# The recognition heuristic: derivation of the accuracy formula and exact less-is-more

Model (D. G. Goldstein, G. Gigerenzer (2002), *Models of ecological rationality: The
recognition heuristic*, Psychological Review **109**(1), 75–90). A reference class of
`N ≥ 2` objects; the agent recognises a set `S` of `n` of them. On a pair of distinct
objects the agent is correct with probability

* `α` (recognition validity) if exactly one object is recognised (it picks that one),
* `1 / 2` if neither is recognised (it guesses),
* `β` (knowledge validity) if both are recognised (it uses further knowledge).

Upstream `Unification.Anthro.ErrorManagement.recognitionAccuracy` writes down the
closed-form accuracy as a definition and proves the `n = N - 1` comparison and the
continuous optimum. This module adds:

* `pairAverage_eq_recognitionAccuracy` (BRIDGE: Goldstein & Gigerenzer 2002): the closed form *is* the average of
  the per-pair success probabilities over all ordered pairs of distinct objects, for
  every recognised set `S` with `S.card = n`. The formula is derived, not assumed.
* `accuracy_step` (PROVED): the exact increment
  `f (n + 1) - f n = (2α(N - 2n - 1) - (N - n - 1) + 2βn) / (N (N - 1))`.
* `accuracy_monotone_iff` (PROVED): accuracy is nondecreasing in the number of
  recognised objects on `0, …, N` if and only if `1 / 2 ≤ α` and `α ≤ β`.
* `less_is_more_iff_of_valid_recognition` (PROVED): if recognition is at least as good
  as chance (`1 / 2 ≤ α`), accuracy fails to be nondecreasing in `n` if and only if
  `β < α`.
* `exists_beats_full_iff` (PROVED): some partial recognition `n < N` strictly beats
  full recognition if and only if `β < α` or `β < 1 / 2`.

Goldstein and Gigerenzer state the less-is-more condition as `α > β` under their
assumption that both validities exceed chance [verify exact wording]. The two last
theorems give the exact boundary without that assumption: when `β < 1 / 2` partial
recognition beats full recognition whatever `α` is (at `n = 0` the agent guesses and
gets `1 / 2 > β`); when `α < 1 / 2` accuracy is not monotone even if `α ≤ β`.
-/

namespace Unification.Anthro.Decisions.LessIsMore

open Finset Unification.Anthro.ErrorManagement
open scoped BigOperators

noncomputable section

/-- DEFINITION. Probability that the recognition heuristic answers the pair `(i, j)`
correctly, given the recognised set `S`. -/
def pairCorrect {N : ℕ} (α β : ℝ) (S : Finset (Fin N)) (i j : Fin N) : ℝ :=
  if i ∈ S then (if j ∈ S then β else α) else (if j ∈ S then α else 1 / 2)

/-- DEFINITION. Average success over all ordered pairs of distinct objects. -/
def pairAverage {N : ℕ} (α β : ℝ) (S : Finset (Fin N)) : ℝ :=
  (∑ p ∈ (univ : Finset (Fin N)).offDiag, pairCorrect α β S p.1 p.2) /
    ((N : ℝ) * ((N : ℝ) - 1))

lemma sum_ite_mem_const {N : ℕ} (S : Finset (Fin N)) (x y : ℝ) :
    ∑ j : Fin N, (if j ∈ S then x else y) = (S.card : ℝ) * x + ((N : ℝ) - S.card) * y := by
  rw [Finset.sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have h1 : (univ : Finset (Fin N)).filter (fun j => j ∈ S) = S := by
    ext j; simp
  have h2 : ((univ : Finset (Fin N)).filter (fun j => j ∉ S)).card = N - S.card := by
    rw [Finset.filter_not, h1, card_sdiff_of_subset (subset_univ S), card_univ,
      Fintype.card_fin]
  rw [h1, h2, Nat.cast_sub (by simpa using S.card_le_univ)]

lemma sum_offDiag_eq {N : ℕ} (f : Fin N → Fin N → ℝ) :
    ∑ p ∈ (univ : Finset (Fin N)).offDiag, f p.1 p.2 =
      ∑ i : Fin N, ∑ j : Fin N, f i j - ∑ i : Fin N, f i i := by
  have hU : (univ : Finset (Fin N)).diag ∪ (univ : Finset (Fin N)).offDiag =
      univ ×ˢ univ := Finset.diag_union_offDiag _
  have hD : Disjoint (univ : Finset (Fin N)).diag (univ : Finset (Fin N)).offDiag :=
    Finset.disjoint_diag_offDiag _
  have hsum := Finset.sum_union hD (f := fun p => f p.1 p.2)
  rw [hU, Finset.sum_product] at hsum
  have hdiag : ∑ p ∈ (univ : Finset (Fin N)).diag, f p.1 p.2 = ∑ i : Fin N, f i i := by
    rw [Finset.diag, Finset.sum_map]
    rfl
  rw [hdiag] at hsum
  linarith

/-- BRIDGE (Goldstein & Gigerenzer 2002). The accuracy formula, derived: for every recognised set
`S` of size `n`, averaging the per-pair success probability over all ordered pairs of
distinct objects gives `recognitionAccuracy N α β n`. -/
theorem pairAverage_eq_recognitionAccuracy {N : ℕ} (α β : ℝ) (S : Finset (Fin N)) :
    pairAverage α β S = recognitionAccuracy N α β S.card := by
  unfold pairAverage recognitionAccuracy
  congr 1
  rw [sum_offDiag_eq]
  have hrow : ∀ i : Fin N, ∑ j : Fin N, pairCorrect α β S i j =
      if i ∈ S then (S.card : ℝ) * β + ((N : ℝ) - S.card) * α
      else (S.card : ℝ) * α + ((N : ℝ) - S.card) * (1 / 2) := by
    intro i
    unfold pairCorrect
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceIte]; exact sum_ite_mem_const S β α
    · simp only [hi, ↓reduceIte]; exact sum_ite_mem_const S α (1 / 2)
  have hdiag : ∀ i : Fin N, pairCorrect α β S i i = if i ∈ S then β else 1 / 2 := by
    intro i; unfold pairCorrect; by_cases hi : i ∈ S <;> simp [hi]
  simp_rw [hrow, hdiag]
  rw [sum_ite_mem_const, sum_ite_mem_const]
  ring

/-- PROVED. Exact one-step increment of recognition-heuristic accuracy. -/
theorem accuracy_step {N : ℕ} (α β : ℝ) (n : ℕ) :
    recognitionAccuracy N α β (n + 1) - recognitionAccuracy N α β n =
      (2 * α * ((N : ℝ) - 2 * n - 1) - ((N : ℝ) - n - 1) + 2 * β * n) /
        ((N : ℝ) * ((N : ℝ) - 1)) := by
  unfold recognitionAccuracy
  rw [← sub_div]
  congr 1
  push_cast
  ring

/-- The increment numerator is affine in `n`: `(N - 1) D(n) = (N - 1 - n) D(0) + n D(N - 1)`. -/
lemma step_affine (N α β n : ℝ) :
    (N - 1) * (2 * α * (N - 2 * n - 1) - (N - n - 1) + 2 * β * n) =
      (N - 1 - n) * ((2 * α - 1) * (N - 1)) + n * ((N - 1) * (2 * β - 2 * α)) := by
  ring

lemma step_sign {N : ℕ} (hN : 2 ≤ N) (α β : ℝ) (n : ℕ) :
    0 ≤ recognitionAccuracy N α β (n + 1) - recognitionAccuracy N α β n ↔
      0 ≤ 2 * α * ((N : ℝ) - 2 * n - 1) - ((N : ℝ) - n - 1) + 2 * β * n := by
  rw [accuracy_step]
  have hden := denom_pos_of_two_le hN
  exact ⟨fun h => by
    have := mul_nonneg h hden.le
    rwa [div_mul_cancel₀ _ hden.ne'] at this, fun h => div_nonneg h hden.le⟩

/-- PROVED. Recognition-heuristic accuracy is nondecreasing in the number of recognised
objects on `0, …, N` if and only if `1 / 2 ≤ α` and `α ≤ β`. -/
theorem accuracy_monotone_iff {N : ℕ} (hN : 2 ≤ N) (α β : ℝ) :
    (∀ m n : ℕ, m ≤ n → n ≤ N →
        recognitionAccuracy N α β m ≤ recognitionAccuracy N α β n) ↔
      (1 / 2 ≤ α ∧ α ≤ β) := by
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  constructor
  · intro hmono
    have h0 := (step_sign hN α β 0).mp (by
      have := hmono 0 1 (by omega) (by omega); simpa using sub_nonneg.mpr this)
    have hlast := (step_sign hN α β (N - 1)).mp (by
      have := hmono (N - 1) (N - 1 + 1) (by omega) (by omega); exact sub_nonneg.mpr this)
    have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [hcast] at hlast
    push_cast at h0
    constructor
    · nlinarith
    · nlinarith
  · rintro ⟨hα, hαβ⟩
    have hstep : ∀ n : ℕ, n + 1 ≤ N →
        recognitionAccuracy N α β n ≤ recognitionAccuracy N α β (n + 1) := by
      intro n hn
      have hnr : (n : ℝ) ≤ (N : ℝ) - 1 := by
        have : ((n + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hn
        push_cast at this; linarith
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have key : 0 ≤ ((N : ℝ) - 1) *
          (2 * α * ((N : ℝ) - 2 * n - 1) - ((N : ℝ) - n - 1) + 2 * β * n) := by
        rw [step_affine]
        have e1 : 0 ≤ (N : ℝ) - 1 - n := by linarith
        have e2 : 0 ≤ (2 * α - 1) * ((N : ℝ) - 1) := mul_nonneg (by linarith) (by linarith)
        have e3 : 0 ≤ ((N : ℝ) - 1) * (2 * β - 2 * α) := mul_nonneg (by linarith) (by linarith)
        exact add_nonneg (mul_nonneg e1 e2) (mul_nonneg hn0 e3)
      have hD : 0 ≤ 2 * α * ((N : ℝ) - 2 * n - 1) - ((N : ℝ) - n - 1) + 2 * β * n :=
        (mul_nonneg_iff_of_pos_left (by linarith : (0 : ℝ) < (N : ℝ) - 1)).mp key
      exact sub_nonneg.mp ((step_sign hN α β n).mpr hD)
    intro m n hmn hnN
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 := ih (by omega) (by omega)
      have h2 := hstep (m + k) (by omega)
      rw [← add_assoc]
      linarith

/-- PROVED. Under valid recognition (`1 / 2 ≤ α`), accuracy fails to be nondecreasing in
the number of recognised objects if and only if `β < α`. -/
theorem less_is_more_iff_of_valid_recognition {N : ℕ} (hN : 2 ≤ N) {α : ℝ} (hα : 1 / 2 ≤ α)
    (β : ℝ) :
    (¬ ∀ m n : ℕ, m ≤ n → n ≤ N →
        recognitionAccuracy N α β m ≤ recognitionAccuracy N α β n) ↔ β < α := by
  rw [accuracy_monotone_iff hN, not_and_or]
  constructor
  · rintro (h | h)
    · exact absurd hα h
    · exact lt_of_not_ge h
  · intro h; exact Or.inr (not_le.mpr h)

/-- PROVED. Some partial recognition level `n < N` strictly beats full recognition
if and only if `β < α` or `β < 1 / 2`. -/
theorem exists_beats_full_iff {N : ℕ} (hN : 2 ≤ N) (α β : ℝ) :
    (∃ n : ℕ, n < N ∧ recognitionAccuracy N α β N < recognitionAccuracy N α β n) ↔
      (β < α ∨ β < 1 / 2) := by
  have hden := denom_pos_of_two_le hN
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  -- sign of `f n - f N` for `n < N` is the sign of the bracket
  have hsign : ∀ n : ℕ, n < N →
      (recognitionAccuracy N α β N < recognitionAccuracy N α β n ↔
        0 < 2 * (n : ℝ) * (α - β) + ((N : ℝ) - n - 1) * (1 / 2 - β)) := by
    intro n hn
    have hpos : 0 < ((N : ℝ) - n) / ((N : ℝ) * ((N : ℝ) - 1)) := by
      apply div_pos _ hden
      have : (n : ℝ) < N := by exact_mod_cast hn
      linarith
    rw [← sub_pos, recognitionAccuracy_sub_full hN]
    exact ⟨fun h => pos_of_mul_pos_right h hpos.le, fun h => mul_pos hpos h⟩
  constructor
  · rintro ⟨n, hn, hbeat⟩
    have hb := (hsign n hn).mp hbeat
    by_contra hcon
    simp only [not_or, not_lt] at hcon
    obtain ⟨h1, h2⟩ := hcon
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hnN : (n : ℝ) + 1 ≤ N := by exact_mod_cast hn
    have t1 : 2 * (n : ℝ) * (α - β) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    have t2 : ((N : ℝ) - n - 1) * (1 / 2 - β) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    linarith
  · rintro (h | h)
    · refine ⟨N - 1, by omega, (hsign (N - 1) (by omega)).mpr ?_⟩
      have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; simp
      rw [hcast]
      have : 0 < 2 * ((N : ℝ) - 1) * (α - β) := mul_pos (by linarith) (by linarith)
      linarith
    · refine ⟨0, by omega, (hsign 0 (by omega)).mpr ?_⟩
      simp only [Nat.cast_zero, mul_zero, zero_mul, zero_add, sub_zero]
      exact mul_pos (by linarith) (by linarith)

end

end Unification.Anthro.Decisions.LessIsMore
