/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Anthro.LifeHistory.EulerLotka
import Mathlib.Data.Matrix.Mul

/-!
# The Leslie matrix and the Euler–Lotka equation

Age classes `i : Fin n`. Class-`j` individuals have fertility `F j` (newborns entering class
`0` per individual per step) and survive to class `j + 1` with probability `P j`. The Leslie
matrix (Leslie 1945, *On the use of matrices in certain population mathematics*, Biometrika
33, 183–212 [verify]) has `F` in its first row and `P` on the subdiagonal. Survivorship to
class `i` is `ℓ i = ∏_{k < i} P k`.

## Main results

* `leslie_mulVec_stable` (BRIDGE): if `λ > 0` solves the discrete characteristic equation
  `∑ⱼ ℓ j F j λ^{-(j+1)} = 1`, the stable age vector `vᵢ = ℓ i λ^{-i}` satisfies
  `L v = λ v`.
* `leslie_eigen_of_lotka` (BRIDGE): with net maternity `m j = ℓ j F j`, the Euler–Lotka root
  `r` gives the eigenvalue `λ = e^r` with that eigenvector; `stableVec_pos`: the eigenvector
  is strictly positive when all `P k > 0`.
* `lotka_of_leslie_eigen` (PROVED): conversely, if `L v = λ v` with `λ > 0` and `v ≠ 0`, then
  `v` is a multiple of the stable vector and `lotka m (log λ) = 1`. So for an admissible
  schedule `λ = e^r` is the only positive real eigenvalue of the Leslie matrix.

Not proved: that `e^r` dominates every complex eigenvalue in modulus (Perron–Frobenius;
strict dominance needs primitivity of the matrix).
-/

namespace Anthro.LifeHistory.Leslie

open Finset Real Matrix Anthro.LifeHistory.EulerLotka

noncomputable section

variable {n : ℕ}

/-- DEFINITION. The Leslie matrix: fertilities `F` in row `0`, survival `P` on the
subdiagonal. -/
def leslie (n : ℕ) (F P : ℕ → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if (i : ℕ) = 0 then F j else if (i : ℕ) = (j : ℕ) + 1 then P j else 0

/-- DEFINITION. Survivorship to class `i`: `∏_{k < i} P k`. -/
def surv (P : ℕ → ℝ) (i : ℕ) : ℝ := ∏ k ∈ range i, P k

/-- DEFINITION. Stable age vector for eigenvalue `λ`: `ℓ i λ^{-i}`. -/
def stableVec (P : ℕ → ℝ) (lam : ℝ) : Fin n → ℝ := fun i => surv P i * lam⁻¹ ^ (i : ℕ)

lemma mulVec_row_zero (F P : ℕ → ℝ) (v : Fin n → ℝ) (i : Fin n) (hi : (i : ℕ) = 0) :
    (leslie n F P *ᵥ v) i = ∑ j : Fin n, F j * v j := by
  simp [mulVec, dotProduct, leslie, hi]

lemma mulVec_row_succ (F P : ℕ → ℝ) (v : Fin n → ℝ) (i : Fin n) {k : ℕ}
    (hi : (i : ℕ) = k + 1) :
    (leslie n F P *ᵥ v) i = P k * v ⟨k, by omega⟩ := by
  simp only [mulVec, dotProduct, leslie, hi, Nat.succ_ne_zero, if_false]
  rw [sum_eq_single ⟨k, by omega⟩]
  · simp
  · intro j _ hj
    have : ¬ (k + 1 = (j : ℕ) + 1) := by
      intro h; apply hj; ext; simp only; omega
    rw [if_neg this, zero_mul]
  · intro h; exact absurd (mem_univ _) h

/-- BRIDGE (Leslie 1945). A positive root of the discrete characteristic equation is an
eigenvalue of the Leslie matrix with the stable age vector as eigenvector. -/
theorem leslie_mulVec_stable (F P : ℕ → ℝ) {lam : ℝ} (hlam : 0 < lam)
    (hEL : ∑ j : Fin n, surv P j * F j * lam⁻¹ ^ ((j : ℕ) + 1) = 1) :
    leslie n F P *ᵥ stableVec P lam = lam • stableVec P lam := by
  funext i
  rw [Pi.smul_apply, smul_eq_mul]
  by_cases hi : (i : ℕ) = 0
  · rw [mulVec_row_zero F P _ i hi]
    unfold stableVec
    rw [hi, surv, range_zero, prod_empty, pow_zero, one_mul, mul_one]
    have : ∑ j : Fin n, F j * (surv P j * lam⁻¹ ^ (j : ℕ)) =
        lam * ∑ j : Fin n, surv P j * F j * lam⁻¹ ^ ((j : ℕ) + 1) := by
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [pow_succ]
      field_simp
    rw [this, hEL, mul_one]
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hi
    rw [mulVec_row_succ F P _ i hk]
    unfold stableVec
    simp only
    rw [hk, surv, surv, prod_range_succ, pow_succ]
    field_simp

/-- BRIDGE. With net maternity `m j = ℓ j F j` and Euler–Lotka root `r`, `e^r` is an
eigenvalue of the Leslie matrix with the stable age vector for `e^r`. -/
theorem leslie_eigen_of_lotka (F P : ℕ → ℝ) {r : ℝ}
    (hr : lotka (fun j : Fin n => surv P j * F j) r = 1) :
    leslie n F P *ᵥ stableVec P (exp r) = exp r • stableVec P (exp r) := by
  apply leslie_mulVec_stable F P (exp_pos r)
  rw [← hr]
  unfold lotka
  refine sum_congr rfl fun j _ => ?_
  rw [← exp_neg, ← exp_nat_mul]
  congr 2
  push_cast
  ring

/-- PROVED. With all survival probabilities positive and `λ > 0`, the stable vector is
strictly positive. -/
theorem stableVec_pos {P : ℕ → ℝ} (hP : ∀ k, 0 < P k) {lam : ℝ} (hlam : 0 < lam)
    (i : Fin n) : 0 < stableVec P lam i :=
  mul_pos (prod_pos fun k _ => hP k) (pow_pos (inv_pos.mpr hlam) _)

/-- PROVED. Every eigenvector for an eigenvalue `λ ≠ 0` is `v 0` times the stable vector. -/
theorem eigenvector_eq_stable (F P : ℕ → ℝ) {lam : ℝ} (hlam : lam ≠ 0) {v : Fin n → ℝ}
    (hv : leslie n F P *ᵥ v = lam • v) (hn : 0 < n) :
    ∀ i : Fin n, v i = v ⟨0, hn⟩ * stableVec P lam i := by
  have key : ∀ k : ℕ, ∀ hk : k < n, v ⟨k, hk⟩ = v ⟨0, hn⟩ * stableVec P lam ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero =>
      intro hk
      show v ⟨0, hk⟩ = v ⟨0, hn⟩ * (surv P 0 * lam⁻¹ ^ 0)
      simp only [surv, range_zero, prod_empty, pow_zero, mul_one]
    | succ k ih =>
      intro hk
      have hrow := congrFun hv ⟨k + 1, hk⟩
      rw [mulVec_row_succ F P v _ rfl, Pi.smul_apply, smul_eq_mul] at hrow
      have hv1 : v ⟨k + 1, hk⟩ = lam⁻¹ * (P k * v ⟨k, by omega⟩) := by
        rw [hrow]; field_simp
      rw [hv1, ih (by omega)]
      unfold stableVec
      simp only
      rw [surv, surv, prod_range_succ, pow_succ]
      ring
  intro i
  exact key i i.2

/-- PROVED. Converse: if `L v = λ v` with `λ > 0` and `v ≠ 0`, then `λ` solves the
Euler–Lotka equation at `r = log λ` for `m j = ℓ j F j`. -/
theorem lotka_of_leslie_eigen (F P : ℕ → ℝ) {lam : ℝ} (hlam : 0 < lam) {v : Fin n → ℝ}
    (hv : leslie n F P *ᵥ v = lam • v) (hv0 : v ≠ 0) :
    lotka (fun j : Fin n => surv P j * F j) (log lam) = 1 := by
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; exact absurd (funext fun i => i.elim0) hv0
    · exact h
  have hst := eigenvector_eq_stable F P hlam.ne' hv hn
  have hz : v ⟨0, hn⟩ ≠ 0 := by
    intro h; apply hv0; funext i; rw [hst i, h, zero_mul]; rfl
  have hrow := congrFun hv ⟨0, hn⟩
  rw [mulVec_row_zero F P v _ rfl, Pi.smul_apply, smul_eq_mul] at hrow
  have hsum : ∑ j : Fin n, F j * v j = ∑ j : Fin n, F j * (v ⟨0, hn⟩ * stableVec P lam j) :=
    sum_congr rfl fun j _ => by rw [hst j]
  rw [hsum] at hrow
  have e : ∑ j : Fin n, F j * (v ⟨0, hn⟩ * stableVec P lam j) =
      v ⟨0, hn⟩ * lam * ∑ j : Fin n, surv P j * F j * exp (-(log lam * ((j : ℝ) + 1))) := by
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    unfold stableVec
    have : exp (-(log lam * ((j : ℝ) + 1))) = lam⁻¹ ^ ((j : ℕ) + 1) := by
      rw [show lam⁻¹ ^ ((j : ℕ) + 1) = exp (log (lam⁻¹ ^ ((j : ℕ) + 1))) from
        (exp_log (pow_pos (inv_pos.mpr hlam) _)).symm, log_pow, log_inv]
      push_cast
      ring_nf
    rw [this, pow_succ]
    field_simp
  rw [e] at hrow
  show ∑ j : Fin n, surv P j * F j * exp (-(log lam * ((j : ℝ) + 1))) = 1
  have h2 : v ⟨0, hn⟩ * lam ≠ 0 := mul_ne_zero hz hlam.ne'
  have h3 : v ⟨0, hn⟩ * lam *
      (∑ j : Fin n, surv P j * F j * exp (-(log lam * ((j : ℝ) + 1))) - 1) = 0 := by
    linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left h2)

/-- PROVED. For an admissible schedule `m j = ℓ j F j`, the only positive real eigenvalue
of the Leslie matrix (with a nonzero eigenvector) is `e^r`, `r` the Euler–Lotka root. -/
theorem positive_eigenvalue_unique (F P : ℕ → ℝ)
    (hm : Admissible (fun j : Fin n => surv P j * F j)) {r : ℝ}
    (hr : lotka (fun j : Fin n => surv P j * F j) r = 1) {lam : ℝ} (hlam : 0 < lam)
    {v : Fin n → ℝ} (hv : leslie n F P *ᵥ v = lam • v) (hv0 : v ≠ 0) :
    lam = exp r := by
  have h := lotka_of_leslie_eigen F P hlam hv hv0
  have : log lam = r := (lotka_strictAnti hm).injective (h.trans hr.symm)
  rw [← this, exp_log hlam]

end

end Anthro.LifeHistory.Leslie
