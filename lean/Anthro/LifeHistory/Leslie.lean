/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Anthro.LifeHistory.EulerLotka
import Mathlib.Data.Matrix.Mul
import Unification.Spine.LeslieMatrix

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
eigenvalue of the Leslie matrix with the stable age vector as eigenvector.
Proof: the general lemma `Unification.Spine.LeslieMatrix.leslieMatrix_mulVec_eigenVec` in the upstream package `whole`. -/
theorem leslie_mulVec_stable (F P : ℕ → ℝ) {lam : ℝ} (hlam : 0 < lam)
    (hEL : ∑ j : Fin n, surv P j * F j * lam⁻¹ ^ ((j : ℕ) + 1) = 1) :
    leslie n F P *ᵥ stableVec P lam = lam • stableVec P lam :=
  Unification.Spine.LeslieMatrix.leslieMatrix_mulVec_eigenVec F P hlam hEL

/-- BRIDGE. With net maternity `m j = ℓ j F j` and Euler–Lotka root `r`, `e^r` is an
eigenvalue of the Leslie matrix with the stable age vector for `e^r`.
Proof: the general lemma `Unification.Spine.LeslieMatrix.leslieMatrix_eigen_of_charSum` in the upstream package `whole`. -/
theorem leslie_eigen_of_lotka (F P : ℕ → ℝ) {r : ℝ}
    (hr : lotka (fun j : Fin n => surv P j * F j) r = 1) :
    leslie n F P *ᵥ stableVec P (exp r) = exp r • stableVec P (exp r) :=
  Unification.Spine.LeslieMatrix.leslieMatrix_eigen_of_charSum F P hr

/-- PROVED. With all survival probabilities positive and `λ > 0`, the stable vector is
strictly positive.
Proof: the general lemma `Unification.Spine.LeslieMatrix.eigenVec_pos` in the upstream package `whole`. -/
theorem stableVec_pos {P : ℕ → ℝ} (hP : ∀ k, 0 < P k) {lam : ℝ} (hlam : 0 < lam)
    (i : Fin n) : 0 < stableVec P lam i :=
  Unification.Spine.LeslieMatrix.eigenVec_pos (fun k _ => hP k) hlam i

/-- PROVED. Every eigenvector for an eigenvalue `λ ≠ 0` is `v 0` times the stable vector.
Proof: the general lemma `Unification.Spine.LeslieMatrix.eigenvector_eq_smul_eigenVec` in the upstream package `whole`. -/
theorem eigenvector_eq_stable (F P : ℕ → ℝ) {lam : ℝ} (hlam : lam ≠ 0) {v : Fin n → ℝ}
    (hv : leslie n F P *ᵥ v = lam • v) (hn : 0 < n) :
    ∀ i : Fin n, v i = v ⟨0, hn⟩ * stableVec P lam i :=
  Unification.Spine.LeslieMatrix.eigenvector_eq_smul_eigenVec F P hlam hv hn

/-- PROVED. Converse: if `L v = λ v` with `λ > 0` and `v ≠ 0`, then `λ` solves the
Euler–Lotka equation at `r = log λ` for `m j = ℓ j F j`.
Proof: the general lemma `Unification.Spine.LeslieMatrix.charSum_of_leslieMatrix_eigen` in the upstream package `whole`. -/
theorem lotka_of_leslie_eigen (F P : ℕ → ℝ) {lam : ℝ} (hlam : 0 < lam) {v : Fin n → ℝ}
    (hv : leslie n F P *ᵥ v = lam • v) (hv0 : v ≠ 0) :
    lotka (fun j : Fin n => surv P j * F j) (log lam) = 1 :=
  Unification.Spine.LeslieMatrix.charSum_of_leslieMatrix_eigen F P hlam hv hv0

/-- PROVED. For an admissible schedule `m j = ℓ j F j`, the only positive real eigenvalue
of the Leslie matrix (with a nonzero eigenvector) is `e^r`, `r` the Euler–Lotka root.
Proof: the general lemma `Unification.Spine.LeslieMatrix.positive_eigenvalue_unique` in the upstream package `whole`. -/
theorem positive_eigenvalue_unique (F P : ℕ → ℝ)
    (hm : Admissible (fun j : Fin n => surv P j * F j)) {r : ℝ}
    (hr : lotka (fun j : Fin n => surv P j * F j) r = 1) {lam : ℝ} (hlam : 0 < lam)
    {v : Fin n → ℝ} (hv : leslie n F P *ᵥ v = lam • v) (hv0 : v ≠ 0) :
    lam = exp r :=
  Unification.Spine.LeslieMatrix.positive_eigenvalue_unique F P ⟨hm.nonneg, hm.total_pos⟩ hr
    hlam hv hv0

end

end Anthro.LifeHistory.Leslie
