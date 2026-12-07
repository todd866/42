/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import FortyTwo.Bridge.Schema
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.StdBasis
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Instances.Matrix

/-!
# Bridge Instance 1: Quantum Measurement

Instantiates `FortyTwo.Bridge.WholeWithReadouts` for finite-dimensional quantum measurement:
* **Whole (`State`)**: `2 × 2` real density/operator matrices (`Matrix (Fin 2) (Fin 2) ℝ`),
  and algebraically the non-commuting `n × n` matrix algebra (`n ≥ 2`).
* **Low-dimensional readouts**: Born-rule expectations `Tr(P_i ρ)` in a fixed commuting
  measurement basis (`diagProjector : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ`), or more generally
  any finite family of commuting diagonal observables and simultaneous block-diagonalizations.
* **Override / judge**: unitary basis rotation / complementary observable `Tr(σ_x ρ)` accessing
  off-diagonal coherence invisible to the computational-basis cut.
* **Escalation structure**: irreversible projective registration / catastrophic silent
  decoherence vs reversible coherent phase drift or monitored syndromes, linked to Landauer
  registration heat (`kT * log 2` per registered bit).

## Attribution to `nine-fourths`

Minimal definitions and theorems in Sections 1–3 below are ported with attribution from
`nine-fourths` (`v2026.12.07-42`, `lean/mathlib`):
* `matLeftMul`, `diagLaw`, `cuts_do_not_fix_whole` from `Whole/CutsVsWhole.lean`;
* `separatingTest`, `separatingTest_simultaneous_diagonal`, `leftMulMatrix`,
  `separatingTest_witness_ne_zero`, `separatingTest_limit_real`, and
  `witness_not_limit_of_simultaneous_diagonal` from `Whole/SeparatingTest.lean`;
* `LandauerRegistrar` and `recordHeat_ge_card_mul_landauer` from
  `Unification/Registration.lean`.

## Epistemic Status

All matrix/algebraic and schema theorems are machine-checked (`ClaimStatus.proved`).
Empirical identification of the `WholeWithReadouts` operating welfare functional and
escalation profile table with physical quantum laboratory hardware is tagged
`ClaimStatus.conjecture`.
-/

namespace FortyTwo.Bridge.Quantum

noncomputable section

open Matrix Module LinearMap Filter Finset BigOperators
open scoped Topology
open FortyTwo.Primitives
open FortyTwo.Guardrails
open FortyTwo.Bridge

/-! ## Section 1: Cuts vs Whole (Ported from `nine-fourths/Whole/CutsVsWhole.lean`) -/

section CutsVsWholePort

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

/-- Left multiplication by `A` on square matrices.
(Attributed to `nine-fourths/lean/mathlib/Whole/CutsVsWhole.lean`.) -/
def matLeftMul (A : Matrix ι ι K) : Matrix ι ι K →ₗ[K] Matrix ι ι K :=
  LinearMap.mulLeft K A

/-- Pointwise (commuting diagonal) multiplication on `ι → K` as a bilinear map.
(Attributed to `nine-fourths/lean/mathlib/Whole/CutsVsWhole.lean`.) -/
def diagLaw (ι K : Type*) [Field K] : (ι → K) →ₗ[K] (ι → K) →ₗ[K] (ι → K) :=
  LinearMap.mul K (ι → K)

theorem matLeftMul_rank (A : Matrix ι ι K) :
    Module.finrank K (LinearMap.range (matLeftMul A)) = Fintype.card ι * A.rank := by
  let e : LinearMap.range (matLeftMul A) ≃ₗ[K] (ι → LinearMap.range A.mulVecLin) :=
    { toFun := fun ⟨C, hC⟩ j =>
        ⟨fun i => C i j, by
          rcases hC with ⟨B, rfl⟩
          refine ⟨fun k => B k j, ?_⟩
          ext i
          simp [matLeftMul, Matrix.mulVec, dotProduct, Matrix.mul_apply]⟩
      invFun := fun f =>
        ⟨Matrix.of fun i j => (f j).val i, by
          refine ⟨Matrix.of fun k j => Classical.choose (f j).property k, ?_⟩
          ext i j
          have h := congrFun (Classical.choose_spec (f j).property) i
          simpa [matLeftMul, Matrix.mulVec, dotProduct, Matrix.mul_apply] using h⟩
      left_inv := fun ⟨C, _⟩ => by ext i j; rfl
      right_inv := fun f => by ext j i; rfl
      map_add' := fun ⟨_, _⟩ ⟨_, _⟩ => by ext j i; rfl
      map_smul' := fun c ⟨_, _⟩ => by ext j i; rfl }
  rw [e.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rfl

theorem matRank_pos_of_ne_zero {A : Matrix ι ι K} (hA : A ≠ 0) : 1 ≤ A.rank := by
  have ⟨i, j, hij⟩ : ∃ i j, A i j ≠ 0 := by
    by_contra h
    push Not at h
    exact hA (Matrix.ext h)
  have hne : A.mulVecLin (Pi.single j 1) ≠ 0 := by
    intro h0
    have := congrFun h0 i
    simp [Matrix.mulVec, dotProduct, Pi.single_apply] at this
    exact hij this
  exact Module.finrank_pos_iff_exists_ne_zero.mpr
    ⟨⟨A.mulVecLin (Pi.single j 1), ⟨Pi.single j 1, rfl⟩⟩, by
      intro h0
      exact hne (congrArg Subtype.val h0)⟩

theorem matLeftMul_rank_ge {A : Matrix ι ι K} (hA : A ≠ 0) :
    Fintype.card ι ≤ Module.finrank K (LinearMap.range (matLeftMul A)) := by
  rw [matLeftMul_rank]
  exact Nat.le_mul_of_pos_right _ (matRank_pos_of_ne_zero hA)

omit [Fintype ι] in
theorem diagLaw_single_range (i : ι) :
    LinearMap.range (diagLaw ι K (Pi.single i 1)) = Submodule.span K {Pi.single i (1 : K)} := by
  apply le_antisymm
  · rintro _ ⟨b, rfl⟩
    have hmul : diagLaw ι K (Pi.single i 1) b = b i • Pi.single i (1 : K) := by
      ext j
      by_cases hj : j = i <;> simp [diagLaw, hj]
    rw [hmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · rw [Submodule.span_singleton_le_iff_mem]
    refine ⟨Pi.single i 1, ?_⟩
    ext j
    by_cases hj : j = i <;> simp [diagLaw, hj]

omit [Fintype ι] in
theorem diagLaw_single_rank (i : ι) :
    Module.finrank K (LinearMap.range (diagLaw ι K (Pi.single i 1))) = 1 := by
  rw [diagLaw_single_range]
  have hne : (Pi.single i (1 : K) : ι → K) ≠ 0 := by
    intro h0
    have := congrFun h0 i
    simp at this
  exact finrank_span_singleton hne

/-- **Cuts do not fix the quantum whole:** for `n ≥ 2`, `n × n` matrix multiplication is not
bilinearly equivalent to commuting pointwise multiplication on `Fin (n * n) → K`, even though
both have vector-space dimension `n²`.
(Attributed to `nine-fourths/lean/mathlib/Whole/CutsVsWhole.lean`.) -/
theorem cuts_do_not_fix_whole {K : Type*} [Field K] {n : ℕ} (hn : 2 ≤ n) :
    ¬ ∃ (P Q : Matrix (Fin n) (Fin n) K →ₗ[K] (Fin (n * n) → K))
        (R : (Fin (n * n) → K) →ₗ[K] Matrix (Fin n) (Fin n) K),
        ∀ A B, A * B = R (P A * Q B) := by
  rintro ⟨P, Q, R, h⟩
  have hP_inj : Function.Injective P := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro A hA
    have h1 := h A 1
    rw [mul_one, LinearMap.mem_ker.mp hA, zero_mul, map_zero] at h1
    exact h1
  have hdim : Module.finrank K (Matrix (Fin n) (Fin n) K) =
      Module.finrank K (Fin (n * n) → K) := by
    rw [Module.finrank_matrix, Module.finrank_pi, Module.finrank_self, mul_one,
      Fintype.card_fin, Fintype.card_fin]
  have hP_surj : Function.Surjective P :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hP_inj
  let i₀ : Fin (n * n) := ⟨0, by nlinarith⟩
  obtain ⟨A, hPA⟩ := hP_surj (Pi.single i₀ 1)
  have hA_ne : A ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hPA
    have := congrFun hPA i₀
    simp at this
  have hfactor : matLeftMul A = R.comp ((diagLaw (Fin (n * n)) K (Pi.single i₀ 1)).comp Q) := by
    ext B i j
    have hB := h A B
    rw [hPA] at hB
    exact congrFun (congrFun hB i) j
  have hle1 : Module.finrank K (LinearMap.range (matLeftMul A)) ≤ 1 := by
    rw [hfactor, LinearMap.range_comp]
    have h1 : Module.finrank K (Submodule.map R
        (LinearMap.range ((diagLaw (Fin (n * n)) K (Pi.single i₀ 1)).comp Q))) ≤
        Module.finrank K (LinearMap.range ((diagLaw (Fin (n * n)) K (Pi.single i₀ 1)).comp Q)) :=
      Submodule.finrank_map_le _ _
    have h2 : Module.finrank K (LinearMap.range ((diagLaw (Fin (n * n)) K (Pi.single i₀ 1)).comp Q)) ≤
        Module.finrank K (LinearMap.range (diagLaw (Fin (n * n)) K (Pi.single i₀ 1))) :=
      Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)
    rw [diagLaw_single_rank] at h2
    exact h1.trans h2
  have hge : n ≤ Module.finrank K (LinearMap.range (matLeftMul A)) := by
    simpa [Fintype.card_fin] using matLeftMul_rank_ge hA_ne
  omega

end CutsVsWholePort

/-! ## Section 2: Separating Test for Simultaneous Diagonalization
(Ported from `nine-fourths/Whole/SeparatingTest.lean`) -/

section SeparatingTestPort

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- Separating test `M₁ * adj(M₀) * M₂ - M₂ * adj(M₀) * M₁`, which vanishes on every
simultaneously diagonalizable triple.
(Attributed to `nine-fourths/lean/mathlib/Whole/SeparatingTest.lean`.) -/
def separatingTest (M0 M1 M2 : Matrix ι ι R) : Matrix ι ι R :=
  M1 * adjugate M0 * M2 - M2 * adjugate M0 * M1

theorem mul_adjugate_mul_of_diagonal (U V : Matrix ι ι R) (d0 d1 d2 : ι → R) :
    (U * diagonal d1 * V) * adjugate (U * diagonal d0 * V) * (U * diagonal d2 * V) =
      (U.det * V.det) •
        (U * (diagonal d1 * adjugate (diagonal d0) * diagonal d2) * V) := by
  rw [adjugate_mul_distrib, adjugate_mul_distrib]
  calc
    (U * diagonal d1 * V) * (adjugate V * (adjugate (diagonal d0) * adjugate U)) *
        (U * diagonal d2 * V)
      = U * diagonal d1 * (V * adjugate V) * adjugate (diagonal d0) *
          (adjugate U * U) * diagonal d2 * V := by
        simp only [Matrix.mul_assoc]
    _ = U * diagonal d1 * (V.det • (1 : Matrix ι ι R)) * adjugate (diagonal d0) *
          (U.det • (1 : Matrix ι ι R)) * diagonal d2 * V := by
        rw [mul_adjugate, adjugate_mul]
    _ = (U.det * V.det) •
          (U * (diagonal d1 * adjugate (diagonal d0) * diagonal d2) * V) := by
        simp only [Matrix.mul_smul, Matrix.smul_mul, mul_one, smul_smul, Matrix.mul_assoc]

/-- Over any commutative ring, any simultaneously diagonalizable triple `M i = U * diag(d i) * V`
satisfies `separatingTest (M 0) (M 1) (M 2) = 0`.
(Attributed to `nine-fourths/lean/mathlib/Whole/SeparatingTest.lean`.) -/
theorem separatingTest_simultaneous_diagonal (U V : Matrix ι ι R)
    (d : Fin 3 → ι → R) (M : Fin 3 → Matrix ι ι R)
    (hM : ∀ i, M i = U * diagonal (d i) * V) :
    separatingTest (M 0) (M 1) (M 2) = 0 := by
  unfold separatingTest
  rw [hM 0, hM 1, hM 2,
    mul_adjugate_mul_of_diagonal U V (d 0) (d 1) (d 2),
    mul_adjugate_mul_of_diagonal U V (d 0) (d 2) (d 1)]
  have hcomm : diagonal (d 1) * adjugate (diagonal (d 0)) * diagonal (d 2) =
      diagonal (d 2) * adjugate (diagonal (d 0)) * diagonal (d 1) := by
    rw [adjugate_diagonal, diagonal_mul_diagonal, diagonal_mul_diagonal,
      diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1
    funext i
    ring
  rw [hcomm, sub_self]

/-- Limit form of the separating test over `ℝ`.
(Attributed to `nine-fourths/lean/mathlib/Whole/SeparatingTest.lean`.) -/
theorem separatingTest_limit_real {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U V : ℕ → Matrix ι ι ℝ) (d : ℕ → Fin 3 → ι → ℝ)
    (Mseq : ℕ → Fin 3 → Matrix ι ι ℝ) (M : Fin 3 → Matrix ι ι ℝ)
    (hseq : ∀ k i, Mseq k i = U k * diagonal (d k i) * V k)
    (hlim : ∀ i r c, Tendsto (fun k => Mseq k i r c) atTop (𝓝 (M i r c))) :
    separatingTest (M 0) (M 1) (M 2) = 0 := by
  have hmul : ∀ {A B : ℕ → Matrix ι ι ℝ} {A₀ B₀ : Matrix ι ι ℝ},
      (∀ r c, Tendsto (fun k => A k r c) atTop (𝓝 (A₀ r c))) →
      (∀ r c, Tendsto (fun k => B k r c) atTop (𝓝 (B₀ r c))) →
      ∀ r c, Tendsto (fun k => (A k * B k) r c) atTop (𝓝 ((A₀ * B₀) r c)) := by
    intro A B A₀ B₀ hA hB r c
    simp only [Matrix.mul_apply]
    exact tendsto_finsetSum Finset.univ fun j _ => (hA r j).mul (hB j c)
  have hdet : ∀ {A : ℕ → Matrix ι ι ℝ} {A₀ : Matrix ι ι ℝ},
      (∀ r c, Tendsto (fun k => A k r c) atTop (𝓝 (A₀ r c))) →
      Tendsto (fun k => (A k).det) atTop (𝓝 A₀.det) := by
    intro A A₀ hA
    simp only [Matrix.det_apply]
    exact tendsto_finsetSum Finset.univ fun σ _ =>
      (tendsto_finsetProd Finset.univ fun j _ => hA (σ j) j).const_smul (Equiv.Perm.sign σ)
  have hadj : ∀ r c, Tendsto (fun k => adjugate (Mseq k 0) r c) atTop
      (𝓝 (adjugate (M 0) r c)) := by
    intro r c
    simp only [Matrix.adjugate_apply]
    apply hdet
    intro p q
    by_cases hpc : p = c
    · subst hpc
      simp only [Matrix.updateRow_self]
      exact tendsto_const_nhds
    · simp only [Matrix.updateRow_ne hpc]
      exact hlim 0 p q
  have h12 := hmul (hmul (hlim 1) hadj) (hlim 2)
  have h21 := hmul (hmul (hlim 2) hadj) (hlim 1)
  ext r c
  have htend : Tendsto (fun k => separatingTest (Mseq k 0) (Mseq k 1) (Mseq k 2) r c) atTop
      (𝓝 (separatingTest (M 0) (M 1) (M 2) r c)) := by
    simpa only [separatingTest, Matrix.sub_apply] using (h12 r c).sub (h21 r c)
  have hzero : ∀ k, separatingTest (Mseq k 0) (Mseq k 1) (Mseq k 2) r c = 0 := fun k => by
    rw [separatingTest_simultaneous_diagonal (U k) (V k) (d k) (Mseq k) (hseq k),
      Matrix.zero_apply]
  have htend0 : Tendsto (fun k => separatingTest (Mseq k 0) (Mseq k 1) (Mseq k 2) r c) atTop
      (𝓝 (0 : ℝ)) :=
    tendsto_const_nhds.congr fun k => (hzero k).symm
  exact tendsto_nhds_unique htend htend0

/-- Matrix of left multiplication `B ↦ X * B` in the standard matrix-unit basis.
(Attributed to `nine-fourths/lean/mathlib/Whole/SeparatingTest.lean`.) -/
def leftMulMatrix (X : Matrix ι ι R) : Matrix (ι × ι) (ι × ι) R :=
  LinearMap.toMatrix (Matrix.stdBasis R ι ι) (Matrix.stdBasis R ι ι) (LinearMap.mulLeft R X)

theorem leftMulMatrix_apply (X : Matrix ι ι R) (a b c d : ι) :
    leftMulMatrix X (a, b) (c, d) = if b = d then X a c else 0 := by
  rw [leftMulMatrix, LinearMap.toMatrix_apply, Matrix.stdBasis_eq_single]
  simp [Matrix.stdBasis, Matrix.mul_apply, Matrix.single, ite_and, eq_comm]

theorem leftMulMatrix_one : leftMulMatrix (1 : Matrix ι ι R) = 1 := by
  unfold leftMulMatrix
  have h : LinearMap.mulLeft R (1 : Matrix ι ι R) = LinearMap.id := by
    ext B i j; simp
  rw [h, LinearMap.toMatrix_id]

theorem leftMulMatrix_mul (X Y : Matrix ι ι R) :
    leftMulMatrix (X * Y) = leftMulMatrix X * leftMulMatrix Y := by
  unfold leftMulMatrix
  have h : LinearMap.mulLeft R (X * Y) =
      (LinearMap.mulLeft R X).comp (LinearMap.mulLeft R Y) := by
    ext B i j; simp
  rw [h, LinearMap.toMatrix_comp (Matrix.stdBasis R ι ι) (Matrix.stdBasis R ι ι)
    (Matrix.stdBasis R ι ι)]

theorem leftMulMatrix_sub (X Y : Matrix ι ι R) :
    leftMulMatrix (X - Y) = leftMulMatrix X - leftMulMatrix Y := by
  unfold leftMulMatrix
  have h : LinearMap.mulLeft R (X - Y) =
      LinearMap.mulLeft R X - LinearMap.mulLeft R Y := by
    ext B i j; simp [sub_mul]
  rw [h, map_sub]

/-- Nonvanishing separating-test witness on `2 × 2` matrix multiplication slices `(L I, L E₁₂, L E₂₁)`.
(Attributed to `nine-fourths/lean/mathlib/Whole/SeparatingTest.lean`.) -/
theorem separatingTest_witness_ne_zero [Nontrivial R] :
    separatingTest (leftMulMatrix (1 : Matrix (Fin 2) (Fin 2) R))
      (leftMulMatrix (Matrix.single (0 : Fin 2) 1 (1 : R)))
      (leftMulMatrix (Matrix.single (1 : Fin 2) 0 (1 : R))) ≠ 0 := by
  have heq :
      separatingTest (leftMulMatrix (1 : Matrix (Fin 2) (Fin 2) R))
        (leftMulMatrix (Matrix.single (0 : Fin 2) 1 (1 : R)))
        (leftMulMatrix (Matrix.single (1 : Fin 2) 0 (1 : R))) =
      leftMulMatrix (Matrix.single (0 : Fin 2) 0 (1 : R) - Matrix.single (1 : Fin 2) 1 (1 : R)) := by
    unfold separatingTest
    rw [leftMulMatrix_one, Matrix.adjugate_one, mul_one, mul_one,
      ← leftMulMatrix_mul, ← leftMulMatrix_mul, ← leftMulMatrix_sub]
    simp [Matrix.single_mul_single_same]
  intro h
  have hentry :
      separatingTest (leftMulMatrix (1 : Matrix (Fin 2) (Fin 2) R))
        (leftMulMatrix (Matrix.single (0 : Fin 2) 1 (1 : R)))
        (leftMulMatrix (Matrix.single (1 : Fin 2) 0 (1 : R))) (0, 0) (0, 0) = 1 := by
    rw [heq, leftMulMatrix_apply]
    simp [Matrix.single]
  rw [h, Matrix.zero_apply] at hentry
  exact zero_ne_one hentry

/-- The `2 × 2` non-commuting slice triple `(L I, L E₁₂, L E₂₁)` cannot even be approximated as
an entrywise limit of simultaneously diagonalizable triples over `ℝ`.
(Attributed to `nine-fourths/lean/mathlib/Whole/SeparatingTest.lean`.) -/
theorem witness_not_limit_of_simultaneous_diagonal :
    ¬ ∃ (U V : ℕ → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)
        (d : ℕ → Fin 3 → (Fin 2 × Fin 2) → ℝ)
        (Mseq : ℕ → Fin 3 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ),
        (∀ k i, Mseq k i = U k * diagonal (d k i) * V k) ∧
        let M : Fin 3 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
          ![leftMulMatrix 1,
            leftMulMatrix (Matrix.single (0 : Fin 2) 1 (1 : ℝ)),
            leftMulMatrix (Matrix.single (1 : Fin 2) 0 (1 : ℝ))]
        ∀ i r c, Tendsto (fun k => Mseq k i r c) atTop (𝓝 (M i r c)) := by
  rintro ⟨U, V, d, Mseq, hseq, hlim⟩
  let M : Fin 3 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
    ![leftMulMatrix 1,
      leftMulMatrix (Matrix.single (0 : Fin 2) 1 (1 : ℝ)),
      leftMulMatrix (Matrix.single (1 : Fin 2) 0 (1 : ℝ))]
  have h0 : separatingTest (M 0) (M 1) (M 2) = 0 :=
    separatingTest_limit_real U V d Mseq M hseq hlim
  exact separatingTest_witness_ne_zero (R := ℝ) h0

end SeparatingTestPort

/-! ## Section 3: Non-Commuting Observables, Dephasing, and Landauer Registration -/

/-- Computational-basis projector `|i⟩⟨i|` for `i : Fin 2`. -/
def diagProjector (i : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.single i i 1

/-- Pauli `σ_x` observable `[[0, 1], [1, 0]]`. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 1; 1, 0]

/-- Pauli `σ_z` observable `[[1, 0], [0, -1]]`. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, 0; 0, -1]

/-- Pure coherent state `|+⟩⟨+| = [[1/2, 1/2], [1/2, 1/2]]`. -/
def ketPlusRho : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(1 / 2 : ℝ), 1 / 2; 1 / 2, 1 / 2]

/-- Orthogonal coherent state `|-⟩⟨-| = [[1/2, -1/2], [-1/2, 1/2]]`. -/
def ketMinusRho : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(1 / 2 : ℝ), -(1 / 2); -(1 / 2), 1 / 2]

/-- Born-rule computational-basis readout `ρ ↦ Tr(P_i ρ) = ρ i i`. -/
def basisReadout (i : Fin 2) (ρ : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  Matrix.trace (diagProjector i * ρ)

/-- Projective dephasing channel enforcing the computational basis with no unitary override:
erases all off-diagonal coherence terms. -/
def dephase (ρ : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal fun i => ρ i i

/-- Non-commutation of Pauli `σ_x` and `σ_z`. -/
theorem pauliX_pauliZ_noncommuting : pauliX * pauliZ ≠ pauliZ * pauliX := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp [pauliX, pauliZ, Matrix.mul_apply, Fin.sum_univ_two] at h01
  norm_num at h01

theorem basisReadout_eq_diag (i : Fin 2) (ρ : Matrix (Fin 2) (Fin 2) ℝ) :
    basisReadout i ρ = ρ i i := by
  unfold basisReadout diagProjector
  fin_cases i <;> simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.single, Fin.sum_univ_two]

/-- Any commuting family of diagonal observables `D_k = diagonal (d k)` yields identical
expectation values on `|+⟩⟨+|` and `|-⟩⟨-|`, so no finite set of commuting computational-basis
cuts separates coherent superpositions. -/
theorem commuting_diagonal_cuts_cannot_separate_coherence {m : ℕ} (d : Fin m → Fin 2 → ℝ) :
    ketPlusRho ≠ ketMinusRho ∧
      ∀ k : Fin m,
        Matrix.trace (Matrix.diagonal (d k) * ketPlusRho) =
          Matrix.trace (Matrix.diagonal (d k) * ketMinusRho) := by
  refine ⟨?_, ?_⟩
  · intro h
    have h01 := congrFun (congrFun h 0) 1
    simp [ketPlusRho, ketMinusRho] at h01
    norm_num at h01
  · intro k
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal,
      ketPlusRho, ketMinusRho, Fin.sum_univ_two]

/-- Complementary observable `σ_x` separates `|+⟩⟨+|` (`+1`) from `|-⟩⟨-|` (`-1`), whereas
enforcing computational-basis dephasing with no override collapses both to `0`. -/
theorem dephasing_destroys_x_coherence :
    Matrix.trace (pauliX * ketPlusRho) = 1 ∧
      Matrix.trace (pauliX * ketMinusRho) = -1 ∧
      dephase ketPlusRho = dephase ketMinusRho ∧
      Matrix.trace (pauliX * dephase ketPlusRho) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, pauliX, ketPlusRho, Fin.sum_univ_two]
    norm_num
  · simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, pauliX, ketMinusRho, Fin.sum_univ_two]
    norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [dephase, Matrix.diagonal, ketPlusRho, ketMinusRho]
  · simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, pauliX, dephase, Matrix.diagonal,
      ketPlusRho, Fin.sum_univ_two]

/-- Minimal Landauer registrar for irreversible classical registration of quantum outcomes.
(Attributed to `nine-fourths/lean/mathlib/Unification/Registration.lean`.) -/
structure LandauerRegistrar (Cell : Type) where
  kT : ℝ
  hkT : 0 < kT
  cellHeat : Cell → ℝ
  landauer : ∀ c : Cell, kT * Real.log 2 ≤ cellHeat c

/-- Total heat dissipated when irreversibly registering record `R : Finset Cell`. -/
def LandauerRegistrar.recordHeat {Cell : Type} (reg : LandauerRegistrar Cell) (R : Finset Cell) : ℝ :=
  ∑ c ∈ R, reg.cellHeat c

/-- Writing any nonempty irreversible record dissipates at least `|R| * kT * log 2 > 0` heat.
(Attributed to `nine-fourths/lean/mathlib/Unification/Registration.lean`.) -/
theorem LandauerRegistrar.recordHeat_ge_card_mul_landauer {Cell : Type}
    (reg : LandauerRegistrar Cell) (R : Finset Cell) :
    (R.card : ℝ) * (reg.kT * Real.log 2) ≤ reg.recordHeat R := by
  unfold LandauerRegistrar.recordHeat
  calc
    (R.card : ℝ) * (reg.kT * Real.log 2)
      = ∑ _c ∈ R, (reg.kT * Real.log 2) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ c ∈ R, reg.cellHeat c := Finset.sum_le_sum fun c _ => reg.landauer c

theorem LandauerRegistrar.recordHeat_pos_of_nonempty {Cell : Type}
    (reg : LandauerRegistrar Cell) {R : Finset Cell} (hR : R.Nonempty) :
    0 < reg.recordHeat R := by
  have hbit : 0 < reg.kT * Real.log 2 := mul_pos reg.hkT (Real.log_pos one_lt_two)
  have hcard : (0 : ℝ) < (R.card : ℝ) := Nat.cast_pos.mpr hR.card_pos
  exact lt_of_lt_of_le (mul_pos hcard hbit) (reg.recordHeat_ge_card_mul_landauer R)

/-! ## Section 4: `WholeWithReadouts` Instantiation for Quantum Measurement -/

/-- Domain failure/intervention categories in a quantum measurement / control architecture. -/
inductive QuantumCase : Type
  /-- Silent, catastrophic, low-dimensional, irreversible projective collapse/decoherence
  beyond recovery threshold (triggers hard hardware interlock / escalation). -/
  | irreversibleCollapseThreshold
  /-- Reversible unitary phase drift (can be undone by basis rotation / override). -/
  | reversiblePhaseDrift
  /-- Soft readout shot noise (non-catastrophic). -/
  | softReadoutNoise
  /-- High-dimensional multi-qubit entanglement context (not low-dimensional). -/
  | highDimEntanglement
  /-- Continuously monitored error syndrome (not silent). -/
  | monitoredSyndrome
  deriving DecidableEq, Repr

instance : Fintype QuantumCase where
  elems := {.irreversibleCollapseThreshold, .reversiblePhaseDrift, .softReadoutNoise,
    .highDimEntanglement, .monitoredSyndrome}
  complete c := by cases c <;> simp

/-- Four-axis escalation profile of each quantum intervention category. -/
def quantumCaseProfile : QuantumCase → EscalationProfile
  | .irreversibleCollapseThreshold => ⟨true, true, true, true⟩
  | .reversiblePhaseDrift          => ⟨true, false, true, false⟩
  | .softReadoutNoise              => ⟨false, false, true, false⟩
  | .highDimEntanglement           => ⟨true, true, false, true⟩
  | .monitoredSyndrome             => ⟨false, true, true, true⟩

/-- **CONJECTURE:** Empirical mapping of quantum measurement (computational-basis readouts vs
complementary `σ_x` override and Landauer-irreversible interlocks) onto `WholeWithReadouts`. -/
def quantumEmpiricalStatus : ClaimStatus := .conjecture

/-- The Quantum Measurement instance of `WholeWithReadouts`. -/
def quantumSystem : WholeWithReadouts where
  domainName := "Quantum Measurement"
  State := Matrix (Fin 2) (Fin 2) ℝ
  WholeVal := Matrix (Fin 2) (Fin 2) ℝ
  wholeEval := id
  wholeEval_inj := Function.injective_id
  ReadoutIdx := Fin 2
  ReadoutVal := ℝ
  readout := basisReadout
  Outcome := ℝ
  judge := fun ρ => Matrix.trace (pauliX * ρ)
  blindSpot := by
    refine ⟨ketPlusRho, ketMinusRho, ?_, ?_, ?_⟩
    · exact (commuting_diagonal_cuts_cannot_separate_coherence (m := 0) Fin.elim0).1
    · intro i
      rw [basisReadout_eq_diag, basisReadout_eq_diag]
      fin_cases i <;> simp [ketPlusRho, ketMinusRho]
    · have h := dephasing_destroys_x_coherence
      rw [h.1, h.2.1]
      norm_num
  anchorBudget := 1
  anchorBudget_pos := by norm_num
  driftSensitivity := 1
  driftSensitivity_pos := by norm_num
  Case := QuantumCase
  caseProfile := quantumCaseProfile

/-- **Quantum Schema Theorem:** `quantumSystem` satisfies the full four-part unified schema,
and additionally carries the `nine-fourths` algebraic cuts-vs-whole obstruction and nonvanishing
separating-test witness. -/
theorem quantum_satisfies_unified_schema :
    (¬ ∃ f : (quantumSystem.ReadoutIdx → quantumSystem.ReadoutVal) → quantumSystem.WholeVal,
        ∀ s : quantumSystem.State, f (quantumSystem.profile s) = quantumSystem.wholeEval s) ∧
    (∀ strictPolicy : (quantumSystem.ReadoutIdx → quantumSystem.ReadoutVal) → quantumSystem.Outcome,
        ∃ x y : quantumSystem.State,
          x ≠ y ∧
          strictPolicy (quantumSystem.profile x) = strictPolicy (quantumSystem.profile y) ∧
          (strictPolicy (quantumSystem.profile x) ≠ quantumSystem.judge x ∨
           strictPolicy (quantumSystem.profile y) ≠ quantumSystem.judge y)) ∧
    (∀ θ : ℝ, 0 < θ → θ < 1 → quantumSystem.operatingWelfare θ 0 < 0) ∧
    (∀ θ a : ℝ, 0 < quantumSystem.operatingWelfare θ a → 0 < a ∧ a < quantumSystem.anchorBudget) ∧
    (∀ c : QuantumCase, quantumSystem.IsJustifiedEscalation c ↔ c = .irreversibleCollapseThreshold) ∧
    (¬ ∃ (P Q : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] (Fin 4 → ℝ))
         (R : (Fin 4 → ℝ) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ),
         ∀ A B, A * B = R (P A * Q B)) := by
  have h := quantumSystem.satisfies_unified_schema
  refine ⟨h.1, h.2.1.1, h.2.1.2, h.2.2.1.1, ?_, ?_⟩
  · intro c
    cases c <;> simp [WholeWithReadouts.IsJustifiedEscalation, quantumSystem,
      quantumCaseProfile, EscalationContract]
  · exact cuts_do_not_fix_whole (K := ℝ) (n := 2) (by decide)

end

end FortyTwo.Bridge.Quantum
