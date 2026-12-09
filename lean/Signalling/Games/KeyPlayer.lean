/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option linter.unusedSectionVars false

/-!
# Network games: equilibrium effort is Katz–Bonacich centrality

The linear-quadratic network game. Individuals `i : Fin n` choose efforts `xᵢ ∈ ℝ`. The network
is a real matrix `G` with zero diagonal (`gᵢⱼ` the weight of `j`'s effort on `i`), and the
payoff is

  `uᵢ(x) = xᵢ - xᵢ²/2 + φ ∑ⱼ gᵢⱼ xᵢ xⱼ`:

effort is privately costly, and complementary with the efforts of one's neighbours.

* `deviation_gap` (PROVED): `uᵢ` at the best reply `1 + φ (G x)ᵢ` exceeds `uᵢ` at any other
  own effort `y` by `(y - (1 + φ (G x)ᵢ))² / 2`.
* `isNash_iff` (PROVED): `x` is a Nash equilibrium iff `(1 - φG) x = 1`.
* `nash_eq_bonacich` (PROVED; cf. Ballester, Calvó-Armengol & Zenou 2006): if `1` is not an
  eigenvalue of `φG`, the equilibrium exists, is unique, and is `x* = (1 - φG)⁻¹ 1`, the
  Katz–Bonacich centrality vector. The source's condition is on the spectral radius; that
  implication and the key-player theorem are not formalised.
* `bonacich_series` (PROVED-WEAKER): if `‖φG‖ < 1` in the max-row-sum operator norm,
  `x* = (∑ₖ (φG)ᵏ) 1`: each individual's effort counts the walks that start at it, a walk of
  length `k` discounted by `φᵏ`. The weaker label: the source's condition is on the spectral
  radius; the row-sum norm bounds the spectral radius but can exceed it.
* `line3_effort` (ILLUSTRATION): on the three-individual line, the middle individual's effort
  is `(1 + 2φ)/(1 - 2φ²)` and each end's is `(1 + φ)/(1 - 2φ²)`.

Scope. Efforts are unrestricted reals, so best replies are interior; with nonnegative `G` and
`φ ≥ 0` under the series condition the equilibrium is at least `1` in every coordinate (a
consequence of the series form, not formalised here).
The key-player result proper (the individual whose removal lowers aggregate effort most is the
one with the highest intercentrality) is not formalised.

## Reference
* C. Ballester, A. Calvó-Armengol & Y. Zenou, *Who's who in networks. Wanted: the key player*,
  Econometrica 74 (2006), 1403–1417.
-/

namespace Unification.Signalling.GameTheory.KeyPlayer

open Matrix

noncomputable section

variable {n : ℕ}

/-- DEFINITION. Payoff of `i` at the effort profile `x`. -/
def u (φ : ℝ) (G : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) (x : Fin n → ℝ) : ℝ :=
  x i - x i ^ 2 / 2 + φ * ∑ j, G i j * x i * x j

/-- DEFINITION. Nash equilibrium. -/
def IsNash (φ : ℝ) (G : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : Prop :=
  ∀ i y, u φ G i (Function.update x i y) ≤ u φ G i x

/-- PROVED. Auxiliary step: with a zero diagonal, `i`'s payoff from own effort `y` is
`y (1 + φ (G x)ᵢ) - y²/2`. -/
theorem u_update {φ : ℝ} {G : Matrix (Fin n) (Fin n) ℝ} (hG : ∀ i, G i i = 0) (i : Fin n)
    (x : Fin n → ℝ) (y : ℝ) :
    u φ G i (Function.update x i y) = y * (1 + φ * (G *ᵥ x) i) - y ^ 2 / 2 := by
  unfold u
  simp only [Function.update_self, mulVec, dotProduct]
  have : ∑ j, G i j * y * Function.update x i y j = y * ∑ j, G i j * x j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j = i
    · subst hj; simp [hG]
    · rw [Function.update_of_ne hj]; ring
  rw [this]; ring

/-- PROVED. The best reply `b = 1 + φ (G x)ᵢ` beats every other own effort `y` by `(y - b)²/2`. -/
theorem deviation_gap {φ : ℝ} {G : Matrix (Fin n) (Fin n) ℝ} (hG : ∀ i, G i i = 0) (i : Fin n)
    (x : Fin n → ℝ) (y : ℝ) :
    u φ G i (Function.update x i (1 + φ * (G *ᵥ x) i)) - u φ G i (Function.update x i y) =
      (y - (1 + φ * (G *ᵥ x) i)) ^ 2 / 2 := by
  rw [u_update hG, u_update hG]; ring

/-- PROVED. `x` is a Nash equilibrium iff every effort is the best reply: `(1 - φG) x = 1`. -/
theorem isNash_iff {φ : ℝ} {G : Matrix (Fin n) (Fin n) ℝ} (hG : ∀ i, G i i = 0)
    (x : Fin n → ℝ) : IsNash φ G x ↔ (1 - φ • G) *ᵥ x = fun _ => 1 := by
  have hx : ∀ i, Function.update x i (x i) = x := fun i => Function.update_eq_self i x
  constructor
  · intro h
    funext i
    have h1 := h i (1 + φ * (G *ᵥ x) i)
    have h2 := deviation_gap (φ := φ) hG i x (x i)
    rw [hx] at h2
    have : (x i - (1 + φ * (G *ᵥ x) i)) ^ 2 = 0 := by nlinarith [sq_nonneg (x i - (1 + φ * (G *ᵥ x) i))]
    have : x i = 1 + φ * (G *ᵥ x) i := by nlinarith [sq_eq_zero_iff.mp this]
    simp only [sub_mulVec, one_mulVec, smul_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  · intro h i y
    have hi := congrFun h i
    simp only [sub_mulVec, one_mulVec, smul_mulVec, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul] at hi
    have h2 := deviation_gap (φ := φ) hG i x y
    have hb : 1 + φ * (G *ᵥ x) i = x i := by linarith
    rw [hb, hx] at h2
    nlinarith [sq_nonneg (y - x i)]

/-- PROVED (cf. Ballester, Calvó-Armengol & Zenou 2006). If `1` is not an eigenvalue of `φG`, the
unique Nash equilibrium is the Katz–Bonacich vector `(1 - φG)⁻¹ 1`. -/
theorem nash_eq_bonacich {φ : ℝ} {G : Matrix (Fin n) (Fin n) ℝ} (hG : ∀ i, G i i = 0)
    (hev : ∀ v : Fin n → ℝ, (φ • G) *ᵥ v = v → v = 0) (x : Fin n → ℝ) :
    IsNash φ G x ↔ x = (1 - φ • G)⁻¹ *ᵥ (fun _ => 1) := by
  have hdet : IsUnit (1 - φ • G).det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    apply hv
    apply hev
    rw [sub_mulVec, one_mulVec] at hv0
    exact (sub_eq_zero.mp hv0).symm
  rw [isNash_iff hG]
  constructor
  · intro h
    rw [← h, mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec]
  · intro h
    rw [h, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]

section Series

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- PROVED-WEAKER (series form under a row-sum condition). If `‖φG‖ < 1` in the max-row-sum
operator norm, the equilibrium is `(∑ₖ (φG)ᵏ) 1`, the Katz–Bonacich centrality as a walk count. -/
theorem bonacich_series {φ : ℝ} {G : Matrix (Fin n) (Fin n) ℝ} (hG : ∀ i, G i i = 0)
    (hnorm : ‖φ • G‖ < 1) (x : Fin n → ℝ) :
    IsNash φ G x ↔ x = (∑' k : ℕ, (φ • G) ^ k) *ᵥ (fun _ => 1) := by
  have h1 := geom_series_mul_neg (φ • G) hnorm
  have h2 := mul_neg_geom_series (φ • G) hnorm
  rw [isNash_iff hG]
  constructor
  · intro h
    rw [← h, mulVec_mulVec]; erw [h1]; rw [one_mulVec]
  · intro h
    rw [h, mulVec_mulVec]; erw [h2]; rw [one_mulVec]

end Series

/-! ### Example: the line of three -/

/-- DEFINITION. The line `0 – 1 – 2`. -/
def line3 : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 1, 0, 1; 0, 1, 0]

/-- ILLUSTRATION. On the line of three (with `2φ² ≠ 1`), the equilibrium gives the middle
individual `(1 + 2φ)/(1 - 2φ²)` and each end `(1 + φ)/(1 - 2φ²)`. -/
theorem line3_effort {φ : ℝ} (hφ : 1 - 2 * φ ^ 2 ≠ 0) :
    IsNash φ line3 ![(1 + φ) / (1 - 2 * φ ^ 2), (1 + 2 * φ) / (1 - 2 * φ ^ 2),
      (1 + φ) / (1 - 2 * φ ^ 2)] := by
  rw [isNash_iff (fun i => by fin_cases i <;> simp [line3])]
  have hφ' : 1 - φ ^ 2 * 2 ≠ 0 := by intro h; apply hφ; linarith
  funext i
  fin_cases i <;>
    simp [line3, mulVec, dotProduct, Fin.sum_univ_three] <;>
    field_simp <;> ring

end

end Unification.Signalling.GameTheory.KeyPlayer

#print axioms Unification.Signalling.GameTheory.KeyPlayer.isNash_iff
#print axioms Unification.Signalling.GameTheory.KeyPlayer.nash_eq_bonacich
#print axioms Unification.Signalling.GameTheory.KeyPlayer.bonacich_series
#print axioms Unification.Signalling.GameTheory.KeyPlayer.line3_effort
