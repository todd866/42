/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Anthro.Ecology.TrophicAnchor.TrophicChain
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-!
# General `n`-species food webs: press perturbations, path sums, and indeterminacy

Generalises the flat four-compartment chain of `Anthro.Ecology.TrophicAnchor.TrophicChain` to an
arbitrary `n`-species community matrix `A : Matrix ι ι ℝ` (cf. Yodzis 1988, *Ecology* 69(2):508–515,
doi `10.2307/1940449`).

## Press perturbations as inverse community-matrix entries

Linearised around equilibrium, a sustained press input `δp` produces equilibrium shift `δx`
satisfying `A *ᵥ δx + δp = 0`. For unit press mortality on species `j` (`δp = -Pi.single j 1`,
equivalently `A *ᵥ δx = Pi.single j 1`), the equilibrium response of species `i` is the inverse
entry `(A⁻¹) i j` (`press_response_eq_inv`).

## Main results

* `press_response_general`, `press_response_eq_inv` (PROVED): for invertible `A` (`A.det ≠ 0`),
  solving `A *ᵥ δx + δp = 0` gives `δx = -(A⁻¹ *ᵥ δp)`, and solving `A *ᵥ δx = Pi.single j 1`
  gives `δx i = A⁻¹ i j`.
* `mem_simplePaths_iff` (PROVED): `p ∈ simplePaths S j i` iff `p` is a duplicate-free vertex
  list inside `S` starting at `j` and ending at `i`.
* `adjugate_submatrix_eq_sum_simplePaths`, `inv_eq_path_sum`, `press_response_path_expansion`
  (PROVED, cf. Yodzis 1988): for EVERY invertible `n`-species community matrix `A`, every pair
  `(i, j)`, and any press solution `A *ᵥ δx = Pi.single j 1`,
  `δx i = A⁻¹ i j = (A.det)⁻¹ * ∑ p ∈ simplePaths univ j i, (-1)^(p.length - 1) * pathWeight A p * compFeedback A univ p`,
  where `pathWeight A p` multiplies the direct interaction entries `A v u` along the simple
  directed path `p` from `j` to `i`, and `compFeedback A univ p` is the determinant of the
  complementary subweb off `p`.
* `trophicChain_jacobian_press_neg` (PROVED): in the linearised four-species `TrophicChain`
  special case `(V, H_m, H_M, P)`, `(J⁻¹) V P = -(K_V * g_m) / (r_V * e_P * a * P*) < 0`
  unconditionally under `Viable`.
* `webs_strictly_dissipative`, `webs_same_lumped_matrix`,
  `yodzis_indeterminacy_same_lumping_opposite_sign` (PROVED, cf. Yodzis 1988): exhibits two
  strictly dissipative (`x ⬝ᵥ (A *ᵥ x) < 0` for all `x ≠ 0`, hence stable) five-species webs
  (`parallelWeb` vs `mesopredatorWeb`) over the same four trophic guilds `(V, H_m, H_M, P)` that
  agree identically on EVERY entry of the `4 × 4` lumped guild matrix, yet produce **strictly
  opposite vegetation-response signs** both under apex-predator press removal
  (`(A₁⁻¹) V P₁ = -2/21 < 0` vs `(A₂⁻¹) V P₁ = +11/105 > 0`) and under uniform predator-guild
  press removal (`-4/21 < 0` vs `+4/105 > 0`).
-/

namespace Anthro.Ecology.TrophicAnchor.FoodWebIndeterminacy

open Matrix Finset BigOperators
open Anthro.Ecology.TrophicAnchor.TrophicChain

noncomputable section

/-! ### 1. Press-perturbation response as an entry of `A⁻¹` -/

/-- PROVED. **Linear press-perturbation equation:** if `A` is nonsingular (`A.det ≠ 0`) and
`A *ᵥ δx + δp = 0`, then `δx = -(A⁻¹ *ᵥ δp)`. -/
theorem press_response_general {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hdet : A.det ≠ 0) (δx δp : ι → ℝ)
    (heq : A *ᵥ δx + δp = 0) :
    δx = -(A⁻¹ *ᵥ δp) := by
  have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hdet
  have hmul : A *ᵥ δx = -δp := eq_neg_of_add_eq_zero_left heq
  have hinv := congrArg (fun v => A⁻¹ *ᵥ v) hmul
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hunit, Matrix.one_mulVec,
    Matrix.mulVec_neg] at hinv
  exact hinv

/-- PROVED. **Unit press mortality response:** if `A.det ≠ 0` and `A *ᵥ δx = Pi.single j 1`
(sustained unit removal press on species `j`, i.e. `δp = -Pi.single j 1`), then the equilibrium
shift of every species `i` is `δx i = A⁻¹ i j`. -/
theorem press_response_eq_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hdet : A.det ≠ 0) (j : ι) (δx : ι → ℝ)
    (heq : A *ᵥ δx = Pi.single j 1) (i : ι) :
    δx i = A⁻¹ i j := by
  have h := press_response_general A hdet δx (-Pi.single j 1) (by rw [heq, add_neg_cancel])
  rw [h, Matrix.mulVec_neg, neg_neg, Matrix.mulVec_single]
  simp [Matrix.col_apply]

/-! ### 2. Exact path-sum expansion of `(A⁻¹) i j` over simple directed web paths -/

/-- DEFINITION. All duplicate-free directed paths from `j` to `i` using vertices in `S`. -/
def simplePaths {ι : Type*} [DecidableEq ι] (S : Finset ι) (j i : ι) : Finset (List ι) :=
  if hj : j ∈ S then
    if i ∈ S then
      if j = i then {[j]}
      else (S.erase j).biUnion fun k =>
        (simplePaths (S.erase j) k i).image (List.cons j)
    else ∅
  else ∅
termination_by S.card
decreasing_by
  exact Finset.card_erase_lt_of_mem hj

/-- PROVED. **Exact characterisation of `simplePaths`:** a vertex list `p` lies in
`simplePaths S j i` iff `p` is duplicate-free (`p.Nodup`), starts at `j`, ends at `i`, and
stays inside `S`. -/
theorem mem_simplePaths_iff {ι : Type*} [DecidableEq ι] (S : Finset ι) (j i : ι) (p : List ι) :
    p ∈ simplePaths S j i ↔
      p.Nodup ∧ p.head? = some j ∧ p.getLast? = some i ∧ ∀ x ∈ p, x ∈ S := by
  induction hcard : S.card using Nat.strong_induction_on generalizing S j i p with
  | _ n ih =>
    rw [simplePaths]
    split_ifs with hj hi hji
    · subst hji
      simp only [Finset.mem_singleton]
      constructor
      · rintro rfl
        refine ⟨List.nodup_singleton _, rfl, rfl, ?_⟩
        intro x hx; simp only [List.mem_singleton] at hx; rwa [hx]
      · rintro ⟨hnodup, hhead, hlast, _⟩
        cases p with
        | nil => simp at hhead
        | cons a tl =>
          simp only [List.head?_cons, Option.some.injEq] at hhead
          subst hhead
          cases tl with
          | nil => rfl
          | cons b rest =>
            have hmem_last : a ∈ b :: rest := by
              have hgl : (a :: b :: rest).getLast? = (b :: rest).getLast? := by
                simp [List.getLast?_cons_cons]
              rw [hgl] at hlast
              exact List.mem_of_getLast? hlast
            exact absurd hmem_last (List.nodup_cons.mp hnodup).1
    · simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_erase]
      constructor
      · rintro ⟨k, ⟨hkj, hkS⟩, q, hq, rfl⟩
        have hlt : (S.erase j).card < n := by rw [← hcard]; exact Finset.card_erase_lt_of_mem hj
        obtain ⟨hq_nd, hq_head, hq_last, hq_sub⟩ := (ih _ hlt (S.erase j) k i q rfl).mp hq
        have hj_not_q : j ∉ q := fun hjq => (Finset.mem_erase.mp (hq_sub j hjq)).1 rfl
        have hq_ne : q ≠ [] := by
          intro hnil; rw [hnil] at hq_head; simp at hq_head
        refine ⟨List.nodup_cons.mpr ⟨hj_not_q, hq_nd⟩, rfl, ?_, ?_⟩
        · cases q with
          | nil => exact absurd rfl hq_ne
          | cons a rest => simpa using hq_last
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hxq
          · exact hj
          · exact (Finset.mem_erase.mp (hq_sub x hxq)).2
      · rintro ⟨hnodup, hhead, hlast, hsub⟩
        cases p with
        | nil => simp at hhead
        | cons a tl =>
          simp only [List.head?_cons, Option.some.injEq] at hhead
          subst hhead
          cases tl with
          | nil =>
            simp at hlast
            exact absurd hlast hji
          | cons k rest =>
            obtain ⟨ha_not, htl_nd⟩ := List.nodup_cons.mp hnodup
            have hkj : k ≠ a := fun h => ha_not (by simp [h])
            have hkS : k ∈ S := hsub k (by simp)
            refine ⟨k, ⟨hkj, hkS⟩, k :: rest, ?_, rfl⟩
            have hlt : (S.erase a).card < n := by
              rw [← hcard]; exact Finset.card_erase_lt_of_mem hj
            rw [ih _ hlt (S.erase a) k i (k :: rest) rfl]
            refine ⟨htl_nd, rfl, ?_, ?_⟩
            · simpa using hlast
            · intro x hx
              refine Finset.mem_erase.mpr ⟨fun hxa => ha_not (hxa ▸ hx), hsub x (by simp [hx])⟩
    · simp only [Finset.notMem_empty, false_iff]
      rintro ⟨_, _, hlast, hsub⟩
      exact hi (hsub i (List.mem_of_getLast? hlast))
    · simp only [Finset.notMem_empty, false_iff]
      rintro ⟨_, hhead, _, hsub⟩
      exact hj (hsub j (List.mem_of_head? hhead))

/-- DEFINITION. Product of direct interaction coefficients `A v u` along a directed path
`u₀ → u₁ → ⋯ → u_m` (where `A v u` is the direct effect of species `u` on species `v`). -/
def pathWeight {ι : Type*} (A : Matrix ι ι ℝ) : List ι → ℝ
  | [] => 1
  | [_] => 1
  | u :: v :: rest => A v u * pathWeight A (v :: rest)

/-- DEFINITION. Complementary vertex subset `S \ p`. -/
def compSet {ι : Type*} [DecidableEq ι] (S : Finset ι) (p : List ι) : Finset ι :=
  S.filter (· ∉ p)

/-- DEFINITION. Complementary subweb feedback determinant off a vertex list `p` inside `S`:
`det (A restricted to S \ p)`. -/
def compFeedback {ι : Type*} [DecidableEq ι] (A : Matrix ι ι ℝ) (S : Finset ι) (p : List ι) : ℝ :=
  (A.submatrix (Subtype.val : {x : ι // x ∈ compSet S p} → ι) Subtype.val).det

/-- PROVED. Adjugate entry as a sum over permutations mapping `i ↦ j`. -/
lemma adjugate_eq_sum_perm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (i j : ι) :
    A.adjugate i j =
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm ι => σ i = j),
        (Equiv.Perm.sign σ : ℝ) * ∏ c ∈ Finset.univ.erase i, A (σ c) c := by
  rw [Matrix.adjugate_apply, Matrix.det_apply]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases hσ : σ i = j
  · simp only [hσ, ↓reduceIte, Units.smul_def, zsmul_eq_mul]
    congr 1
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hi_term : A.updateRow j (Pi.single i 1) (σ i) i = 1 := by
      rw [hσ, Matrix.updateRow_self, Pi.single_eq_same]
    rw [hi_term, one_mul]
    refine Finset.prod_congr rfl fun c hc => ?_
    have hci : c ≠ i := (Finset.mem_erase.mp hc).1
    have hσc : σ c ≠ j := fun h => hci (σ.injective (h.trans hσ.symm))
    rw [Matrix.updateRow_ne hσc]
  · simp only [hσ, ↓reduceIte, Units.smul_def, zsmul_eq_mul]
    have hprod0 : ∏ c : ι, A.updateRow j (Pi.single i 1) (σ c) c = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ (σ⁻¹ j)) ?_
      have hinv : σ (σ⁻¹ j) = j := σ.apply_symm_apply j
      rw [hinv, Matrix.updateRow_self]
      have hne : σ⁻¹ j ≠ i := fun h => hσ (by rw [← h, hinv])
      exact Pi.single_eq_of_ne hne 1
    rw [hprod0, mul_zero]

/-- PROVED. Diagonal adjugate entry equals the principal complementary minor determinant. -/
lemma adjugate_diag {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (i : ι) :
    A.adjugate i i =
      (A.submatrix (Subtype.val : {x : ι // x ≠ i} → ι) Subtype.val).det := by
  rw [adjugate_eq_sum_perm, Matrix.det_apply]
  refine (Finset.sum_bij (fun (τ : Equiv.Perm {x : ι // x ≠ i}) _ => Equiv.Perm.ofSubtype τ)
    ?_ ?_ ?_ ?_).symm
  · intro τ _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Equiv.Perm.ofSubtype_apply_of_not_mem τ (by simp)
  · intro τ₁ _ τ₂ _ h
    ext ⟨x, hx⟩
    have h1 := congrArg (fun σ => σ x) h
    change Equiv.Perm.ofSubtype τ₁ x = Equiv.Perm.ofSubtype τ₂ x at h1
    rw [Equiv.Perm.ofSubtype_apply_of_mem τ₁ hx, Equiv.Perm.ofSubtype_apply_of_mem τ₂ hx] at h1
    exact h1
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    have hmem : ∀ x : ι, σ x ≠ i ↔ x ≠ i := fun x =>
      ⟨fun h hx => h (hx ▸ hσ), fun hx h => hx (σ.injective (h.trans hσ.symm))⟩
    let τ : Equiv.Perm {y : ι // y ≠ i} := Equiv.Perm.subtypePerm σ hmem
    refine ⟨τ, Finset.mem_univ _, ?_⟩
    ext x
    by_cases hx : x = i
    · subst hx
      have hnot : ¬ (x ≠ x) := not_not.mpr rfl
      rw [Equiv.Perm.ofSubtype_apply_of_not_mem τ hnot, hσ]
    · rw [Equiv.Perm.ofSubtype_apply_of_mem τ hx]
      rfl
  · intro τ _
    simp only [Units.smul_def, zsmul_eq_mul, Equiv.Perm.sign_ofSubtype]
    congr 1
    refine Finset.prod_bij (fun (c : {x : ι // x ≠ i}) _ => c.1) ?_ ?_ ?_ ?_
    · intro c _; exact Finset.mem_erase.mpr ⟨c.2, Finset.mem_univ _⟩
    · intro c₁ _ c₂ _ h; exact Subtype.ext h
    · intro c hc; exact ⟨⟨c, (Finset.mem_erase.mp hc).1⟩, Finset.mem_univ _, rfl⟩
    · intro c _
      simp [Matrix.submatrix_apply]

/-- PROVED. **First-step path recurrence for the adjugate:** for any `i ≠ j`,
`A.adjugate i j = - ∑ k ≠ j, A k j * (A_{V \ {j}}).adjugate i k`. -/
theorem adjugate_step {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) {i j : ι} (hij : i ≠ j) :
    A.adjugate i j =
      - ∑ k : {x : ι // x ≠ j},
          A k.1 j *
            (A.submatrix (Subtype.val : {x : ι // x ≠ j} → ι) Subtype.val).adjugate ⟨i, hij⟩ k := by
  let ι' := {x : ι // x ≠ j}
  let B : Matrix ι' ι' ℝ := A.submatrix Subtype.val Subtype.val
  change A.adjugate i j = - ∑ k : ι', A k.1 j * B.adjugate ⟨i, hij⟩ k
  have hRHS :
      - ∑ k : ι', A k.1 j * B.adjugate ⟨i, hij⟩ k =
        ∑ p ∈ (Finset.univ : Finset ι').sigma
            (fun k => Finset.univ.filter (fun τ : Equiv.Perm ι' => τ ⟨i, hij⟩ = k)),
          (-(Equiv.Perm.sign p.2 : ℝ)) * (A p.1.1 j * ∏ c ∈ Finset.univ.erase ⟨i, hij⟩, B (p.2 c) c) := by
    rw [Finset.sum_sigma, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [adjugate_eq_sum_perm B ⟨i, hij⟩ k, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun τ _ => ?_
    ring
  rw [hRHS, adjugate_eq_sum_perm A i j]
  refine (Finset.sum_bij
    (fun (p : Σ _ : ι', Equiv.Perm ι') _ => Equiv.swap j p.1.1 * Equiv.Perm.ofSubtype p.2)
    ?_ ?_ ?_ ?_).symm
  · rintro ⟨k, τ⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change Equiv.swap j k.1 (Equiv.Perm.ofSubtype τ i) = j
    rw [Equiv.Perm.ofSubtype_apply_of_mem τ hij, hp, Equiv.swap_apply_right]
  · rintro ⟨k₁, τ₁⟩ _ ⟨k₂, τ₂⟩ _ heq
    have hk : k₁ = k₂ := by
      apply Subtype.ext
      have h := congrArg (fun σ => σ j) heq
      change Equiv.swap j k₁.1 (Equiv.Perm.ofSubtype τ₁ j) =
        Equiv.swap j k₂.1 (Equiv.Perm.ofSubtype τ₂ j) at h
      have hnot : ¬ (j ≠ j) := not_not.mpr rfl
      rw [Equiv.Perm.ofSubtype_apply_of_not_mem τ₁ hnot,
        Equiv.Perm.ofSubtype_apply_of_not_mem τ₂ hnot,
        Equiv.swap_apply_left, Equiv.swap_apply_left] at h
      exact h
    subst hk
    have hτ : τ₁ = τ₂ := by
      have hsub := mul_left_cancel heq
      ext ⟨x, hx⟩
      have hx' := congrArg (fun σ => σ x) hsub
      change Equiv.Perm.ofSubtype τ₁ x = Equiv.Perm.ofSubtype τ₂ x at hx'
      rw [Equiv.Perm.ofSubtype_apply_of_mem τ₁ hx, Equiv.Perm.ofSubtype_apply_of_mem τ₂ hx] at hx'
      exact hx'
    subst hτ
    rfl
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    have hσj_ne : σ j ≠ j := fun h => hij (σ.injective (hσ.trans h.symm))
    let k : ι' := ⟨σ j, hσj_ne⟩
    let σ' : Equiv.Perm ι := Equiv.swap j (σ j) * σ
    have hσ'j : σ' j = j := by
      change Equiv.swap j (σ j) (σ j) = j
      exact Equiv.swap_apply_right _ _
    have hmem : ∀ x : ι, σ' x ≠ j ↔ x ≠ j := fun x =>
      ⟨fun h hx => h (hx ▸ hσ'j), fun hx h => hx (σ'.injective (h.trans hσ'j.symm))⟩
    let τ : Equiv.Perm ι' := Equiv.Perm.subtypePerm σ' hmem
    refine ⟨⟨k, τ⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and]
      apply Subtype.ext
      change Equiv.swap j (σ j) (σ i) = σ j
      rw [hσ, Equiv.swap_apply_left]
    · ext x
      have hof : Equiv.Perm.ofSubtype τ = σ' := by
        ext y
        by_cases hy : y = j
        · subst hy
          have hnot : ¬ (y ≠ y) := not_not.mpr rfl
          rw [Equiv.Perm.ofSubtype_apply_of_not_mem τ hnot, hσ'j]
        · rw [Equiv.Perm.ofSubtype_apply_of_mem τ hy]
          rfl
      rw [hof]
      change Equiv.swap j (σ j) (Equiv.swap j (σ j) (σ x)) = σ x
      exact Equiv.swap_apply_self _ _ _
  · rintro ⟨k, τ⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp
    have hsign : (Equiv.Perm.sign (Equiv.swap j k.1 * Equiv.Perm.ofSubtype τ) : ℝ) =
        -(Equiv.Perm.sign τ : ℝ) := by
      rw [map_mul, Equiv.Perm.sign_swap k.2.symm, Equiv.Perm.sign_ofSubtype]
      simp
    rw [hsign]
    congr 1
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩
    rw [← Finset.mul_prod_erase (Finset.univ.erase i) _ hj_mem]
    have hj_val : (Equiv.swap j k.1 * Equiv.Perm.ofSubtype τ) j = k.1 := by
      change Equiv.swap j k.1 (Equiv.Perm.ofSubtype τ j) = k.1
      have hnot : ¬ (j ≠ j) := not_not.mpr rfl
      rw [Equiv.Perm.ofSubtype_apply_of_not_mem τ hnot, Equiv.swap_apply_left]
    rw [hj_val]
    congr 1
    refine Finset.prod_bij (fun (c : ι') _ => c.1) ?_ ?_ ?_ ?_
    · intro c hc
      have hci : c.1 ≠ i := fun h => (Finset.mem_erase.mp hc).1 (Subtype.ext h)
      exact Finset.mem_erase.mpr ⟨c.2, Finset.mem_erase.mpr ⟨hci, Finset.mem_univ _⟩⟩
    · intro c₁ _ c₂ _ h; exact Subtype.ext h
    · intro c hc
      have h1 := Finset.mem_erase.mp hc
      have h2 := Finset.mem_erase.mp h1.2
      exact ⟨⟨c, h1.1⟩, Finset.mem_erase.mpr ⟨fun h => h2.1 (congrArg Subtype.val h), Finset.mem_univ _⟩, rfl⟩
    · intro c hc
      have hci : c ≠ ⟨i, hij⟩ := (Finset.mem_erase.mp hc).1
      have hτc_ne_k : (τ c).1 ≠ k.1 := fun h => hci (τ.injective (Subtype.ext h |>.trans hp.symm))
      have hτc_ne_j : (τ c).1 ≠ j := (τ c).2
      have hact : (Equiv.swap j k.1 * Equiv.Perm.ofSubtype τ) c.1 = (τ c).1 := by
        change Equiv.swap j k.1 (Equiv.Perm.ofSubtype τ c.1) = (τ c).1
        rw [Equiv.Perm.ofSubtype_apply_of_mem τ c.2,
          Equiv.swap_apply_of_ne_of_ne hτc_ne_j hτc_ne_k]
      rw [hact]
      rfl

/-- PROVED. **Adjugate as a signed sum over all simple directed paths (subweb induction):**
for any subset `S` and `j, i ∈ S`, the `(i, j)` adjugate entry of `A` restricted to `S` equals
`∑ p ∈ simplePaths S j i, (-1)^(p.length - 1) * pathWeight A p * compFeedback A S p`. -/
theorem adjugate_submatrix_eq_sum_simplePaths {ι : Type*} [DecidableEq ι]
    (A : Matrix ι ι ℝ) (S : Finset ι) {j i : ι} (hj : j ∈ S) (hi : i ∈ S) :
    (A.submatrix (Subtype.val : {x : ι // x ∈ S} → ι) Subtype.val).adjugate ⟨i, hi⟩ ⟨j, hj⟩ =
      ∑ p ∈ simplePaths S j i,
        (-1 : ℝ) ^ (p.length - 1) * pathWeight A p * compFeedback A S p := by
  induction hcard : S.card using Nat.strong_induction_on generalizing S j i with
  | _ n ih =>
    by_cases hji : j = i
    · subst hji
      rw [simplePaths]
      simp only [hj, ↓reduceDIte, ↓reduceIte, Finset.sum_singleton, List.length_singleton,
        Nat.sub_self, pow_zero, one_mul, pathWeight]
      rw [adjugate_diag]
      unfold compFeedback
      let e : {x : {y : ι // y ∈ S} // x ≠ ⟨j, hj⟩} ≃ {x : ι // x ∈ compSet S [j]} :=
        { toFun := fun x => ⟨x.1.1, Finset.mem_filter.mpr ⟨x.1.2, by
            simp only [List.mem_singleton]
            exact fun h => x.2 (Subtype.ext h)⟩⟩
          invFun := fun x => ⟨⟨x.1, (Finset.mem_filter.mp x.2).1⟩, fun h =>
            (Finset.mem_filter.mp x.2).2 (by
              simp only [List.mem_singleton]
              exact congrArg Subtype.val h)⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
          right_inv := fun ⟨_, _⟩ => rfl }
      have hsub : (A.submatrix (Subtype.val : {x : ι // x ∈ S} → ι) Subtype.val).submatrix
            (Subtype.val : {x : {y : ι // y ∈ S} // x ≠ ⟨j, hj⟩} → {y : ι // y ∈ S}) Subtype.val =
          (A.submatrix (Subtype.val : {x : ι // x ∈ compSet S [j]} → ι) Subtype.val).submatrix e e := by
        ext a b; rfl
      rw [hsub, Matrix.det_submatrix_equiv_self]
    · have hij_sub : (⟨i, hi⟩ : {x : ι // x ∈ S}) ≠ ⟨j, hj⟩ :=
        fun h => hji (congrArg Subtype.val h).symm
      rw [adjugate_step _ hij_sub]
      rw [simplePaths]
      simp only [hj, hi, hji, ↓reduceDIte, ↓reduceIte]
      have hdisj : Set.PairwiseDisjoint (S.erase j : Set ι)
          (fun k => (simplePaths (S.erase j) k i).image (List.cons j)) := by
        intro k₁ _ k₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro l hl₁ hl₂
        obtain ⟨q₁, hq₁, rfl⟩ := Finset.mem_image.mp hl₁
        obtain ⟨q₂, hq₂, heq⟩ := Finset.mem_image.mp hl₂
        have hqq : q₂ = q₁ := (List.cons.inj heq).2
        rw [hqq] at hq₂
        have hh1 := ((mem_simplePaths_iff (S.erase j) k₁ i q₁).mp hq₁).2.1
        have hh2 := ((mem_simplePaths_iff (S.erase j) k₂ i q₁).mp hq₂).2.1
        rw [hh1] at hh2
        exact hne (Option.some.inj hh2)
      rw [Finset.sum_biUnion hdisj]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij
        (fun (k : {x : {y : ι // y ∈ S} // x ≠ ⟨j, hj⟩}) _ => k.1.1) ?_ ?_ ?_ ?_
      · intro k _
        exact Finset.mem_erase.mpr ⟨fun h => k.2 (Subtype.ext h), k.1.2⟩
      · intro k₁ _ k₂ _ h; exact Subtype.ext (Subtype.ext h)
      · intro k hk
        obtain ⟨hkj, hkS⟩ := Finset.mem_erase.mp hk
        exact ⟨⟨⟨k, hkS⟩, fun h => hkj (congrArg Subtype.val h)⟩, Finset.mem_univ _, rfl⟩
      · intro k _
        have hk_mem : k.1.1 ∈ S.erase j :=
          Finset.mem_erase.mpr ⟨fun h => k.2 (Subtype.ext h), k.1.2⟩
        have hi_mem : i ∈ S.erase j := Finset.mem_erase.mpr ⟨Ne.symm hji, hi⟩
        let eS : {x : {y : ι // y ∈ S} // x ≠ ⟨j, hj⟩} ≃ {x : ι // x ∈ S.erase j} :=
          { toFun := fun x => ⟨x.1.1, Finset.mem_erase.mpr ⟨fun h => x.2 (Subtype.ext h), x.1.2⟩⟩
            invFun := fun x => ⟨⟨x.1, (Finset.mem_erase.mp x.2).2⟩,
              fun h => (Finset.mem_erase.mp x.2).1 (congrArg Subtype.val h)⟩
            left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
            right_inv := fun ⟨_, _⟩ => rfl }
        have hM : (A.submatrix (Subtype.val : {x : ι // x ∈ S} → ι) Subtype.val).submatrix
              (Subtype.val : {x : {y : ι // y ∈ S} // x ≠ ⟨j, hj⟩} → {y : ι // y ∈ S}) Subtype.val =
            (A.submatrix (Subtype.val : {x : ι // x ∈ S.erase j} → ι) Subtype.val).submatrix eS eS := by
          ext a b; rfl
        rw [hM, Matrix.adjugate_submatrix_equiv_self]
        change -(A k.1.1 j *
          (A.submatrix (Subtype.val : {x : ι // x ∈ S.erase j} → ι) Subtype.val).adjugate
            ⟨i, hi_mem⟩ ⟨k.1.1, hk_mem⟩) = _
        have hlt : (S.erase j).card < n := by
          rw [← hcard]; exact Finset.card_erase_lt_of_mem hj
        rw [ih _ hlt (S.erase j) hk_mem hi_mem rfl]
        rw [Finset.sum_image (fun a _ b _ h => (List.cons.inj h).2)]
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun q hq => ?_
        obtain ⟨_, hq_head, _, _⟩ := (mem_simplePaths_iff (S.erase j) k.1.1 i q).mp hq
        cases q with
        | nil => simp at hq_head
        | cons a rest =>
          simp only [List.head?_cons, Option.some.injEq] at hq_head
          subst hq_head
          have hlen : (j :: k.1.1 :: rest).length - 1 = (k.1.1 :: rest).length - 1 + 1 := by simp
          have hpow : (-1 : ℝ) ^ ((j :: k.1.1 :: rest).length - 1) =
              -((-1 : ℝ) ^ ((k.1.1 :: rest).length - 1)) := by
            rw [hlen, pow_succ]; ring
          have hwt : pathWeight A (j :: k.1.1 :: rest) =
              A k.1.1 j * pathWeight A (k.1.1 :: rest) := rfl
          have hcomp : compFeedback A S (j :: k.1.1 :: rest) =
              compFeedback A (S.erase j) (k.1.1 :: rest) := by
            unfold compFeedback
            let ec : {x : ι // x ∈ compSet S (j :: k.1.1 :: rest)} ≃
                {x : ι // x ∈ compSet (S.erase j) (k.1.1 :: rest)} :=
              { toFun := fun x =>
                  have hx := Finset.mem_filter.mp x.2
                  ⟨x.1, Finset.mem_filter.mpr
                    ⟨Finset.mem_erase.mpr ⟨fun h => hx.2 (by rw [h]; exact List.mem_cons_self), hx.1⟩,
                     fun h => hx.2 (List.mem_cons_of_mem j h)⟩⟩
                invFun := fun x =>
                  have hx := Finset.mem_filter.mp x.2
                  have hx' := Finset.mem_erase.mp hx.1
                  ⟨x.1, Finset.mem_filter.mpr ⟨hx'.2, fun h => by
                    rcases List.mem_cons.mp h with hxj | hrest
                    · exact hx'.1 hxj
                    · exact hx.2 hrest⟩⟩
                left_inv := fun ⟨_, _⟩ => rfl
                right_inv := fun ⟨_, _⟩ => rfl }
            have hsub2 : A.submatrix (Subtype.val : {x : ι // x ∈ compSet S (j :: k.1.1 :: rest)} → ι) Subtype.val =
                (A.submatrix (Subtype.val : {x : ι // x ∈ compSet (S.erase j) (k.1.1 :: rest)} → ι) Subtype.val).submatrix ec ec := by
              ext a b; rfl
            rw [hsub2, Matrix.det_submatrix_equiv_self]
          rw [hpow, hwt, hcomp]
          ring

/-- PROVED (cf. Yodzis 1988, *Ecology* 69(2):508–515).
**Exact signed path-sum expansion of the inverse community matrix:**
for ANY `n`-species community matrix `A` and any species pair `(i, j)`,
`A⁻¹ i j` equals `(A.det)⁻¹` times the signed sum over all simple directed paths `p` from `j` to `i`,
weighted by `(-1)^(p.length - 1) * pathWeight A p` and the complementary subweb determinant
`compFeedback A univ p`. -/
theorem inv_eq_path_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (i j : ι) :
    A⁻¹ i j = (A.det)⁻¹ *
      ∑ p ∈ simplePaths Finset.univ j i,
        (-1 : ℝ) ^ (p.length - 1) * pathWeight A p * compFeedback A Finset.univ p := by
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  congr 1
  let eU : {x : ι // x ∈ (Finset.univ : Finset ι)} ≃ ι :=
    { toFun := Subtype.val
      invFun := fun x => ⟨x, Finset.mem_univ x⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => rfl }
  have hsub : A.submatrix (Subtype.val : {x : ι // x ∈ (Finset.univ : Finset ι)} → ι) Subtype.val =
      A.submatrix eU eU := rfl
  have hadj := adjugate_submatrix_eq_sum_simplePaths A Finset.univ (Finset.mem_univ j) (Finset.mem_univ i)
  rw [hsub, Matrix.adjugate_submatrix_equiv_self] at hadj
  exact hadj

/-- PROVED (cf. Yodzis 1988). **Press-perturbation equilibrium response as a signed path sum:**
for any invertible `n`-species community matrix `A` (`A.det ≠ 0`) and equilibrium shift `δx`
solving `A *ᵥ δx = Pi.single j 1`, the response of species `i` equals the signed sum over all
simple directed paths from `j` to `i`. -/
theorem press_response_path_expansion {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hdet : A.det ≠ 0) (j : ι) (δx : ι → ℝ)
    (heq : A *ᵥ δx = Pi.single j 1) (i : ι) :
    δx i = (A.det)⁻¹ *
      ∑ p ∈ simplePaths Finset.univ j i,
        (-1 : ℝ) ^ (p.length - 1) * pathWeight A p * compFeedback A Finset.univ p := by
  rw [press_response_eq_inv A hdet j δx heq i, inv_eq_path_sum]

/-! ### 3. Flat four-species `TrophicChain` Jacobian as a special case -/

/-- DEFINITION. The four trophic guilds of the lumped flat model (`TrophicChain`). -/
inductive Guild4 where
  | veg
  | midHerb
  | megaHerb
  | pred
  deriving DecidableEq, Repr

/-- DEFINITION. Equivalence `Guild4 ≃ Fin 4`. -/
def guild4Equiv : Guild4 ≃ Fin 4 where
  toFun
    | .veg => 0
    | .midHerb => 1
    | .megaHerb => 2
    | .pred => 3
  invFun
    | ⟨0, _⟩ => .veg
    | ⟨1, _⟩ => .midHerb
    | ⟨2, _⟩ => .megaHerb
    | ⟨3, _⟩ => .pred
  left_inv x := by cases x <;> rfl
  right_inv := fun ⟨k, hk⟩ => by interval_cases k <;> rfl

instance : Fintype Guild4 := Fintype.ofEquiv (Fin 4) guild4Equiv.symm

/-- DEFINITION. Linearised community matrix (Jacobian at the intact equilibrium) of the
four-compartment `TrophicChain` model `(V, H_m, H_M, P)`. -/
def trophicChainJacobian (p : TrophicChain.Params) : Matrix Guild4 Guild4 ℝ
  | .veg, .veg => -(p.veg.r / p.veg.K) * p.eqV .intact
  | .veg, .midHerb => -p.g_m * p.eqV .intact
  | .veg, .megaHerb => -p.g_M * p.eqV .intact
  | .veg, .pred => 0
  | .midHerb, .veg => p.e_m * p.g_m * p.eqHm .intact
  | .midHerb, .midHerb => -p.c_m * p.eqHm .intact
  | .midHerb, .megaHerb => 0
  | .midHerb, .pred => -p.a * p.eqHm .intact
  | .megaHerb, .veg => 0
  | .megaHerb, .midHerb => 0
  | .megaHerb, .megaHerb => -p.r_M
  | .megaHerb, .pred => 0
  | .pred, .veg => 0
  | .pred, .midHerb => p.e_P * p.a * p.eqP .intact
  | .pred, .megaHerb => 0
  | .pred, .pred => 0

/-- PROVED. **The flat four-species chain is the single-path special case:**
for any viable `TrophicChain.Params`, the linearised community matrix `J = trophicChainJacobian p`
has strictly positive determinant and strictly negative predator-removal press response
`(J⁻¹) .veg .pred = -(p.veg.K * p.g_m) / (p.veg.r * p.e_P * p.a * p.eqP .intact) < 0`
(carrying the single path `pred → midHerb → veg`). -/
theorem trophicChain_jacobian_press_neg (p : TrophicChain.Params) (hv : p.Viable) :
    let J := trophicChainJacobian p
    0 < J.det ∧
    J⁻¹ .veg .pred = -(p.veg.K * p.g_m) / (p.veg.r * p.e_P * p.a * p.eqP .intact) ∧
    J⁻¹ .veg .pred < 0 := by
  intro J
  have hpos := p.active_pos hv
  have hV : 0 < p.eqV .intact := hpos.1
  have hHm : 0 < p.eqHm .intact := hpos.2.2.2.2.1
  have hP : 0 < p.eqP .intact := hpos.2.2.2.2.2.2.2.2.1
  have hdet_eq : J.det =
      p.r_M * (p.veg.r / p.veg.K * p.eqV .intact) * (p.a * p.eqHm .intact) *
        (p.e_P * p.a * p.eqP .intact) := by
    rw [← Matrix.det_submatrix_equiv_self guild4Equiv.symm J, Matrix.det_succ_row_zero]
    simp [Matrix.det_fin_three, Fin.sum_univ_four, Fin.succAbove, guild4Equiv, J, trophicChainJacobian]
    ring
  have hdet_pos : 0 < J.det := by
    rw [hdet_eq]
    have h1 : 0 < p.veg.r / p.veg.K * p.eqV .intact := mul_pos (div_pos p.veg.hr p.veg.hK) hV
    have h2 : 0 < p.a * p.eqHm .intact := mul_pos p.ha hHm
    have h3 : 0 < p.e_P * p.a * p.eqP .intact := mul_pos (mul_pos p.he_P p.ha) hP
    exact mul_pos (mul_pos (mul_pos p.hr_M h1) h2) h3
  have hadj_eq : J.adjugate .veg .pred =
      -(p.r_M * (p.g_m * p.eqV .intact) * (p.a * p.eqHm .intact)) := by
    rw [Matrix.adjugate_apply, ← Matrix.det_submatrix_equiv_self guild4Equiv.symm,
      Matrix.det_succ_row_zero]
    simp [Matrix.det_fin_three, Fin.sum_univ_four, Fin.succAbove, guild4Equiv, J,
      trophicChainJacobian, Matrix.updateRow_apply]
    ring
  have hinv_eq : J⁻¹ .veg .pred = -(p.veg.K * p.g_m) / (p.veg.r * p.e_P * p.a * p.eqP .intact) := by
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', hadj_eq, hdet_eq]
    have hrM : p.r_M ≠ 0 := p.hr_M.ne'
    have hr : p.veg.r ≠ 0 := p.veg.hr.ne'
    have hK : p.veg.K ≠ 0 := p.veg.hK.ne'
    have hV' : p.eqV .intact ≠ 0 := hV.ne'
    have hHm' : p.eqHm .intact ≠ 0 := hHm.ne'
    have ha : p.a ≠ 0 := p.ha.ne'
    have heP : p.e_P ≠ 0 := p.he_P.ne'
    have hP' : p.eqP .intact ≠ 0 := hP.ne'
    field_simp [hrM, hr, hK, hV', hHm', ha, heP, hP']
  have hinv_neg : J⁻¹ .veg .pred < 0 := by
    rw [hinv_eq]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (mul_pos p.veg.hK p.hg_m))
      (mul_pos (mul_pos (mul_pos p.veg.hr p.he_P) p.ha) hP)
  exact ⟨hdet_pos, hinv_eq, hinv_neg⟩

/-! ### 4. Yodzis indeterminacy: identical 4-guild lumping, opposite vegetation-response signs -/

/-- DEFINITION. Guild-aggregated `4 × 4` lumped interaction matrix from an `n`-species web `A`
under a guild assignment `guild : Fin n → Guild4`:
`lumpMatrix guild A g h = ∑_{u ∈ g} ∑_{v ∈ h} A u v`. -/
def lumpMatrix {n : ℕ} (guild : Fin n → Guild4) (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix Guild4 Guild4 ℝ :=
  Matrix.of fun g h =>
    ∑ u : Fin n, if guild u = g then ∑ v : Fin n, if guild v = h then A u v else 0 else 0

/-- DEFINITION. Five-species guild partition splitting the predator guild into apex predator
`P₁` (index `3`) and mesopredator `P₂` (index `4`), with `0 = V`, `1 = H_m`, `2 = H_M`. -/
def guild5 : Fin 5 → Guild4
  | ⟨0, _⟩ => .veg
  | ⟨1, _⟩ => .midHerb
  | ⟨2, _⟩ => .megaHerb
  | ⟨3, _⟩ => .pred
  | ⟨4, _⟩ => .pred

/-- DEFINITION. **Web 1 (parallel co-predation):** `P₁` and `P₂` both prey independently on `H_m`
with zero intraguild predation. -/
def parallelWeb : Matrix (Fin 5) (Fin 5) ℝ :=
  !![-2, -1, -1,  0,  0;
      1, -2,  0, -2, -2;
      0,  0, -1,  0,  0;
      0,  2,  0, -1,  0;
      0,  2,  0,  0, -1]

/-- DEFINITION. **Web 2 (intraguild mesopredator suppression):** apex predator `P₁` suppresses
mesopredator `P₂` (`A 4 3 = -4`, `A 3 4 = +4`, summing to `0` within the predator guild) while
`P₂` exerts the bulk of predation on `H_m` (`A 1 4 = -3`, `A 1 3 = -1`). -/
def mesopredatorWeb : Matrix (Fin 5) (Fin 5) ℝ :=
  !![-2, -1, -1,  0,  0;
      1, -2,  0, -1, -3;
      0,  0, -1,  0,  0;
      0,  1,  0, -1,  4;
      0,  3,  0, -4, -1]

/-- PROVED. Both five-species webs are strictly dissipative (`x ⬝ᵥ (A *ᵥ x) < 0` for all `x ≠ 0`),
hence asymptotically stable around equilibrium (neither counterexample is an unstable artifact). -/
theorem webs_strictly_dissipative (x : Fin 5 → ℝ) (hx : x ≠ 0) :
    dotProduct x (parallelWeb *ᵥ x) < 0 ∧ dotProduct x (mesopredatorWeb *ᵥ x) < 0 := by
  have hq1 : dotProduct x (parallelWeb *ᵥ x) =
      -((7 / 4 : ℝ) * (x 0) ^ 2 + (x 0 / 2 + x 2) ^ 2 +
        2 * (x 1) ^ 2 + (x 3) ^ 2 + (x 4) ^ 2) := by
    simp [dotProduct, Matrix.mulVec, parallelWeb, Fin.sum_univ_five]
    ring
  have hq2 : dotProduct x (mesopredatorWeb *ᵥ x) =
      -((7 / 4 : ℝ) * (x 0) ^ 2 + (x 0 / 2 + x 2) ^ 2 +
        2 * (x 1) ^ 2 + (x 3) ^ 2 + (x 4) ^ 2) := by
    simp [dotProduct, Matrix.mulVec, mesopredatorWeb, Fin.sum_univ_five]
    ring
  have hpos : 0 < (7 / 4 : ℝ) * (x 0) ^ 2 + (x 0 / 2 + x 2) ^ 2 +
      2 * (x 1) ^ 2 + (x 3) ^ 2 + (x 4) ^ 2 := by
    by_contra hle
    push Not at hle
    have hs0 : 0 ≤ (x 0) ^ 2 := sq_nonneg _
    have hs02 : 0 ≤ (x 0 / 2 + x 2) ^ 2 := sq_nonneg _
    have hs1 : 0 ≤ (x 1) ^ 2 := sq_nonneg _
    have hs3 : 0 ≤ (x 3) ^ 2 := sq_nonneg _
    have hs4 : 0 ≤ (x 4) ^ 2 := sq_nonneg _
    have h0 : x 0 = 0 := by nlinarith
    have h2 : x 2 = 0 := by nlinarith
    have h1 : x 1 = 0 := by nlinarith
    have h3 : x 3 = 0 := by nlinarith
    have h4 : x 4 = 0 := by nlinarith
    apply hx
    funext i
    fin_cases i <;> assumption
  exact ⟨by linarith, by linarith⟩

/-- PROVED. Both five-species webs collapse to the **exact same `4 × 4` lumped guild matrix**. -/
theorem webs_same_lumped_matrix :
    lumpMatrix guild5 parallelWeb = lumpMatrix guild5 mesopredatorWeb := by
  ext g h
  cases g <;> cases h <;>
    simp [lumpMatrix, guild5, parallelWeb, mesopredatorWeb, Fin.sum_univ_five] <;>
    norm_num

private lemma parallelWeb_det : parallelWeb.det = -21 := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_five]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three, Fin.sum_univ_two,
    Fin.succAbove, parallelWeb]
  norm_num

private lemma mesopredatorWeb_det : mesopredatorWeb.det = -105 := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_five]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three, Fin.sum_univ_two,
    Fin.succAbove, mesopredatorWeb]
  norm_num

/-- PROVED (cf. Yodzis 1988, *Ecology* 69(2):508–515, doi `10.2307/1940449`).
**Sign indeterminacy of lumped four-species trophic models:**
There exist two strictly dissipative (stable) five-species food webs `A₁ = parallelWeb` and
`A₂ = mesopredatorWeb` with the **identical** four-guild lumped interaction matrix
(`lumpMatrix guild5 A₁ = lumpMatrix guild5 A₂`) whose vegetation responses to press predator
removal have **strictly opposite signs** — both for apex-predator removal (`P₁ = 3`:
`(A₁⁻¹) 0 3 = -2/21 < 0` vs `(A₂⁻¹) 0 3 = +11/105 > 0`) and for uniform predator-guild removal
(`P₁ + P₂`: `-4/21 < 0` vs `+4/105 > 0`). Hence the sign of the vegetation response cannot be
determined from the lumped four-species coefficients without the internal web structure. -/
theorem yodzis_indeterminacy_same_lumping_opposite_sign :
    lumpMatrix guild5 parallelWeb = lumpMatrix guild5 mesopredatorWeb ∧
    parallelWeb.det ≠ 0 ∧ mesopredatorWeb.det ≠ 0 ∧
    parallelWeb⁻¹ 0 3 < 0 ∧ 0 < mesopredatorWeb⁻¹ 0 3 ∧
    parallelWeb⁻¹ 0 3 + parallelWeb⁻¹ 0 4 < 0 ∧
    0 < mesopredatorWeb⁻¹ 0 3 + mesopredatorWeb⁻¹ 0 4 := by
  have hd1 : parallelWeb.det ≠ 0 := by rw [parallelWeb_det]; norm_num
  have hd2 : mesopredatorWeb.det ≠ 0 := by rw [mesopredatorWeb_det]; norm_num
  let v1_3 : Fin 5 → ℝ := ![-2 / 21, 4 / 21, 0, -13 / 21, 8 / 21]
  have hv1_3 : parallelWeb *ᵥ v1_3 = Pi.single 3 1 := by
    ext i; fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, parallelWeb, v1_3, Fin.sum_univ_five] <;>
      norm_num
  let v1_4 : Fin 5 → ℝ := ![-2 / 21, 4 / 21, 0, 8 / 21, -13 / 21]
  have hv1_4 : parallelWeb *ᵥ v1_4 = Pi.single 4 1 := by
    ext i; fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, parallelWeb, v1_4, Fin.sum_univ_five] <;>
      norm_num
  let v2_3 : Fin 5 → ℝ := ![11 / 105, -22 / 105, 0, -23 / 105, 26 / 105]
  have hv2_3 : mesopredatorWeb *ᵥ v2_3 = Pi.single 3 1 := by
    ext i; fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, mesopredatorWeb, v2_3, Fin.sum_univ_five] <;>
      norm_num
  let v2_4 : Fin 5 → ℝ := ![-1 / 15, 2 / 15, 0, -2 / 15, -1 / 15]
  have hv2_4 : mesopredatorWeb *ᵥ v2_4 = Pi.single 4 1 := by
    ext i; fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, mesopredatorWeb, v2_4, Fin.sum_univ_five] <;>
      norm_num
  have h13 : parallelWeb⁻¹ 0 3 = -2 / 21 := (press_response_eq_inv parallelWeb hd1 3 v1_3 hv1_3 0).symm
  have h14 : parallelWeb⁻¹ 0 4 = -2 / 21 := (press_response_eq_inv parallelWeb hd1 4 v1_4 hv1_4 0).symm
  have h23 : mesopredatorWeb⁻¹ 0 3 = 11 / 105 :=
    (press_response_eq_inv mesopredatorWeb hd2 3 v2_3 hv2_3 0).symm
  have h24 : mesopredatorWeb⁻¹ 0 4 = -1 / 15 :=
    (press_response_eq_inv mesopredatorWeb hd2 4 v2_4 hv2_4 0).symm
  refine ⟨webs_same_lumped_matrix, hd1, hd2, ?_, ?_, ?_, ?_⟩
  · rw [h13]; norm_num
  · rw [h23]; norm_num
  · rw [h13, h14]; norm_num
  · rw [h23, h24]; norm_num

end

end Anthro.Ecology.TrophicAnchor.FoodWebIndeterminacy

open Lean in
run_cmd do
  let declarations := (← getEnv).constants.foldStage2
    (fun names name _ => names.push name) (#[] : Array Name)
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut used : Array Name := #[]
  for name in declarations do
    let axioms ← collectAxioms name
    let unexpected := axioms.filter fun axiomName => !allowed.contains axiomName
    unless unexpected.isEmpty do
      throwError "collectAxioms {name}: unexpected axioms {unexpected.toList}"
    for axiomName in axioms do
      unless used.contains axiomName do
        used := used.push axiomName
  let found := allowed.filter used.contains
  logInfo m!"Lean.collectAxioms: {declarations.size} declarations, axioms {found.toList}, 0 unexpected"
