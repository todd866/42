/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib

/-!
# May's theorem: majority rule for two alternatives

Finitely many voters `ι` (individuals) choose between two alternatives `x` and `y`. Each voter
reports `+1` (prefers `x`), `0` (indifferent) or `-1` (prefers `y`), encoded as `SignType`.
A group decision function `F` maps every profile to a social verdict in the same three
values.

* `Anonymous F`: permuting the voters does not change the verdict.
* `Neutral F`: reversing every vote reverses the verdict.
* `PositivelyResponsive F`: if the verdict is not `-1` and some votes move up (none down),
  the verdict becomes `+1`.

## Main result

* `may_theorem`: `F` is anonymous, neutral and positively responsive iff `F` is majority rule
  (the sign of the vote total).

## Reference

* K. O. May (1952), "A set of independent necessary and sufficient conditions for simple
  majority decision", *Econometrica* 20(4), 680–684.

May also requires the function to be decisive (defined on every profile); here `F` is a
total function on all profiles, which builds that in.

Prior art: Mathlib's 1000-theorems list has an entry for May's theorem with no
formalisation recorded. A Coq formalisation exists (K. H. Li, "Formalizing May's Theorem",
arXiv 2210.05342, 2022); the Isabelle AFP entry `SenSocialChoice` has a section on May's
conditions [verify: scope]. No Lean formalisation was found in searches on 9 Dec 2026.
-/

namespace FortyTwo.Economics.May

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- DEFINITION. Anonymity. -/
def Anonymous (F : (ι → SignType) → SignType) : Prop :=
  ∀ (σ : Equiv.Perm ι) D, F (D ∘ σ) = F D

/-- DEFINITION. Neutrality. -/
def Neutral (F : (ι → SignType) → SignType) : Prop :=
  ∀ D, F (fun i => -D i) = -F D

/-- DEFINITION. Positive responsiveness. -/
def PositivelyResponsive (F : (ι → SignType) → SignType) : Prop :=
  ∀ D D', D ≤ D' → D ≠ D' → F D ≠ SignType.neg → F D' = SignType.pos

/-- DEFINITION. Majority rule: the sign of the vote total. -/
def majority (D : ι → SignType) : SignType := SignType.sign (∑ i, (D i : ℤ))

/-- DEFINITION. Number of voters casting vote `v`. -/
def count (D : ι → SignType) (v : SignType) : ℕ := (univ.filter (fun i => D i = v)).card

lemma sum_eq_count (D : ι → SignType) :
    ∑ i, (D i : ℤ) = (count D .pos : ℤ) - count D .neg := by
  have h : ∀ i, (D i : ℤ) = (if D i = .pos then 1 else 0) - (if D i = .neg then 1 else 0) := by
    intro i; cases D i <;> simp
  rw [Finset.sum_congr rfl (fun i _ => h i), Finset.sum_sub_distrib]
  simp [count, Finset.sum_boole]

/-- Profiles with the same vote counts differ by a permutation of the voters. -/
lemma exists_perm_of_count_eq (D D' : ι → SignType) (h : ∀ v, count D v = count D' v) :
    ∃ σ : Equiv.Perm ι, D ∘ σ = D' := by
  have hc : ∀ v, Fintype.card {i // D' i = v} = Fintype.card {i // D i = v} := fun v => by
    rw [Fintype.card_subtype, Fintype.card_subtype]; exact (h v).symm
  let e : ∀ v, {i // D' i = v} ≃ {i // D i = v} := fun v => Fintype.equivOfCardEq (hc v)
  let σ : Equiv.Perm ι := (Equiv.sigmaFiberEquiv D').symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv D))
  refine ⟨σ, funext fun i => ?_⟩
  simp only [Function.comp_apply, σ, Equiv.trans_apply, Equiv.sigmaCongrRight_apply,
    Equiv.sigmaFiberEquiv_apply, Equiv.sigmaFiberEquiv_symm_apply_fst]
  exact (e (D' i) ⟨i, rfl⟩).2

lemma anon_count {F : (ι → SignType) → SignType} (hA : Anonymous F) {D D' : ι → SignType}
    (h : ∀ v, count D v = count D' v) : F D = F D' := by
  obtain ⟨σ, hσ⟩ := exists_perm_of_count_eq D D' h
  rw [← hσ, hA]

lemma count_neg_profile (D : ι → SignType) (v : SignType) :
    count (fun i => -D i) v = count D (-v) := by
  unfold count
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h; rw [← h, neg_neg]
  · intro h; rw [h, neg_neg]

lemma eq_zero_of_balanced {F : (ι → SignType) → SignType} (hA : Anonymous F) (hN : Neutral F)
    {D : ι → SignType} (hb : count D .pos = count D .neg) : F D = 0 := by
  have h1 : F (fun i => -D i) = F D := by
    apply anon_count hA
    intro v
    rw [count_neg_profile]
    cases v
    · rfl
    · exact hb
    · exact hb.symm
  rw [hN] at h1
  revert h1
  cases F D <;> simp

lemma pos_of_more {F : (ι → SignType) → SignType} (hA : Anonymous F) (hN : Neutral F)
    (hP : PositivelyResponsive F) {D : ι → SignType} (hm : count D .neg < count D .pos) :
    F D = .pos := by
  classical
  set Pset := univ.filter (fun i => D i = .pos)
  have hPc : Pset.card = count D .pos := rfl
  obtain ⟨A, hAP, hAcard⟩ :=
    Finset.exists_subset_card_eq (s := Pset) (n := count D .pos - count D .neg) (by rw [hPc]; omega)
  let D₀ : ι → SignType := fun i => if i ∈ A then 0 else D i
  have hle : D₀ ≤ D := by
    intro i
    simp only [D₀]
    split_ifs with hi
    · have : D i = .pos := (Finset.mem_filter.1 (hAP hi)).2
      rw [this]; simp
    · exact le_rfl
  have hne : D₀ ≠ D := by
    obtain ⟨i, hi⟩ : A.Nonempty := by
      rw [← Finset.card_pos, hAcard]; omega
    intro h
    have := congrFun h i
    simp only [D₀, if_pos hi] at this
    have hp : D i = .pos := (Finset.mem_filter.1 (hAP hi)).2
    rw [hp] at this
    exact absurd this (by simp)
  have hpos0 : count D₀ .pos = count D .pos - A.card := by
    unfold count
    have : univ.filter (fun i => D₀ i = .pos) = Pset \ A := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, D₀, Pset]
      split_ifs with hi
      · simp [hi]
      · simp [hi]
    rw [this, Finset.card_sdiff_of_subset hAP]
  have hneg0 : count D₀ .neg = count D .neg := by
    unfold count
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, D₀]
    split_ifs with hi
    · have : D i = .pos := (Finset.mem_filter.1 (hAP hi)).2
      rw [this]; simp
    · rfl
  have hb : count D₀ .pos = count D₀ .neg := by rw [hpos0, hneg0, hAcard]; omega
  have h0 := eq_zero_of_balanced hA hN hb
  exact hP D₀ D hle hne (by rw [h0]; simp)

/-- BRIDGE (May 1952). A group decision function on two alternatives is anonymous, neutral
and positively responsive iff it is majority rule. -/
theorem may_theorem (F : (ι → SignType) → SignType) :
    (Anonymous F ∧ Neutral F ∧ PositivelyResponsive F) ↔ F = majority := by
  constructor
  · rintro ⟨hA, hN, hP⟩
    funext D
    unfold majority
    rw [sum_eq_count]
    rcases lt_trichotomy (count D .neg) (count D .pos) with h | h | h
    · rw [pos_of_more hA hN hP h, sign_pos (by omega)]; rfl
    · rw [eq_zero_of_balanced hA hN h.symm, show ((count D .pos : ℤ) - count D .neg) = 0 by
        omega, sign_zero]
    · have h' : count (fun i => -D i) .neg < count (fun i => -D i) .pos := by
        rw [count_neg_profile, count_neg_profile]; exact h
      have := pos_of_more hA hN hP h'
      rw [hN] at this
      have hFD : F D = .neg := by
        revert this; cases F D <;> simp
      rw [hFD, sign_neg (by omega)]; rfl
  · rintro rfl
    refine ⟨?_, ?_, ?_⟩
    · intro σ D
      unfold majority
      congr 1
      exact Equiv.sum_comp σ (fun i => (D i : ℤ))
    · intro D
      unfold majority
      have : ∑ i, ((-D i : SignType) : ℤ) = -∑ i, (D i : ℤ) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl (fun i _ => by cases D i <;> rfl)
      rw [this, Left.sign_neg]
    · intro D D' hle hne hnn
      unfold majority at hnn ⊢
      obtain ⟨j, hj⟩ : ∃ j, D j ≠ D' j := by
        by_contra hc; push Not at hc; exact hne (funext hc)
      have hmono : ∀ i, (D i : ℤ) ≤ D' i := fun i => by
        have := hle i
        revert this; cases D i <;> cases D' i <;> simp
      have hstrict : (D j : ℤ) < D' j := by
        have := hle j
        revert this hj; cases D j <;> cases D' j <;> simp
      have hsum : ∑ i, (D i : ℤ) < ∑ i, (D' i : ℤ) :=
        Finset.sum_lt_sum (fun i _ => hmono i) ⟨j, mem_univ _, hstrict⟩
      have hnn' : 0 ≤ ∑ i, (D i : ℤ) := by
        by_contra hc; push Not at hc; exact hnn (sign_neg hc)
      exact sign_pos (by omega)

end FortyTwo.Economics.May
