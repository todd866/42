/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib

/-!
# Stable matching: the Gale–Shapley deferred-acceptance algorithm

The marriage problem of Gale and Shapley (1962): two finite sides of equal size, proposers
`M` and receivers `W`; every individual has a complete strict ranking of the other side
(`rankM m : W ≃ Fin |W|`, `rankW w : M ≃ Fin |M|`; rank `0` is the most preferred).

The algorithm is run as an actual iterated function on a state. The state `k : M → ℕ`
counts how many receivers have rejected each proposer. In each round every proposer
proposes to the best receiver who has not yet rejected him (`propose`); each receiver keeps
the best proposal she receives and rejects the rest (`Kept`, `step`). The output state is
`step` iterated `|W|²` times from the zero state (`daState`).

## Main results

* `da_terminates`: the algorithm reaches a fixed point within `|W|²` rounds (no proposer is
  rejected any more).
* `daMatching`: at the fixed point, the proposals form a perfect matching `M ≃ W`.
* `daMatching_stable`: the deferred-acceptance matching is stable (Gale and Shapley 1962,
  Theorem 1).
* `exists_stable_matching`: every such marriage market has a stable matching.
* `daMatching_proposer_optimal`: every proposer weakly prefers his deferred-acceptance
  partner to his partner in any stable matching (Gale and Shapley 1962, Theorem 2).
* `daMatching_receiver_pessimal`: every receiver weakly prefers her partner in any stable
  matching to her deferred-acceptance partner (McVitie and Wilson 1971).

## References

* D. Gale and L. S. Shapley (1962), "College admissions and the stability of marriage",
  *American Mathematical Monthly* 69(1), 9–15.
* D. G. McVitie and L. B. Wilson (1971), "The stable marriage problem", *Communications of
  the ACM* 14(7), 486–490 [verify: receiver-pessimality attribution].

Prior art: Isabelle/HOL (Nipkow, verified Gale–Shapley, *J. Automated Reasoning* 2024;
Archive of Formal Proofs `Stable_Matching` [verify]); a Lean 4 package `hwatheod/galeShapley`
on the Lean reservoir [verify] proves stability and proposer optimality. This module is an
independent re-proof.
-/

namespace FortyTwo.Economics.Matching

open Finset

/-- DEFINITION. A marriage market: equal-size finite sides, complete strict rankings
(rank `0` = most preferred). -/
structure Market (M W : Type*) [Fintype M] [Fintype W] where
  rankM : M → W ≃ Fin (Fintype.card W)
  rankW : W → M ≃ Fin (Fintype.card M)
  card_eq : Fintype.card M = Fintype.card W

variable {M W : Type*} [Fintype M] [Fintype W] [DecidableEq M] [DecidableEq W]
variable (P : Market M W)

namespace Market

/-- DEFINITION. `(m, w)` blocks the matching `μ`: each strictly prefers the other to the
partner `μ` gives them. -/
def Blocks (μ : M ≃ W) (m : M) (w : W) : Prop :=
  P.rankM m w < P.rankM m (μ m) ∧ P.rankW w m < P.rankW w (μ.symm w)

/-- DEFINITION. A perfect matching is stable if no pair blocks it. -/
def Stable (μ : M ≃ W) : Prop := ∀ m w, ¬ P.Blocks μ m w

include P in
lemma card_pos (m : M) : 0 < Fintype.card W :=
  P.card_eq ▸ Fintype.card_pos_iff.2 ⟨m⟩

/-- DEFINITION. In state `k`, proposer `m` proposes to his `k m`-th choice (clamped to his
last choice; in reachable states the clamp is never used, see `reach_bounded`). -/
def propose (k : M → ℕ) (m : M) : W :=
  (P.rankM m).symm ⟨min (k m) (Fintype.card W - 1), by have := P.card_pos m; omega⟩

/-- DEFINITION. Proposer `m` is kept in state `k`: the receiver he proposes to ranks him at
least as high as every proposer she receives. -/
def Kept (k : M → ℕ) (m : M) : Prop :=
  ∀ m', P.propose k m' = P.propose k m → P.rankW (P.propose k m) m ≤ P.rankW (P.propose k m) m'

instance (k : M → ℕ) (m : M) : Decidable (P.Kept k m) := by
  unfold Kept; infer_instance

/-- DEFINITION. One round of deferred acceptance: every rejected proposer moves to his next
choice. -/
def step (k : M → ℕ) : M → ℕ := fun m => if P.Kept k m then k m else k m + 1

/-- DEFINITION. The state after `t` rounds from the initial state. -/
def reach (t : ℕ) : M → ℕ := P.step^[t] (fun _ => 0)

/-- DEFINITION. The algorithm's output state: `|W|²` rounds. -/
def daState : M → ℕ := P.reach (Fintype.card W * Fintype.card W)

/-! ### Invariants -/

/-- DEFINITION. No proposer has exhausted his list. -/
def Bounded (_P : Market M W) (k : M → ℕ) : Prop := ∀ m, k m < Fintype.card W

/-- DEFINITION. Every receiver who has rejected `m` now receives a proposal she ranks above
`m`. -/
def RejInv (k : M → ℕ) : Prop :=
  ∀ m w, (P.rankM m w : ℕ) < k m →
    ∃ m', P.propose k m' = w ∧ P.rankW w m' < P.rankW w m

/-- DEFINITION. No receiver who has rejected `m` is ever `m`'s partner in a stable
matching. -/
def OptInv (k : M → ℕ) : Prop :=
  ∀ m w, (P.rankM m w : ℕ) < k m → ∀ ν : M ≃ W, P.Stable ν → ν m ≠ w

variable {P}

lemma rank_propose {k : M → ℕ} (hB : P.Bounded k) (m : M) :
    (P.rankM m (P.propose k m) : ℕ) = k m := by
  unfold propose
  rw [Equiv.apply_symm_apply]
  have := hB m
  simp only
  omega

lemma eq_propose_of_rank {k : M → ℕ} (hB : P.Bounded k) {m : M} {w : W}
    (h : (P.rankM m w : ℕ) = k m) : w = P.propose k m := by
  apply (P.rankM m).injective
  apply Fin.ext
  rw [h, rank_propose hB]

lemma propose_congr {k k' : M → ℕ} {m : M} (h : k' m = k m) :
    P.propose k' m = P.propose k m := by
  simp only [propose, h]

lemma step_of_kept {k : M → ℕ} {m : M} (h : P.Kept k m) : P.step k m = k m := by
  simp [step, h]

lemma step_of_not_kept {k : M → ℕ} {m : M} (h : ¬ P.Kept k m) : P.step k m = k m + 1 := by
  simp [step, h]

lemma le_step (k : M → ℕ) (m : M) : k m ≤ P.step k m := by
  unfold step; split_ifs <;> omega

/-- Among the proposers to a receiver, a best one is kept. -/
lemma exists_kept (k : M → ℕ) (m₀ : M) :
    ∃ h, P.propose k h = P.propose k m₀ ∧ P.Kept k h ∧
      P.rankW (P.propose k m₀) h ≤ P.rankW (P.propose k m₀) m₀ := by
  set w := P.propose k m₀
  obtain ⟨h, hh, hmin⟩ := Finset.exists_min_image (univ.filter (fun x => P.propose k x = w))
    (fun x => P.rankW w x) ⟨m₀, by simp [w]⟩
  rw [Finset.mem_filter] at hh
  refine ⟨h, hh.2, ?_, hmin m₀ (by simp [w])⟩
  intro m' hm'
  rw [hh.2]
  exact hmin m' (by simp [hm', hh.2])

/-- A receiver who receives a proposal in `k` receives one in `step k` from a proposer she
ranks at least as high. -/
lemma held_after_step (k : M → ℕ) (m₀ : M) :
    ∃ h, P.propose (P.step k) h = P.propose k m₀ ∧
      P.rankW (P.propose k m₀) h ≤ P.rankW (P.propose k m₀) m₀ := by
  obtain ⟨h, hw, hk, hle⟩ := exists_kept (P := P) k m₀
  exact ⟨h, by rw [propose_congr (step_of_kept hk), hw], hle⟩

lemma not_kept_iff {k : M → ℕ} {m : M} :
    ¬ P.Kept k m ↔ ∃ m', P.propose k m' = P.propose k m ∧
      P.rankW (P.propose k m) m' < P.rankW (P.propose k m) m := by
  unfold Kept; push Not; rfl

lemma rejInv_step {k : M → ℕ} (hB : P.Bounded k) (hR : P.RejInv k) : P.RejInv (P.step k) := by
  intro m w hw
  by_cases hlt : (P.rankM m w : ℕ) < k m
  · obtain ⟨m', hm', hrk⟩ := hR m w hlt
    obtain ⟨h, hh, hle⟩ := held_after_step (P := P) k m'
    rw [hm'] at hh hle
    exact ⟨h, hh, lt_of_le_of_lt hle hrk⟩
  · have hkept : ¬ P.Kept k m := by
      intro hk; rw [step_of_kept hk] at hw; exact hlt hw
    have hstep := step_of_not_kept hkept
    have heq : (P.rankM m w : ℕ) = k m := by omega
    have hwp := eq_propose_of_rank hB heq
    obtain ⟨m'', hm'', hrk⟩ := not_kept_iff.1 hkept
    obtain ⟨h, hh, hle⟩ := held_after_step (P := P) k m''
    rw [hm''] at hh hle
    refine ⟨h, hh.trans hwp.symm, ?_⟩
    rw [hwp]
    exact lt_of_le_of_lt hle hrk

lemma bounded_step {k : M → ℕ} (hB : P.Bounded k) (hR : P.RejInv k) : P.Bounded (P.step k) := by
  intro m
  by_cases hk : P.Kept k m
  · rw [step_of_kept hk]; exact hB m
  · rw [step_of_not_kept hk]
    by_contra hge
    have hlast : k m = Fintype.card W - 1 := by have := hB m; omega
    -- every receiver receives a proposal in state `k`
    have hsurj : Function.Surjective (P.propose k) := by
      intro w
      have hr : (P.rankM m w : ℕ) ≤ k m := by
        have := (P.rankM m w).isLt; omega
      rcases lt_or_eq_of_le hr with hlt | heq
      · obtain ⟨m', hm', -⟩ := hR m w hlt; exact ⟨m', hm'⟩
      · exact ⟨m, (eq_propose_of_rank hB heq).symm⟩
    have hinj : Function.Injective (P.propose k) :=
      ((Fintype.bijective_iff_surjective_and_card _).2 ⟨hsurj, P.card_eq⟩).1
    obtain ⟨m'', hm'', hrk⟩ := not_kept_iff.1 hk
    have := hinj hm''
    subst this
    exact lt_irrefl _ hrk

lemma optInv_step {k : M → ℕ} (hB : P.Bounded k) (hO : P.OptInv k) :
    P.OptInv (P.step k) := by
  intro m w hw ν hν hνm
  by_cases hlt : (P.rankM m w : ℕ) < k m
  · exact hO m w hlt ν hν hνm
  have hkept : ¬ P.Kept k m := by
    intro hk; rw [step_of_kept hk] at hw; exact hlt hw
  have hstep := step_of_not_kept hkept
  have heq : (P.rankM m w : ℕ) = k m := by omega
  have hwp := eq_propose_of_rank hB heq
  obtain ⟨m'', hm'', hrk⟩ := not_kept_iff.1 hkept
  obtain ⟨h, hh, -, hle⟩ := exists_kept (P := P) k m''
  rw [hm''] at hh hle
  rw [← hwp] at hh hle hrk
  -- `h` proposes to `w` and `w` ranks `h` above `m`
  have hhm : P.rankW w h < P.rankW w m := lt_of_le_of_lt hle hrk
  have hne : h ≠ m := fun e => by rw [e] at hhm; exact lt_irrefl _ hhm
  have hνh : ν h ≠ w := fun e => hne (ν.injective (e.trans hνm.symm))
  have hge : k h ≤ (P.rankM h (ν h) : ℕ) := by
    by_contra hc; exact hO h (ν h) (by omega) ν hν rfl
  have hrw : (P.rankM h w : ℕ) = k h := by rw [← hh, rank_propose hB]
  have hlt' : P.rankM h w < P.rankM h (ν h) := by
    have hne' : P.rankM h w ≠ P.rankM h (ν h) := fun e => hνh ((P.rankM h).injective e).symm
    have : (P.rankM h w : ℕ) ≤ P.rankM h (ν h) := by omega
    exact lt_of_le_of_ne (Fin.le_iff_val_le_val.2 this) hne'
  apply hν h w
  refine ⟨hlt', ?_⟩
  have : ν.symm w = m := by rw [← hνm, Equiv.symm_apply_apply]
  rw [this]; exact hhm

lemma inv_zero : P.Bounded (fun _ => 0) ∧ P.RejInv (fun _ => 0) ∧ P.OptInv (fun _ => 0) := by
  refine ⟨fun m => P.card_pos m, ?_, ?_⟩
  · intro m w h; exact absurd h (Nat.not_lt_zero _)
  · intro m w h; exact absurd h (Nat.not_lt_zero _)

lemma reach_succ (t : ℕ) : P.reach (t + 1) = P.step (P.reach t) := by
  unfold reach; rw [Function.iterate_succ_apply']

/-- PROVED. Every state the algorithm reaches satisfies the three invariants. -/
lemma reach_inv (t : ℕ) :
    P.Bounded (P.reach t) ∧ P.RejInv (P.reach t) ∧ P.OptInv (P.reach t) := by
  induction t with
  | zero => exact inv_zero
  | succ t ih =>
    obtain ⟨hB, hR, hO⟩ := ih
    rw [reach_succ]
    exact ⟨bounded_step hB hR, rejInv_step hB hR, optInv_step hB hO⟩

lemma reach_bounded (t : ℕ) : P.Bounded (P.reach t) := (reach_inv t).1

/-! ### Termination -/

lemma sum_lt_of_step_ne {k : M → ℕ} (h : P.step k ≠ k) : ∑ m, k m < ∑ m, P.step k m := by
  obtain ⟨m, hm⟩ : ∃ m, P.step k m ≠ k m := by
    by_contra hc; push Not at hc; exact h (funext hc)
  exact Finset.sum_lt_sum (fun m _ => le_step k m)
    ⟨m, mem_univ _, lt_of_le_of_ne (le_step k m) (Ne.symm hm)⟩

lemma sum_le_of_bounded {k : M → ℕ} (hB : P.Bounded k) :
    ∑ m, k m ≤ Fintype.card M * (Fintype.card W - 1) := by
  calc ∑ m, k m ≤ ∑ _m : M, (Fintype.card W - 1) :=
        Finset.sum_le_sum (fun m _ => by have := hB m; omega)
    _ = Fintype.card M * (Fintype.card W - 1) := by simp

lemma progress (t : ℕ) :
    (∃ s ≤ t, P.step (P.reach s) = P.reach s) ∨ t ≤ ∑ m, P.reach t m := by
  induction t with
  | zero => right; exact Nat.zero_le _
  | succ t ih =>
    rcases ih with ⟨s, hs, hfix⟩ | hle
    · left; exact ⟨s, by omega, hfix⟩
    · by_cases hfix : P.step (P.reach t) = P.reach t
      · left; exact ⟨t, by omega, hfix⟩
      · right
        rw [reach_succ]
        have := sum_lt_of_step_ne hfix
        omega

/-- BRIDGE (termination; Gale and Shapley 1962). Deferred acceptance reaches a fixed point within `|W|²` rounds:
after `|W|²` rounds no proposer is rejected. -/
theorem da_terminates : P.step P.daState = P.daState := by
  set T := Fintype.card W * Fintype.card W
  have hfixed : ∃ s ≤ T, P.step (P.reach s) = P.reach s := by
    rcases progress (P := P) T with h | hle
    · exact h
    · by_cases hM : Fintype.card M = 0
      · refine ⟨0, Nat.zero_le _, funext fun m => ?_⟩
        exact absurd hM (Fintype.card_pos_iff.2 ⟨m⟩).ne'
      · exfalso
        have h1 := sum_le_of_bounded (reach_bounded (P := P) T)
        have hc := P.card_eq
        have hpos : 0 < Fintype.card W := by omega
        have : Fintype.card M * (Fintype.card W - 1) < T := by
          simp only [T]; rw [← hc]
          exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
        omega
  obtain ⟨s, hs, hfix⟩ := hfixed
  have : P.daState = P.reach s := by
    unfold daState
    rw [show Fintype.card W * Fintype.card W = (T - s) + s by omega]
    unfold reach
    rw [Function.iterate_add_apply]
    exact Function.iterate_fixed hfix _
  rw [this, hfix]

/-! ### The output matching -/

lemma kept_of_fixed {k : M → ℕ} (h : P.step k = k) (m : M) : P.Kept k m := by
  by_contra hk
  have := congrFun h m
  rw [step_of_not_kept hk] at this
  omega

lemma propose_injective_of_fixed {k : M → ℕ} (h : P.step k = k) :
    Function.Injective (P.propose k) := by
  intro m₁ m₂ he
  have h1 := kept_of_fixed h m₁ m₂ he.symm
  have h2 := kept_of_fixed h m₂ m₁ he
  rw [he] at h1
  exact (P.rankW (P.propose k m₂)).injective (le_antisymm h1 h2)

lemma daPropose_bijective : Function.Bijective (P.propose P.daState) :=
  (Fintype.bijective_iff_injective_and_card _).2
    ⟨propose_injective_of_fixed da_terminates, P.card_eq⟩

variable (P) in
/-- DEFINITION. The deferred-acceptance matching: at the fixed point every proposer is
matched to the receiver he proposes to. -/
noncomputable def daMatching : M ≃ W := Equiv.ofBijective _ (daPropose_bijective (P := P))

lemma daMatching_apply (m : M) : P.daMatching m = P.propose P.daState m := rfl

lemma daMatching_rank (m : M) : (P.rankM m (P.daMatching m) : ℕ) = P.daState m :=
  rank_propose (reach_bounded _) m

/-- BRIDGE (Gale and Shapley 1962, Theorem 1). The deferred-acceptance matching is stable. -/
theorem daMatching_stable : P.Stable P.daMatching := by
  rintro m w ⟨hm, hw⟩
  have hlt : (P.rankM m w : ℕ) < P.daState m := by
    rw [← daMatching_rank]; exact hm
  obtain ⟨m', hm', hrk⟩ := (reach_inv _).2.1 m w hlt
  have : P.daMatching.symm w = m' := by
    rw [Equiv.symm_apply_eq, daMatching_apply]; exact hm'.symm
  rw [this] at hw
  exact lt_asymm hw hrk

/-- BRIDGE (Gale and Shapley 1962). Every marriage market with equal-size sides and complete
strict rankings has a stable matching. -/
theorem exists_stable_matching : ∃ μ : M ≃ W, P.Stable μ := ⟨_, daMatching_stable⟩

/-- BRIDGE (Gale and Shapley 1962, Theorem 2: proposer optimality). In every stable matching,
every proposer's partner is ranked by him no higher than his deferred-acceptance partner. -/
theorem daMatching_proposer_optimal (ν : M ≃ W) (hν : P.Stable ν) (m : M) :
    P.rankM m (P.daMatching m) ≤ P.rankM m (ν m) := by
  by_contra h
  push Not at h
  have hlt : (P.rankM m (ν m) : ℕ) < P.daState m := by rw [← daMatching_rank]; exact h
  exact (reach_inv _).2.2 m (ν m) hlt ν hν rfl

/-- BRIDGE (receiver pessimality; McVitie and Wilson 1971). In every stable matching, every
receiver's partner is ranked by her at least as high as her deferred-acceptance partner. -/
theorem daMatching_receiver_pessimal (ν : M ≃ W) (hν : P.Stable ν) (w : W) :
    P.rankW w (ν.symm w) ≤ P.rankW w (P.daMatching.symm w) := by
  by_contra h
  push Not at h
  set m := P.daMatching.symm w
  have hmw : P.daMatching m = w := by simp [m]
  have hne : ν.symm w ≠ m := fun e => by rw [e] at h; exact lt_irrefl _ h
  have hνm : ν m ≠ w := fun e => hne (by rw [← e, Equiv.symm_apply_apply])
  have hopt := daMatching_proposer_optimal ν hν m
  rw [hmw] at hopt
  have hlt : P.rankM m w < P.rankM m (ν m) :=
    lt_of_le_of_ne hopt (fun e => hνm ((P.rankM m).injective e).symm)
  exact hν m w ⟨hlt, h⟩

end Market

end FortyTwo.Economics.Matching
