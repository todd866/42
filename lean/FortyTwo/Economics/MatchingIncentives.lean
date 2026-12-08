/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import FortyTwo.Economics.Matching

/-!
# Incentives in deferred acceptance: the blocking lemma and strategy-proofness for proposers

Continues `FortyTwo.Economics.Matching` (same markets, same algorithm).

## Main results

* `blocking_lemma`: let `μ` be any perfect matching under which some proposer is strictly
  better off than under deferred acceptance. Then `μ` is blocked by a pair `(h, w)` in which
  `h` is *not* better off under `μ` than under deferred acceptance and `w` is matched under
  `μ` to a proposer who *is* better off (Gale and Sotomayor 1985; Hwang [verify]).
* `strategyproof_proposers`: no proposer can obtain a partner he truly prefers by reporting
  any other ranking, whatever the others report (Dubins and Freedman 1981; Roth 1982).

The proof of the blocking lemma is the classical one: if the women `μ` gives to the
better-off proposers are not exactly their deferred-acceptance partners, a direct argument
from the rejection invariant gives the blocking pair; otherwise one looks at the last round in
which a better-off proposer makes his final proposal, and the proposer displaced in that
round blocks `μ`.

## References

* L. E. Dubins and D. A. Freedman (1981), "Machiavelli and the Gale–Shapley algorithm",
  *American Mathematical Monthly* 88(7), 485–494.
* A. E. Roth (1982), "The economics of matching: stability and incentives", *Mathematics of
  Operations Research* 7(4), 617–628.
* D. Gale and M. Sotomayor (1985), "Some remarks on the stable matching problem", *Discrete
  Applied Mathematics* 11(3), 223–232 [verify: blocking lemma and its attribution to
  J. S. Hwang].

Prior art: no Lean formalisation of proposer strategy-proofness was found in searches on
9 Dec 2026 [verify: the Isabelle development of Nipkow and the Lean package
`hwatheod/galeShapley` were not checked for this result].
-/

namespace FortyTwo.Economics.Matching.Market

open Finset

variable {M W : Type*} [Fintype M] [Fintype W] [DecidableEq M] [DecidableEq W]
variable {P : Market M W}

/-! ### Monotonicity of the run -/

lemma reach_le_succ (t : ℕ) (m : M) : P.reach t m ≤ P.reach (t + 1) m := by
  rw [reach_succ]; exact le_step _ m

lemma reach_succ_le (t : ℕ) (m : M) : P.reach (t + 1) m ≤ P.reach t m + 1 := by
  rw [reach_succ]; unfold step; split_ifs <;> omega

lemma reach_mono {t t' : ℕ} (h : t ≤ t') (m : M) : P.reach t m ≤ P.reach t' m := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (reach_le_succ _ m)

lemma reach_eq_daState {t : ℕ} (ht : Fintype.card W * Fintype.card W ≤ t) :
    P.reach t = P.daState := by
  have h := Function.iterate_fixed (f := P.step) (x := P.daState) da_terminates
    (t - Fintype.card W * Fintype.card W)
  unfold daState reach at h ⊢
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel ht] at h
  exact h

lemma reach_le_daState (t : ℕ) (m : M) : P.reach t m ≤ P.daState m := by
  rw [← reach_eq_daState (P := P) (t := t + Fintype.card W * Fintype.card W) (by omega)]
  exact reach_mono (by omega) m

/-- A receiver who receives a proposal keeps receiving one, from proposers she ranks at least
as high, in every later round. -/
lemma held_mono (t d : ℕ) (m₁ : M) :
    ∃ m₂, P.propose (P.reach (t + d)) m₂ = P.propose (P.reach t) m₁ ∧
      P.rankW (P.propose (P.reach t) m₁) m₂ ≤ P.rankW (P.propose (P.reach t) m₁) m₁ := by
  induction d with
  | zero => exact ⟨m₁, rfl, le_rfl⟩
  | succ d ih =>
    obtain ⟨m₂, hw, hle⟩ := ih
    obtain ⟨h, hh, hle'⟩ := held_after_step (P := P) (P.reach (t + d)) m₂
    refine ⟨h, ?_, ?_⟩
    · rw [show t + (d + 1) = (t + d) + 1 by omega, reach_succ, hh, hw]
    · rw [hw] at hle'; exact hle'.trans hle

/-! ### The blocking lemma -/

/-- DEFINITION. Proposer `m` strictly prefers his partner in `μ` to his deferred-acceptance
partner. -/
def Improves (P : Market M W) (μ : M ≃ W) (m : M) : Prop :=
  P.rankM m (μ m) < P.rankM m (P.daMatching m)

lemma improves_iff {μ : M ≃ W} {m : M} :
    P.Improves μ m ↔ (P.rankM m (μ m) : ℕ) < P.daState m := by
  unfold Improves; rw [Fin.lt_def, daMatching_rank]

/-- PROVED (blocking lemma; Gale and Sotomayor 1985). If some proposer strictly prefers his
partner in the perfect matching `μ` to his deferred-acceptance partner, then some pair
`(h, w)` blocks `μ` such that `h` does not strictly prefer `μ` to deferred acceptance, and
`w`'s partner in `μ` does. -/
theorem blocking_lemma (μ : M ≃ W) (m₀ : M) (h₀ : P.Improves μ m₀) :
    ∃ h w, P.Blocks μ h w ∧ ¬ P.Improves μ h ∧ P.Improves μ (μ.symm w) := by
  classical
  have hB := reach_bounded (P := P)
  by_cases hA : ∃ m', P.Improves μ m' ∧ ¬ P.Improves μ (P.daMatching.symm (μ m'))
  · -- the women given to better-off proposers are not all their deferred-acceptance partners
    obtain ⟨m', hm', hnot⟩ := hA
    set w := μ m' with hw
    set h := P.daMatching.symm w
    have hμMh : P.daMatching h = w := by simp [h]
    refine ⟨h, w, ⟨?_, ?_⟩, hnot, by rw [hw, Equiv.symm_apply_apply]; exact hm'⟩
    · have hle : P.rankM h (P.daMatching h) ≤ P.rankM h (μ h) := not_lt.1 hnot
      rw [hμMh] at hle
      have hne : μ h ≠ w := fun e => by
        have : h = m' := μ.injective (e.trans hw)
        exact hnot (this ▸ hm')
      exact lt_of_le_of_ne hle (fun e => hne ((P.rankM h).injective e).symm)
    · have hlt : (P.rankM m' w : ℕ) < P.daState m' := improves_iff.1 hm'
      obtain ⟨m'', hm'', hrk⟩ := (reach_inv (P := P) _).2.1 m' w hlt
      have : m'' = h := by
        rw [Equiv.eq_symm_apply, daMatching_apply]; exact hm''
      rw [this] at hrk
      rw [hw, Equiv.symm_apply_apply]
      exact hrk
  · push Not at hA
    -- the last round in which a better-off proposer makes his final proposal
    set N := Fintype.card W * Fintype.card W
    have hex : ∀ m, ∃ t, P.reach t m = P.daState m := fun m => ⟨N, by rw [reach_eq_daState le_rfl]⟩
    let tf : M → ℕ := fun m => Nat.find (hex m)
    set S := univ.filter (fun m => P.Improves μ m)
    have hS : ∀ m, m ∈ S ↔ P.Improves μ m := fun m => by simp [S]
    obtain ⟨ms, hmsS, hmax⟩ := S.exists_max_image tf ⟨m₀, (hS m₀).2 h₀⟩
    set T := tf ms with hTdef
    have hT : P.reach T ms = P.daState ms := Nat.find_spec (hex ms)
    have hmsImp : (P.rankM ms (μ ms) : ℕ) < P.daState ms := improves_iff.1 ((hS ms).1 hmsS)
    have hT0 : T ≠ 0 := by
      intro h0
      have h1 : P.reach T ms = 0 := by rw [h0]; rfl
      omega
    have hT1 : P.reach (T - 1) ms ≠ P.daState ms := Nat.find_min (hex ms) (by have : T = Nat.find (hex ms) := rfl; omega)
    set w := P.daMatching ms
    -- some better-off proposer `m'` is matched to `w` under `μ`
    obtain ⟨m', hm'S, hm'w⟩ : ∃ m' ∈ S, μ m' = w := by
      have hmaps : Set.MapsTo (fun m => P.daMatching.symm (μ m)) S S := fun m hm =>
        (hS _).2 (hA m ((hS m).1 hm))
      have hinj : Set.InjOn (fun m => P.daMatching.symm (μ m)) S := fun a _ b _ hab =>
        μ.injective (P.daMatching.symm.injective hab)
      obtain ⟨m', hm', hm'eq⟩ := Finset.surjOn_of_injOn_of_card_le _ hmaps hinj le_rfl hmsS
      refine ⟨m', hm', ?_⟩
      have := congrArg P.daMatching hm'eq
      simp only [Equiv.apply_symm_apply] at this
      exact this
    have hm'Imp : (P.rankM m' w : ℕ) < P.daState m' := by rw [← hm'w]; exact improves_iff.1 ((hS m').1 hm'S)
    -- the round `r` in which `w` rejects `m'`
    set ρ := (P.rankM m' w : ℕ) with hρdef
    have hex2 : ∃ t, ρ < P.reach t m' := ⟨N, by rw [reach_eq_daState le_rfl]; exact hm'Imp⟩
    set s := Nat.find hex2 with hsdef
    have hs : ρ < P.reach s m' := Nat.find_spec hex2
    have hs0 : s ≠ 0 := by
      intro h0; have : P.reach 0 m' = 0 := rfl; rw [← h0] at this; omega
    set r := s - 1 with hrdef
    have hrle : ¬ ρ < P.reach r m' := Nat.find_min hex2 (by omega)
    have hrs : r + 1 = s := by omega
    have hsucc := reach_succ_le (P := P) r m'
    rw [hrs] at hsucc
    have hreq : P.reach r m' = ρ := by omega
    have hwr : w = P.propose (P.reach r) m' := eq_propose_of_rank (hB r) hreq.symm
    have hnk : ¬ P.Kept (P.reach r) m' := by
      intro hk
      have := step_of_kept hk
      rw [← reach_succ, hrs] at this
      omega
    obtain ⟨m'', hm''w, hm''rk⟩ := not_kept_iff.1 hnk
    rw [← hwr] at hm''w hm''rk
    -- `r < T`
    have hrT : r < T := by
      have htf : r < tf m' := by
        by_contra hc
        push Not at hc
        have h1 : P.reach (tf m') m' = P.daState m' := Nat.find_spec (hex m')
        have h2 := reach_mono (P := P) hc m'
        have h3 := reach_le_daState (P := P) r m'
        omega
      exact lt_of_lt_of_le htf (hmax m' hm'S)
    -- the proposer `h` whom `w` holds in round `T - 1`
    obtain ⟨m₂, hm₂w, hm₂le⟩ := held_mono (P := P) r (T - 1 - r) m''
    rw [show r + (T - 1 - r) = T - 1 by omega, hm''w] at hm₂w
    rw [hm''w] at hm₂le
    obtain ⟨h, hhw, hhk, hhle⟩ := exists_kept (P := P) (P.reach (T - 1)) m₂
    rw [hm₂w] at hhw hhle
    have hTsucc : P.reach T = P.step (P.reach (T - 1)) := by
      rw [← reach_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hT0)]
    have hhT : P.reach T h = P.reach (T - 1) h := by rw [hTsucc, step_of_kept hhk]
    have hhwT : P.propose (P.reach T) h = w := by rw [propose_congr hhT, hhw]
    have hhm' : P.rankW w h < P.rankW w m' := lt_of_le_of_lt (hhle.trans hm₂le) hm''rk
    -- `ms` proposes to `w` in round `T` for the first time and is kept
    have hmsw : P.propose (P.reach T) ms = w := by
      rw [propose_congr hT]; rfl
    have hne : h ≠ ms := by
      intro e
      rw [e] at hhw
      have h1 := rank_propose (hB (T - 1)) ms
      rw [hhw] at h1
      have h2 := daMatching_rank (P := P) ms
      exact hT1 (h1.symm.trans h2)
    have hmskept : P.Kept (P.reach T) ms := by
      by_contra hk
      have h1 := step_of_not_kept hk
      rw [← reach_succ] at h1
      have h2 := reach_le_daState (P := P) (T + 1) ms
      omega
    have hwms : P.rankW w ms < P.rankW w h := by
      have := hmskept h (hhwT.trans hmsw.symm)
      rw [hmsw] at this
      exact lt_of_le_of_ne this (fun e => hne ((P.rankW w).injective e).symm)
    have hhnk : ¬ P.Kept (P.reach T) h := by
      intro hk
      have := hk ms (hmsw.trans hhwT.symm)
      rw [hhwT] at this
      exact absurd hwms (not_lt.2 this)
    have hhstep : P.reach (T + 1) h = P.reach T h + 1 := by
      rw [reach_succ, step_of_not_kept hhnk]
    -- `h` is not better off under `μ`
    have hhnot : ¬ P.Improves μ h := by
      intro hImp
      have htf : tf h ≤ T := hmax h ((hS h).2 hImp)
      have h1 : P.reach (tf h) h = P.daState h := Nat.find_spec (hex h)
      have h2 := reach_mono (P := P) htf h
      have h3 := reach_le_daState (P := P) T h
      have h4 := reach_le_daState (P := P) (T + 1) h
      omega
    have hKh : P.daState h ≤ (P.rankM h (μ h) : ℕ) := not_lt.1 (fun c => hhnot (improves_iff.2 c))
    have hrankw : (P.rankM h w : ℕ) = P.reach T h := by
      rw [← hhwT]; exact rank_propose (hB T) h
    have h4 := reach_le_daState (P := P) (T + 1) h
    refine ⟨h, w, ⟨?_, ?_⟩, hhnot, ?_⟩
    · rw [Fin.lt_def]; omega
    · have : μ.symm w = m' := by rw [← hm'w, Equiv.symm_apply_apply]
      rw [this]; exact hhm'
    · have : μ.symm w = m' := by rw [← hm'w, Equiv.symm_apply_apply]
      rw [this]; exact (hS m').1 hm'S

/-! ### Strategy-proofness -/

variable (P) in
/-- DEFINITION. The market in which proposer `m` reports the ranking `r` and everyone else
reports truthfully. -/
def withReport (m : M) (r : W ≃ Fin (Fintype.card W)) : Market M W :=
  { P with rankM := Function.update P.rankM m r }

/-- PROVED (Dubins and Freedman 1981; Roth 1982). Deferred acceptance is strategy-proof for
proposers: for every proposer `m` and every ranking `r` he might report instead of his true
one (everyone else reporting truthfully), `m`'s true ranking puts his truthful
deferred-acceptance partner at least as high as the partner he gets by reporting `r`. -/
theorem strategyproof_proposers (m : M) (r : W ≃ Fin (Fintype.card W)) :
    P.rankM m (P.daMatching m) ≤ P.rankM m ((P.withReport m r).daMatching m) := by
  by_contra hlt
  push Not at hlt
  set μ' := (P.withReport m r).daMatching
  obtain ⟨h, w, ⟨hb1, hb2⟩, hhnot, -⟩ := blocking_lemma (P := P) μ' m hlt
  have hhm : h ≠ m := fun e => hhnot (e ▸ hlt)
  apply daMatching_stable (P := P.withReport m r) h w
  refine ⟨?_, hb2⟩
  show (Function.update P.rankM m r) h w < (Function.update P.rankM m r) h (μ' h)
  rw [Function.update_of_ne hhm]
  exact hb1

end FortyTwo.Economics.Matching.Market
