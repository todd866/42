/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Signalling.Games.Axelrod.ClusterInvasion

set_option linter.unusedSectionVars false

/-!
# Nice Strategies Must Be Provocable (Axelrod Prop. 4)

Formalises Axelrod's Proposition 4 (1984, Appendix B [verify prop. number]): a nice (never first
to defect) strategy that is collectively stable must be provoked by the opponent's first defection.

We prove the result at three levels of strategy richness, showing the exact distinction between
immediate and eventual provocation:

1. **Reactive memory-one (`CooperationRules.MemOne`)**: `nice_memOne_collectivelyStable_provocable`
   (PROVED, cf. Axelrod 1984 Prop. 4, restricted to `MemOne`). Every nice, collectively stable
   `MemOne` strategy has `σ.resp .D = .D` (immediate
   retaliation; in fact `σ = TFT`).
2. **Full memory-one (`MemOneFull`, conditioning on `(ownLast, oppLast)`)**:
   `nice_memOneFull_collectivelyStable_provocable` (PROVED, cf. Axelrod 1984 Prop. 4, restricted
   to `MemOneFull`). Among the 8 nice `MemOneFull`
   strategies (which include tit-for-tat and win-stay-lose-shift), every collectively stable
   strategy must satisfy `σ.resp .C .D = .D` (immediate retaliation on the first defection).
3. **Full history-dependent strategies (`Strat := Hist → Act`)**:
   * `nice_strat_collectivelyStable_eventually_provoked` (BRIDGE): every nice, collectively
     stable strategy must eventually defect against a one-shot defector (`∃ t ≥ 1`, opponent
     defects at `t`).
   * `delayedGrim_collectivelyStable_not_immediate` (PROVED): in full `Strat`, immediate
     retaliation at `t = 1` is *not* required — `delayedGrim` (cooperate on rounds 0 and 1,
     then grim trigger) is nice, does not retaliate at `t = 1`, and is collectively stable
     whenever `(T - R) / (T - P) ≤ w ^ 2`.

## References
* R. Axelrod, *The Evolution of Cooperation*, Basic Books (1984), Appendix B, Prop. 4 [verify].
-/

open Unification.Signalling.GameTheory.GrimTrigger
open Unification.Signalling.GameTheory.CooperationRules

namespace Unification.Signalling.GameTheory.Reciprocity

noncomputable section

/-! ### Part 1: Reactive memory-one (`CooperationRules.MemOne`) -/

/-- DEFINITION. A `MemOne` strategy is nice if it starts with `C` and answers `C` with `C`. -/
def IsNiceMemOne (σ : MemOne) : Prop := σ.first = .C ∧ σ.resp .C = .C

/-- DEFINITION. A `MemOne` strategy is immediately provoked by defection if `σ.resp .D = .D`. -/
def IsProvocableMemOne (σ : MemOne) : Prop := σ.resp .D = .D

/-- DEFINITION. Collective stability within `MemOne`. -/
def IsCollectivelyStableMemOne (T R P S w : ℝ) (σ : MemOne) : Prop :=
  ∀ τ : MemOne, payoff T R P S w (ofMemOne τ) (ofMemOne σ) ≤
    payoff T R P S w (ofMemOne σ) (ofMemOne σ)

theorem ofMemOne_isNice {σ : MemOne} (h : IsNiceMemOne σ) : IsNice (ofMemOne σ) := by
  intro hist hc
  cases hist with
  | nil => simp [ofMemOne, h.1, moveToAct]
  | cons x xs =>
    have hx : x = (.C, .C) := hc x List.mem_cons_self
    subst hx
    simp [ofMemOne, actToMove, h.2, moveToAct]

/-- PROVED (cf. Axelrod 1984, Prop. 4 [verify], restricted to `MemOne`). A nice `MemOne`
strategy that is
collectively stable (even just within `MemOne`) must be provoked by the first defection
(`σ.resp .D = .D`), and in fact equals `TFT`. -/
theorem nice_memOne_collectivelyStable_provocable {T R P S w : ℝ}
    (hRT : R < T) (hw0 : 0 ≤ w) (hw1 : w < 1)
    {σ : MemOne} (hNice : IsNiceMemOne σ) (hCS : IsCollectivelyStableMemOne T R P S w σ) :
    IsProvocableMemOne σ ∧ σ = TFT := by
  have h1w : 0 < 1 - w := by linarith
  have hprov : σ.resp .D = .D := by
    by_contra hne
    have hC : σ.resp .D = .C := by cases h : σ.resp .D <;> simp_all
    have hplay : ∀ t : ℕ, symPlay (ofMemOne ALLD) (ofMemOne σ) t = (.D, .C) := by
      intro t
      induction t with
      | zero => simp [symPlay, symHist, swapH, ofMemOne, ALLD, hNice.1, moveToAct]
      | succ t ih =>
        simp only [symPlay, symHist_succ, swapH, List.map_cons, Prod.swap_prod_mk, ofMemOne, ALLD]
        change (moveToAct .D, moveToAct (σ.resp (actToMove (symPlay (ofMemOne ALLD) (ofMemOne σ) t).1))) = _
        rw [ih]
        simp [actToMove, hC, moveToAct]
    have hV_allD : payoff T R P S w (ofMemOne ALLD) (ofMemOne σ) = T / (1 - w) := by
      unfold payoff
      rw [← disc_const hw0 hw1 T]
      unfold disc
      exact tsum_congr fun t => by dsimp only; rw [hplay t]; rfl
    have hV_self : payoff T R P S w (ofMemOne σ) (ofMemOne σ) = R / (1 - w) :=
      payoff_nice_nice hw0 hw1 T R P S (ofMemOne_isNice hNice) (ofMemOne_isNice hNice)
    have hle := hCS ALLD
    rw [hV_allD, hV_self] at hle
    have hlt : R / (1 - w) < T / (1 - w) := div_lt_div_of_pos_right hRT h1w
    linarith
  refine ⟨hprov, ?_⟩
  cases σ with
  | mk f r =>
    simp only [IsNiceMemOne] at hNice
    simp only [TFT]
    congr 1
    · exact hNice.1
    · funext m
      cases m
      · exact hNice.2
      · exact hprov

/-! ### Part 2: Full memory-one (`MemOneFull`, conditioning on `(ownLast, oppLast)`) -/

/-- DEFINITION. A full deterministic memory-one strategy: an initial move and a response to
`(ownLast, oppLast)`. There are 16 such strategies, 8 of them nice. -/
structure MemOneFull where
  first : Act
  resp : Act → Act → Act

/-- DEFINITION. Embed `MemOneFull` into `Strat`. -/
def ofMemOneFull (σ : MemOneFull) : Strat
  | [] => σ.first
  | (own, opp) :: _ => σ.resp own opp

/-- DEFINITION. Always-defect, tit-for-tat, and win-stay-lose-shift as `MemOneFull` strategies. -/
def allDFull : MemOneFull := ⟨.D, fun _ _ => .D⟩
def tftFull : MemOneFull := ⟨.C, fun _ opp => opp⟩
def wslsFull : MemOneFull := ⟨.C, fun own opp => if own = opp then .C else .D⟩

/-- DEFINITION. A `MemOneFull` strategy is nice iff it opens with `C` and replies `C` to `(C, C)`. -/
def IsNiceMemOneFull (σ : MemOneFull) : Prop := σ.first = .C ∧ σ.resp .C .C = .C

/-- DEFINITION. A `MemOneFull` strategy is immediately provoked by the first defection iff
after `(C, D)` (it cooperated, opponent defected) it replies `D`. -/
def IsProvocableMemOneFull (σ : MemOneFull) : Prop := σ.resp .C .D = .D

/-- DEFINITION. Collective stability within `MemOneFull`. -/
def IsCollectivelyStableMemOneFull (T R P S w : ℝ) (σ : MemOneFull) : Prop :=
  ∀ τ : MemOneFull, payoff T R P S w (ofMemOneFull τ) (ofMemOneFull σ) ≤
    payoff T R P S w (ofMemOneFull σ) (ofMemOneFull σ)

theorem ofMemOneFull_isNice {σ : MemOneFull} (h : IsNiceMemOneFull σ) :
    IsNice (ofMemOneFull σ) := by
  intro hist hc
  cases hist with
  | nil => exact h.1
  | cons x xs =>
    have hx : x = (.C, .C) := hc x List.mem_cons_self
    subst hx
    exact h.2

/-- PROVED (cf. Axelrod 1984, Prop. 4 [verify], restricted to `MemOneFull`). Every nice full
memory-one
strategy that is collectively stable within `MemOneFull` must retaliate immediately after
the first defection: `σ.resp .C .D = .D`. -/
theorem nice_memOneFull_collectivelyStable_provocable {T R P S w : ℝ}
    (hRT : R < T) (hw0 : 0 ≤ w) (hw1 : w < 1)
    {σ : MemOneFull} (hNice : IsNiceMemOneFull σ)
    (hCS : IsCollectivelyStableMemOneFull T R P S w σ) :
    IsProvocableMemOneFull σ := by
  have h1w : 0 < 1 - w := by linarith
  by_contra hne
  unfold IsProvocableMemOneFull at hne
  have hC : σ.resp .C .D = .C := by cases h : σ.resp .C .D <;> simp_all
  have hplay : ∀ t : ℕ, symPlay (ofMemOneFull allDFull) (ofMemOneFull σ) t = (.D, .C) := by
    intro t
    induction t with
    | zero => simp [symPlay, symHist, swapH, ofMemOneFull, allDFull, hNice.1]
    | succ t ih =>
      change (Act.D, σ.resp (symPlay (ofMemOneFull allDFull) (ofMemOneFull σ) t).2
        (symPlay (ofMemOneFull allDFull) (ofMemOneFull σ) t).1) = _
      rw [ih]
      simp [hC]
  have hV_allD : payoff T R P S w (ofMemOneFull allDFull) (ofMemOneFull σ) = T / (1 - w) := by
    unfold payoff
    rw [← disc_const hw0 hw1 T]
    unfold disc
    exact tsum_congr fun t => by dsimp only; rw [hplay t]; rfl
  have hV_self : payoff T R P S w (ofMemOneFull σ) (ofMemOneFull σ) = R / (1 - w) :=
    payoff_nice_nice hw0 hw1 T R P S (ofMemOneFull_isNice hNice) (ofMemOneFull_isNice hNice)
  have hle := hCS allDFull
  rw [hV_allD, hV_self] at hle
  have hlt : R / (1 - w) < T / (1 - w) := div_lt_div_of_pos_right hRT h1w
  linarith

/-! ### Part 3: Full history-dependent strategies (`Strat`) -/

/-- DEFINITION. One-shot defector: defects at round `0`, then cooperates forever. -/
def oneShotD : Strat
  | [] => .D
  | _ :: _ => .C

/-- BRIDGE (Axelrod 1984, Prop. 4 in full `Strat` [verify]). Every nice, collectively stable
strategy `σ : Strat` must eventually be provoked by a single round-0 defection: there exists
`t ≥ 1` at which `σ` defects against `oneShotD`. -/
theorem nice_strat_collectivelyStable_eventually_provoked {T R P S w : ℝ}
    (hRT : R < T) (hw0 : 0 ≤ w) (hw1 : w < 1)
    {σ : Strat} (hNice : IsNice σ) (hCS : IsCollectivelyStable T R P S w σ) :
    ∃ t : ℕ, 1 ≤ t ∧ (symPlay oneShotD σ t).2 = .D := by
  by_contra hall
  push Not at hall
  have hC : ∀ t : ℕ, 1 ≤ t → (symPlay oneShotD σ t).2 = .C := fun t ht => by
    have hne := hall t ht
    cases h : (symPlay oneShotD σ t).2 <;> simp_all
  have h0 : symPlay oneShotD σ 0 = (.D, .C) := by
    exact Prod.ext rfl (hNice [] (fun x hx => by cases hx))
  have hsucc : ∀ t : ℕ, symPlay oneShotD σ (t + 1) = (.C, .C) := fun t => by
    refine Prod.ext ?_ (hC (t + 1) (by omega))
    simp [symPlay, symHist_succ, oneShotD]
  have hx : ∀ t, |u T R P S (symPlay oneShotD σ t).1 (symPlay oneShotD σ t).2| ≤
      |T| + |R| + |P| + |S| := fun t => u_bound T R P S _ _
  have hV_dev : payoff T R P S w oneShotD σ = T + w * (R / (1 - w)) := by
    rw [payoff, disc_split hw0 hw1 hx 0, Finset.sum_range_one, pow_zero, one_mul, zero_add, pow_one]
    have hx0 : u T R P S (symPlay oneShotD σ 0).1 (symPlay oneShotD σ 0).2 = T := by
      rw [h0]; rfl
    have htail : disc w (fun t => u T R P S (symPlay oneShotD σ (t + 1)).1
        (symPlay oneShotD σ (t + 1)).2) = R / (1 - w) := by
      rw [← disc_const hw0 hw1 R]
      unfold disc
      exact tsum_congr fun t => by dsimp only; rw [hsucc t]; rfl
    rw [hx0, htail]
  have hV_self : payoff T R P S w σ σ = R / (1 - w) :=
    payoff_nice_nice hw0 hw1 T R P S hNice hNice
  have h1w : 0 < 1 - w := by linarith
  have hR_split : R / (1 - w) = R + w * (R / (1 - w)) := by
    field_simp; ring
  have hle := hCS oneShotD
  rw [hV_dev, hV_self] at hle
  linarith [hR_split]

/-- DEFINITION. Delayed grim trigger: cooperates on rounds `0` and `1` regardless of history,
then plays grim trigger from round `2` onward. -/
def delayedGrim : Strat := fun h =>
  if h.length ≤ 1 then .C else if Clean h then .C else .D

theorem delayedGrim_isNice : IsNice delayedGrim := by
  intro h hc
  unfold delayedGrim
  split_ifs <;> rfl

theorem delayedGrim_swapH (h : Hist) : delayedGrim (swapH h) = delayedGrim h := by
  have hlen : (swapH h).length = h.length := by simp [swapH]
  simp only [delayedGrim, hlen, clean_swapH]

theorem symHist_length (σ₀ σ₁ : Strat) (t : ℕ) : (symHist σ₀ σ₁ t).length = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [symHist_succ, ih]

theorem mem_symHist_mono (σ₀ σ₁ : Strat) {x : Act × Act} {t : ℕ}
    (hx : x ∈ symHist σ₀ σ₁ t) : ∀ s, t ≤ s → x ∈ symHist σ₀ σ₁ s := by
  intro s hs
  induction s, hs using Nat.le_induction with
  | base => exact hx
  | succ s _ ih => rw [symHist_succ]; exact List.mem_cons_of_mem _ ih

/-- PROVED. In full `Strat`, immediate retaliation at round `1` is not required for collective
stability: `delayedGrim` is nice, still cooperates at round `1` against `oneShotD`, and is
collectively stable against all `τ : Strat` whenever `(T - R) / (T - P) ≤ w ^ 2`. -/
theorem delayedGrim_collectivelyStable_not_immediate {T R P S w : ℝ}
    (hSP : S < P) (hPR : P < R) (hRT : R < T) (hw0 : 0 ≤ w) (hw1 : w < 1)
    (hw2 : (T - R) / (T - P) ≤ w ^ 2) :
    IsNice delayedGrim ∧
      (symPlay oneShotD delayedGrim 1).2 = .C ∧
      IsCollectivelyStable T R P S w delayedGrim := by
  refine ⟨delayedGrim_isNice, ?_, ?_⟩
  · simp [symPlay, symHist, delayedGrim, swapH]
  · intro τ
    have h1w : 0 < 1 - w := by linarith
    have hTP : 0 < T - P := by linarith
    have hcond2 : T - R ≤ w ^ 2 * (T - P) := (div_le_iff₀ hTP).mp hw2
    have hcond1 : T - R ≤ w * (T - P) := by
      have : w ^ 2 ≤ w := by nlinarith
      nlinarith
    rw [payoff_nice_nice hw0 hw1 T R P S delayedGrim_isNice delayedGrim_isNice]
    set M := |T| + |R| + |P| + |S|
    have hx : ∀ t, |u T R P S (symPlay τ delayedGrim t).1 (symPlay τ delayedGrim t).2| ≤ M :=
      fun t => u_bound T R P S _ _
    have hM : |P| ≤ M := hM_P T R P S
    have huD : ∀ a, u T R P S a .D ≤ P := fun a => by cases a <;> simp [u, hSP.le]
    have huMax : ∀ a b, u T R P S a b ≤ T := fun a b => by
      cases a <;> cases b <;> simp [u] <;> linarith
    by_cases hall : ∀ t, (symPlay τ delayedGrim t).1 = .C
    · have hclean : ∀ t, Clean (symHist τ delayedGrim t) := by
        intro t
        induction t with
        | zero => intro x hx; cases hx
        | succ t ih =>
          rw [symHist_succ]
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · refine Prod.ext (hall t) ?_
            simp only [symPlay, delayedGrim_swapH]
            exact delayedGrim_isNice _ ih
          · exact ih x hx
      rw [payoff, ← disc_const hw0 hw1 R]
      apply le_of_eq
      unfold disc
      refine tsum_congr fun t => ?_
      dsimp only
      have h2 : (symPlay τ delayedGrim t).2 = .C := by
        simp only [symPlay, delayedGrim_swapH]
        exact delayedGrim_isNice _ (hclean t)
      rw [hall t, h2]; rfl
    · push Not at hall
      classical
      have hex : ∃ t, (symPlay τ delayedGrim t).1 = .D := by
        obtain ⟨t, ht⟩ := hall
        exact ⟨t, act_eq_D ht⟩
      set k := Nat.find hex
      have hk : (symPlay τ delayedGrim k).1 = .D := Nat.find_spec hex
      have hbefore : ∀ t, t < k → (symPlay τ delayedGrim t).1 = .C := fun t ht =>
        by_contra fun hne => Nat.find_min hex ht (act_eq_D hne)
      have hcleank : ∀ t, t ≤ k → Clean (symHist τ delayedGrim t) := by
        intro t ht
        induction t with
        | zero => intro x hx; cases hx
        | succ t ih =>
          rw [symHist_succ]
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · refine Prod.ext (hbefore t (by omega)) ?_
            simp only [symPlay, delayedGrim_swapH]
            exact delayedGrim_isNice _ (ih (by omega))
          · exact ih (by omega) x hx
      have hdirty : ∀ t, k + 1 ≤ t → ¬ Clean (symHist τ delayedGrim t) := by
        intro t ht hc
        have hmem : symPlay τ delayedGrim k ∈ symHist τ delayedGrim t :=
          mem_symHist_mono τ delayedGrim (by rw [symHist_succ]; exact List.mem_cons_self) t ht
        have heq := hc _ hmem
        have h1 := congrArg Prod.fst heq
        rw [hk] at h1
        exact absurd h1 (by simp)
      by_cases hk0 : k = 0
      · -- First defection at k = 0: pays T at 0, ≤ T at 1, ≤ P for t ≥ 2
        rw [payoff, disc_split hw0 hw1 hx 1, Finset.sum_range_succ, Finset.sum_range_one]
        have htail : disc w (fun t => u T R P S (symPlay τ delayedGrim (t + 2)).1
            (symPlay τ delayedGrim (t + 2)).2) ≤ P / (1 - w) := by
          rw [← disc_const hw0 hw1 P]
          refine disc_mono hw0 hw1 (fun t => hx _) (fun _ => hM) fun t => ?_
          have h2 : (symPlay τ delayedGrim (t + 2)).2 = .D := by
            change delayedGrim (swapH (symHist τ delayedGrim (t + 2))) = .D
            rw [delayedGrim_swapH]
            simp only [delayedGrim, symHist_length]
            have hlen : ¬ (t + 2 ≤ 1) := by omega
            have hd : ¬ Clean (symHist τ delayedGrim (t + 2)) := hdirty (t + 2) (by omega)
            simp [hlen, hd]
          rw [h2]; exact huD _
        have h0le : u T R P S (symPlay τ delayedGrim 0).1 (symPlay τ delayedGrim 0).2 ≤ T :=
          huMax _ _
        have h1le : u T R P S (symPlay τ delayedGrim 1).1 (symPlay τ delayedGrim 1).2 ≤ T :=
          huMax _ _
        have hstep1 : w ^ 0 * u T R P S (symPlay τ delayedGrim 0).1 (symPlay τ delayedGrim 0).2 +
            w ^ 1 * u T R P S (symPlay τ delayedGrim 1).1 (symPlay τ delayedGrim 1).2 ≤
            T + w * T := by
          rw [pow_zero, one_mul, pow_one]
          nlinarith
        have hstep2 : w ^ 2 * disc w (fun t => u T R P S (symPlay τ delayedGrim (t + 2)).1
            (symPlay τ delayedGrim (t + 2)).2) ≤ w ^ 2 * (P / (1 - w)) :=
          mul_le_mul_of_nonneg_left htail (sq_nonneg w)
        have hkey : T + w * T + w ^ 2 * (P / (1 - w)) ≤ R / (1 - w) := by
          have hid : R / (1 - w) - (T + w * T + w ^ 2 * (P / (1 - w))) =
              (w ^ 2 * (T - P) - (T - R)) / (1 - w) := by
            field_simp; ring
          have hnn : 0 ≤ (w ^ 2 * (T - P) - (T - R)) / (1 - w) :=
            div_nonneg (by linarith) h1w.le
          linarith
        linarith
      · -- First defection at k ≥ 1: delayedGrim punishes immediately at k + 1 (length ≥ 2)
        rw [payoff]
        refine first_defection_bound hw0 hw1 hcond1 hx hM k ?_ ?_ ?_
        · intro t ht
          have h2 : (symPlay τ delayedGrim t).2 = .C := by
            simp only [symPlay, delayedGrim_swapH]
            exact delayedGrim_isNice _ (hcleank t ht.le)
          rw [hbefore t ht, h2]; rfl
        · have h2 : (symPlay τ delayedGrim k).2 = .C := by
            simp only [symPlay, delayedGrim_swapH]
            exact delayedGrim_isNice _ (hcleank k le_rfl)
          rw [hk, h2]; rfl
        · intro t ht
          have h2 : (symPlay τ delayedGrim t).2 = .D := by
            change delayedGrim (swapH (symHist τ delayedGrim t)) = .D
            rw [delayedGrim_swapH]
            simp only [delayedGrim, symHist_length]
            have hlen : ¬ (t ≤ 1) := by omega
            have hd : ¬ Clean (symHist τ delayedGrim t) := hdirty t (by omega)
            simp [hlen, hd]
          rw [h2]; exact huD _

end

end Unification.Signalling.GameTheory.Reciprocity

#print axioms Unification.Signalling.GameTheory.Reciprocity.nice_memOne_collectivelyStable_provocable
#print axioms Unification.Signalling.GameTheory.Reciprocity.nice_memOneFull_collectivelyStable_provocable
#print axioms Unification.Signalling.GameTheory.Reciprocity.nice_strat_collectivelyStable_eventually_provoked
#print axioms Unification.Signalling.GameTheory.Reciprocity.delayedGrim_collectivelyStable_not_immediate
