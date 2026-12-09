/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Signalling.Games.CooperationRules
import Signalling.Games.GrimTrigger
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option linter.unusedSectionVars false

/-!
# Repeated Prisoner's Dilemma: Collective Stability of Tit-for-Tat and Always-Defect

Formalises collective stability in the infinitely repeated Prisoner's Dilemma with stage payoffs
`S < P < R < T` and continuation probability (discount factor) `0 ≤ w < 1`, over the full
space of pure history-dependent strategies `Strat := Hist → Act` (reusing the stage game,
histories, and discounted sums of `Signalling.Games.GrimTrigger`, and bridging directly to the
memory-one donation game of `Signalling.Games.CooperationRules`).

Each player observes the history from its own perspective `(own_move, opponent_move)` newest
first (`symHist`, `symPlay`, `payoff`).

Main results:
* `payoff_donation_eq_V`: for any two memory-one strategies, `payoff` in the donation-game
  specialisation `T = b, R = b - c, P = 0, S = -c` equals `CooperationRules.V`.
* `payoff_grim_eq_V₀`: against grim trigger, `payoff` coincides with `GrimTrigger.V₀`.
* `tft_collectivelyStable_iff` (BRIDGE; Axelrod 1984, Prop. 2 [verify prop. number]):
  tit-for-tat is collectively stable against all pure history-dependent strategies iff
  `max ((T - R) / (T - P)) ((T - R) / (R - S)) ≤ w`.
  Sufficiency is proved via a two-state potential (Bellman) telescoping bound; necessity uses
  the two explicit invaders `allD` (giving `(T - R)/(T - P) ≤ w`) and suspicious tit-for-tat
  `stft` (giving `(T - R)/(R - S) ≤ w`).
* `allD_collectivelyStable` (BRIDGE; Axelrod 1984, Prop. 1/2 [verify prop. number]):
  always-defect is collectively stable for every `0 ≤ w < 1`.
* `donation_tft_threshold_eq` (PROVED): in the donation game, both branches of the `max` equal
  `c / b`. The same ratio appears in `CooperationRules.tft_ess_iff`, which is a different test
  (strict ESS against `ALLD` alone, `c / b < w`).

## References
* R. Axelrod, *The Evolution of Cooperation*, Basic Books (1984), Ch. 3 and Appendix B [verify].
* R. Axelrod & W. D. Hamilton, *The evolution of cooperation*, Science 211 (1981), 1390–1396.
-/

open Filter Topology
open Unification.Signalling.GameTheory.GrimTrigger
open Unification.Signalling.GameTheory.CooperationRules

namespace Unification.Signalling.GameTheory.Reciprocity

noncomputable section

/-! ### Bridging `CooperationRules.Move` / `MemOne` and `GrimTrigger.Act` / `Strat` -/

/-- DEFINITION. Map `CooperationRules.Move` to `GrimTrigger.Act`. -/
def moveToAct : Move → Act
  | .C => .C
  | .D => .D

/-- DEFINITION. Map `GrimTrigger.Act` to `CooperationRules.Move`. -/
def actToMove : Act → Move
  | .C => .C
  | .D => .D

theorem moveToAct_actToMove (a : Act) : moveToAct (actToMove a) = a := by
  cases a <;> rfl

theorem actToMove_moveToAct (m : Move) : actToMove (moveToAct m) = m := by
  cases m <;> rfl

/-- DEFINITION. Embed a `CooperationRules.MemOne` strategy into full-history strategies `Strat`,
reading the opponent's last move from the head of the player's own-perspective history. -/
def ofMemOne (σ : MemOne) : Strat
  | [] => moveToAct σ.first
  | (_, opp) :: _ => moveToAct (σ.resp (actToMove opp))

/-- DEFINITION. Canonical memory-one strategies embedded into `Strat`. -/
def ALLC : MemOne := ⟨.C, fun _ => .C⟩
def STFT : MemOne := ⟨.D, id⟩

def tft : Strat := ofMemOne TFT
def allD : Strat := ofMemOne ALLD
def allC : Strat := ofMemOne ALLC
def stft : Strat := ofMemOne STFT

/-! ### Symmetric two-player play from own-perspective histories -/

/-- DEFINITION. History from player 0's perspective after `t` rounds of `(σ₀, σ₁)`: each player
reads past pairs as `(own, opponent)`, newest first. -/
def symHist (σ₀ σ₁ : Strat) : ℕ → Hist
  | 0 => []
  | t + 1 =>
    let h := symHist σ₀ σ₁ t
    (σ₀ h, σ₁ (swapH h)) :: h

/-- DEFINITION. The action pair `(player 0, player 1)` played in round `t`. -/
def symPlay (σ₀ σ₁ : Strat) (t : ℕ) : Act × Act :=
  let h := symHist σ₀ σ₁ t
  (σ₀ h, σ₁ (swapH h))

theorem symHist_succ (σ₀ σ₁ : Strat) (t : ℕ) :
    symHist σ₀ σ₁ (t + 1) = symPlay σ₀ σ₁ t :: symHist σ₀ σ₁ t := rfl

theorem symHist_swap (σ₀ σ₁ : Strat) (t : ℕ) :
    symHist σ₁ σ₀ t = swapH (symHist σ₀ σ₁ t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [symHist, ih, swapH_swapH]
    rfl

theorem symPlay_swap (σ₀ σ₁ : Strat) (t : ℕ) :
    symPlay σ₁ σ₀ t = (symPlay σ₀ σ₁ t).swap := by
  unfold symPlay
  dsimp only
  rw [symHist_swap, swapH_swapH]
  rfl

theorem symPlay_self_eq (σ : Strat) (t : ℕ) :
    (symPlay σ σ t).1 = (symPlay σ σ t).2 := by
  have h := symPlay_swap σ σ t
  exact congrArg Prod.fst h

/-- DEFINITION. Expected discounted payoff of player 0 playing `σ₀` against `σ₁`. -/
def payoff (T R P S w : ℝ) (σ₀ σ₁ : Strat) : ℝ :=
  disc w (fun t => u T R P S (symPlay σ₀ σ₁ t).1 (symPlay σ₀ σ₁ t).2)

/-- PROVED. Embedding `MemOne` strategies into `symPlay` reproduces `CooperationRules.play`. -/
theorem symPlay_ofMemOne (σ τ : MemOne) (t : ℕ) :
    symPlay (ofMemOne σ) (ofMemOne τ) t =
      (moveToAct (CooperationRules.play σ τ t).1, moveToAct (CooperationRules.play σ τ t).2) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change (ofMemOne σ (symPlay (ofMemOne σ) (ofMemOne τ) t :: symHist (ofMemOne σ) (ofMemOne τ) t),
      ofMemOne τ (swapH (symPlay (ofMemOne σ) (ofMemOne τ) t :: symHist (ofMemOne σ) (ofMemOne τ) t))) = _
    rw [ih]
    simp only [ofMemOne, swapH, List.map_cons, Prod.swap_prod_mk, actToMove_moveToAct,
      CooperationRules.play]

/-- PROVED. In the donation-game specialisation `T = b, R = b - c, P = 0, S = -c`, `payoff`
on embedded `MemOne` strategies agrees exactly with `CooperationRules.V`. -/
theorem payoff_donation_eq_V (b c w : ℝ) (σ τ : MemOne) :
    payoff b (b - c) 0 (-c) w (ofMemOne σ) (ofMemOne τ) = CooperationRules.V b c w σ τ := by
  unfold payoff disc CooperationRules.V
  refine tsum_congr fun t => ?_
  dsimp only
  rw [symPlay_ofMemOne]
  cases h1 : (CooperationRules.play σ τ t).1 <;>
    cases h2 : (CooperationRules.play σ τ t).2 <;>
    simp [u, moveToAct, stage, h1, h2]

/-- PROVED. Against `GrimTrigger.grim`, `symPlay` and `payoff` coincide with
`GrimTrigger.play` and `GrimTrigger.V₀`. -/
theorem symHist_grim_eq (σ : Strat) (t : ℕ) :
    symHist σ grim t = GrimTrigger.hist σ grim [] t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [symHist, GrimTrigger.hist, ih, grim_swapH]

theorem payoff_grim_eq_V₀ (T R P S w : ℝ) (σ : Strat) :
    payoff T R P S w σ grim = V₀ T R P S w σ grim [] := by
  unfold payoff V₀ disc
  refine tsum_congr fun t => ?_
  simp only [symPlay, GrimTrigger.play, symHist_grim_eq, grim_swapH]

/-! ### Collective stability definition and payoff computations -/

/-- DEFINITION. A strategy `σ` is collectively stable (Axelrod 1984) if no pure strategy
`τ : Strat` earns strictly more against `σ` than `σ` earns against itself. -/
def IsCollectivelyStable (T R P S w : ℝ) (σ : Strat) : Prop :=
  ∀ τ : Strat, payoff T R P S w τ σ ≤ payoff T R P S w σ σ

/-- PROVED. Against `tft`, player 1 plays `C` in round `0` and copies player 0's previous move
in every later round. -/
theorem symPlay_tft_snd_zero (τ : Strat) : (symPlay τ tft 0).2 = .C := rfl

theorem symPlay_tft_snd_succ (τ : Strat) (t : ℕ) :
    (symPlay τ tft (t + 1)).2 = (symPlay τ tft t).1 := by
  simp only [symPlay, symHist_succ, swapH, List.map_cons, Prod.swap_prod_mk, tft, ofMemOne,
    TFT, id, moveToAct_actToMove]

/-- PROVED. Against `allD`, player 1 plays `D` in every round. -/
theorem symPlay_allD_snd (τ : Strat) (t : ℕ) : (symPlay τ allD t).2 = .D := by
  cases t <;> rfl

theorem symPlay_allD_fst (τ : Strat) (t : ℕ) : (symPlay allD τ t).1 = .D := by
  cases t <;> rfl

theorem symPlay_allC_fst (τ : Strat) (t : ℕ) : (symPlay allC τ t).1 = .C := by
  cases t <;> rfl

theorem symPlay_allC_snd (τ : Strat) (t : ℕ) : (symPlay τ allC t).2 = .C := by
  cases t <;> rfl

theorem symPlay_tft_tft (t : ℕ) : symPlay tft tft t = (.C, .C) := by
  rw [tft, symPlay_ofMemOne, play_TFT_TFT]; rfl

theorem symPlay_allD_allD (t : ℕ) : symPlay allD allD t = (.D, .D) := by
  rw [allD, symPlay_ofMemOne, play_ALLD_ALLD]; rfl

theorem symPlay_allD_tft_succ (t : ℕ) : symPlay allD tft (t + 1) = (.D, .D) := by
  rw [allD, tft, symPlay_ofMemOne, play_ALLD_TFT]; rfl

theorem symPlay_tft_allD_succ (t : ℕ) : symPlay tft allD (t + 1) = (.D, .D) := by
  rw [tft, allD, symPlay_ofMemOne, play_TFT_ALLD]; rfl

theorem symPlay_stft_tft (t : ℕ) :
    symPlay stft tft t = if t % 2 = 0 then (.D, .C) else (.C, .D) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [symPlay, symHist_succ, swapH, List.map_cons, Prod.swap_prod_mk, stft, tft,
      ofMemOne, STFT, TFT, id]
    change (moveToAct (actToMove (symPlay stft tft t).2),
            moveToAct (actToMove (symPlay stft tft t).1)) = _
    rw [ih]
    split_ifs with h1 h2 h2
    · omega
    · rfl
    · rfl
    · omega

/-- PROVED. Closed-form discounted payoffs for the key strategy pairs. -/
theorem payoff_tft_tft {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w < 1) (T R P S : ℝ) :
    payoff T R P S w tft tft = R / (1 - w) := by
  unfold payoff
  rw [← disc_const hw0 hw1 R]
  unfold disc
  exact tsum_congr fun t => by simp [symPlay_tft_tft, u]

theorem payoff_allD_allD {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w < 1) (T R P S : ℝ) :
    payoff T R P S w allD allD = P / (1 - w) := by
  unfold payoff
  rw [← disc_const hw0 hw1 P]
  unfold disc
  exact tsum_congr fun t => by simp [symPlay_allD_allD, u]

theorem payoff_allD_tft {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w < 1) (T R P S : ℝ) :
    payoff T R P S w allD tft = T + w * (P / (1 - w)) := by
  have hx : ∀ t, |u T R P S (symPlay allD tft t).1 (symPlay allD tft t).2| ≤
      |T| + |R| + |P| + |S| := fun t => u_bound T R P S _ _
  rw [payoff, disc_split hw0 hw1 hx 0, Finset.sum_range_one, pow_zero, one_mul, zero_add, pow_one]
  have h0 : u T R P S (symPlay allD tft 0).1 (symPlay allD tft 0).2 = T := rfl
  have htail : disc w (fun t => u T R P S (symPlay allD tft (t + 1)).1
      (symPlay allD tft (t + 1)).2) = P / (1 - w) := by
    rw [← disc_const hw0 hw1 P]
    unfold disc
    exact tsum_congr fun t => by dsimp only; rw [symPlay_allD_tft_succ]; rfl
  rw [h0, htail]

theorem payoff_tft_allD {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w < 1) (T R P S : ℝ) :
    payoff T R P S w tft allD = S + w * (P / (1 - w)) := by
  have hx : ∀ t, |u T R P S (symPlay tft allD t).1 (symPlay tft allD t).2| ≤
      |T| + |R| + |P| + |S| := fun t => u_bound T R P S _ _
  rw [payoff, disc_split hw0 hw1 hx 0, Finset.sum_range_one, pow_zero, one_mul, zero_add, pow_one]
  have h0 : u T R P S (symPlay tft allD 0).1 (symPlay tft allD 0).2 = S := rfl
  have htail : disc w (fun t => u T R P S (symPlay tft allD (t + 1)).1
      (symPlay tft allD (t + 1)).2) = P / (1 - w) := by
    rw [← disc_const hw0 hw1 P]
    unfold disc
    exact tsum_congr fun t => by dsimp only; rw [symPlay_tft_allD_succ]; rfl
  rw [h0, htail]

/-- PROVED. Alternating discounted sum `a + w b + w² a + w³ b + ⋯ = (a + w b) / (1 - w²)`. -/
theorem disc_alternating {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w < 1) (a b : ℝ) :
    disc w (fun t => if t % 2 = 0 then a else b) = (a + w * b) / (1 - w ^ 2) := by
  have hw2_0 : 0 ≤ w ^ 2 := sq_nonneg w
  have hw2_1 : w ^ 2 < 1 := by nlinarith
  have h1w2 : 1 - w ^ 2 ≠ 0 := by linarith
  have hsum : Summable (fun t => w ^ t * (if t % 2 = 0 then a else b)) := by
    refine summable_disc hw0 hw1 (M := |a| + |b|) fun t => ?_
    split_ifs <;> linarith [abs_nonneg a, abs_nonneg b]
  have h_even_sum : Summable (fun k : ℕ => (w ^ 2) ^ k * a) :=
    (summable_geometric_of_lt_one hw2_0 hw2_1).mul_right a
  have h_odd_sum : Summable (fun k : ℕ => (w ^ 2) ^ k * (w * b)) :=
    (summable_geometric_of_lt_one hw2_0 hw2_1).mul_right (w * b)
  have h_pair : ∀ N : ℕ,
      ∑ t ∈ Finset.range (2 * N), w ^ t * (if t % 2 = 0 then a else b) =
        ∑ k ∈ Finset.range N, (w ^ 2) ^ k * (a + w * b) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]
      have h1 : (2 * N) % 2 = 0 := by omega
      have h2 : (2 * N + 1) % 2 ≠ 0 := by omega
      simp only [h1, h2, ↓reduceIte]
      rw [pow_succ, pow_mul]
      ring
  have h_lim_lhs : Tendsto (fun N => ∑ t ∈ Finset.range (2 * N),
      w ^ t * (if t % 2 = 0 then a else b)) atTop (𝓝 (disc w (fun t => if t % 2 = 0 then a else b))) :=
    hsum.hasSum.tendsto_sum_nat.comp
      (tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n (by norm_num)) tendsto_id)
  have h_lim_rhs : Tendsto (fun N => ∑ k ∈ Finset.range N, (w ^ 2) ^ k * (a + w * b))
      atTop (𝓝 ((a + w * b) / (1 - w ^ 2))) := by
    have hs : HasSum (fun k : ℕ => (w ^ 2) ^ k * (a + w * b)) ((a + w * b) / (1 - w ^ 2)) := by
      have hg := (hasSum_geometric_of_lt_one hw2_0 hw2_1).mul_right (a + w * b)
      convert hg using 1
      field_simp
    exact hs.tendsto_sum_nat
  exact tendsto_nhds_unique h_lim_lhs (by simpa only [h_pair] using h_lim_rhs)

theorem payoff_stft_tft {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w < 1) (T R P S : ℝ) :
    payoff T R P S w stft tft = (T + w * S) / (1 - w ^ 2) := by
  unfold payoff
  rw [← disc_alternating hw0 hw1 T S]
  unfold disc
  refine tsum_congr fun t => ?_
  dsimp only
  rw [symPlay_stft_tft]
  split_ifs <;> rfl

/-! ### Telescoping Bellman upper bound for discounted sums -/

/-- PROVED. If a bounded state potential `Φ : ℕ → ℝ` satisfies the one-step Bellman inequality
`x t + w * Φ (t + 1) ≤ Φ t` for every `t`, then `disc w x ≤ Φ 0`. -/
theorem disc_le_of_bellman {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w < 1)
    {x Φ : ℕ → ℝ} {M B : ℝ}
    (hx : ∀ t, |x t| ≤ M) (hΦ : ∀ t, |Φ t| ≤ B)
    (hstep : ∀ t, x t + w * Φ (t + 1) ≤ Φ t) :
    disc w x ≤ Φ 0 := by
  have hsum : Summable (fun t => w ^ t * x t) := summable_disc hw0 hw1 hx
  have hpart : ∀ N : ℕ, ∑ t ∈ Finset.range N, w ^ t * x t ≤ Φ 0 - w ^ N * Φ N := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have hs := mul_le_mul_of_nonneg_left (hstep N) (pow_nonneg hw0 N)
      rw [pow_succ]
      linarith
  have htail_zero : Tendsto (fun N => w ^ N * Φ N) atTop (𝓝 0) := by
    have hpow : Tendsto (fun N => w ^ N * B) atTop (𝓝 (0 * B)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hw0 hw1).mul_const B
    rw [zero_mul] at hpow
    have hneg : Tendsto (fun N => -(w ^ N * B)) atTop (𝓝 0) := by
      simpa using hpow.neg
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hneg hpow (fun N => ?_) (fun N => ?_)
    · have h1 := (abs_le.mp (hΦ N)).1
      have h2 := mul_le_mul_of_nonneg_left h1 (pow_nonneg hw0 N)
      linarith
    · have h1 := (abs_le.mp (hΦ N)).2
      exact mul_le_mul_of_nonneg_left h1 (pow_nonneg hw0 N)
  have hrhs : Tendsto (fun N => Φ 0 - w ^ N * Φ N) atTop (𝓝 (Φ 0)) := by
    simpa using tendsto_const_nhds.sub htail_zero
  exact le_of_tendsto_of_tendsto hsum.hasSum.tendsto_sum_nat hrhs
    (Filter.Eventually.of_forall hpart)

/-! ### Collective stability of TFT (Axelrod Prop. 2) and ALLD -/

/-- BRIDGE (Axelrod 1984, Prop. 2 [verify prop. number]). In the infinitely repeated Prisoner's
Dilemma with `S < P < R < T` and `0 ≤ w < 1`, tit-for-tat is collectively stable against all
pure history-dependent strategies `Strat` iff `w ≥ max ((T - R) / (T - P)) ((T - R) / (R - S))`. -/
theorem tft_collectivelyStable_iff {T R P S w : ℝ}
    (hSP : S < P) (hPR : P < R) (hRT : R < T) (hw0 : 0 ≤ w) (hw1 : w < 1) :
    IsCollectivelyStable T R P S w tft ↔
      max ((T - R) / (T - P)) ((T - R) / (R - S)) ≤ w := by
  have h1w : 0 < 1 - w := by linarith
  have h1w2 : 0 < 1 - w ^ 2 := by nlinarith
  have hTP : 0 < T - P := by linarith
  have hRS : 0 < R - S := by linarith
  rw [max_le_iff, div_le_iff₀ hTP, div_le_iff₀ hRS]
  constructor
  · intro hcs
    constructor
    · have h1 := hcs allD
      rw [payoff_allD_tft hw0 hw1, payoff_tft_tft hw0 hw1] at h1
      have hdiff : T + w * (P / (1 - w)) - R / (1 - w) =
          ((T - R) - w * (T - P)) / (1 - w) := by
        field_simp; ring
      have hle : ((T - R) - w * (T - P)) / (1 - w) ≤ 0 := by linarith
      have hnum : (T - R) - w * (T - P) ≤ 0 := by
        by_contra hpos; push Not at hpos
        linarith [div_pos hpos h1w]
      linarith
    · have h2 := hcs stft
      rw [payoff_stft_tft hw0 hw1, payoff_tft_tft hw0 hw1] at h2
      have hdiff : (T + w * S) / (1 - w ^ 2) - R / (1 - w) =
          ((T - R) - w * (R - S)) / (1 - w ^ 2) := by
        have hne1 : 1 - w ≠ 0 := h1w.ne'
        have hne2 : 1 - w ^ 2 ≠ 0 := h1w2.ne'
        field_simp; ring
      have hle : ((T - R) - w * (R - S)) / (1 - w ^ 2) ≤ 0 := by linarith
      have hnum : (T - R) - w * (R - S) ≤ 0 := by
        by_contra hpos; push Not at hpos
        linarith [div_pos hpos h1w2]
      linarith
  · rintro ⟨hcond1, hcond2⟩ τ
    rw [payoff_tft_tft hw0 hw1]
    set VC : ℝ := R / (1 - w)
    set VD : ℝ := max (S + w * VC) (P / (1 - w))
    let Φact : Act → ℝ := fun b => match b with | .C => VC | .D => VD
    let Φ : ℕ → ℝ := fun t => Φact (symPlay τ tft t).2
    have hΦ0 : Φ 0 = VC := by simp [Φ, Φact, symPlay_tft_snd_zero]
    rw [← hΦ0]
    refine disc_le_of_bellman hw0 hw1 (M := |T| + |R| + |P| + |S|) (B := |VC| + |VD|)
      (fun t => u_bound T R P S _ _) (fun t => ?_) (fun t => ?_)
    · cases h : (symPlay τ tft t).2 <;> simp only [Φ, Φact, h] <;>
        linarith [abs_nonneg VC, abs_nonneg VD]
    · simp only [Φ, symPlay_tft_snd_succ]
      cases ha : (symPlay τ tft t).1 <;> cases hb : (symPlay τ tft t).2 <;>
        simp only [u, Φact]
      · -- (C, C): R + w * VC ≤ VC
        have : R + w * VC = VC := by
          simp only [VC]; field_simp; ring
        linarith
      · -- (C, D): S + w * VC ≤ VD
        exact le_max_left _ _
      · -- (D, C): T + w * VD ≤ VC
        have hVD_le : T + w * VD ≤ VC := by
          simp only [VD]
          rw [mul_max_of_nonneg _ _ hw0, add_max]
          have h1 : T + w * (S + w * VC) ≤ VC := by
            have heq : VC - (T + w * (S + w * VC)) =
                (w * (R - S) - (T - R)) := by
              simp only [VC]; field_simp; ring
            linarith
          have h2 : T + w * (P / (1 - w)) ≤ VC := by
            have heq : VC - (T + w * (P / (1 - w))) =
                (w * (T - P) - (T - R)) / (1 - w) := by
              simp only [VC]; field_simp; ring
            have hnn : 0 ≤ (w * (T - P) - (T - R)) / (1 - w) :=
              div_nonneg (by linarith) h1w.le
            linarith
          exact max_le h1 h2
        exact hVD_le
      · -- (D, D): P + w * VD ≤ VD
        have hP : P / (1 - w) ≤ VD := le_max_right _ _
        have hmul : P + w * VD - VD = P - (1 - w) * VD := by ring
        have hle : P ≤ (1 - w) * VD := by
          have := mul_le_mul_of_nonneg_left hP h1w.le
          have hc : (1 - w) * (P / (1 - w)) = P := by field_simp
          linarith
        linarith

/-- BRIDGE (Axelrod 1984). Always-defect is collectively stable against all pure
history-dependent strategies for every `0 ≤ w < 1` (whenever `S ≤ P`). -/
theorem allD_collectivelyStable {T R P S w : ℝ}
    (hSP : S ≤ P) (hw0 : 0 ≤ w) (hw1 : w < 1) :
    IsCollectivelyStable T R P S w allD := by
  intro τ
  rw [payoff_allD_allD hw0 hw1, payoff, ← disc_const hw0 hw1 P]
  refine disc_mono hw0 hw1 (M := |T| + |R| + |P| + |S|)
    (fun t => u_bound T R P S _ _) (fun _ => hM_P T R P S) fun t => ?_
  rw [symPlay_allD_snd]
  cases (symPlay τ allD t).1 <;> simp [u, hSP]

/-- PROVED. In the donation game (`T = b, R = b - c, P = 0, S = -c`), both branches of the
collective-stability threshold coincide at `c / b`. The same ratio appears in
`CooperationRules.tft_ess_iff`, but that is a different test: strict ESS against `ALLD` alone
(`c / b < w`), whereas collective stability is a weak test against every `τ : Strat`, and
`NeutralDrift.tft_not_ess_against_allC` shows TFT is not an ESS against `ALLC` at any `w`. -/
theorem donation_tft_threshold_eq (b c : ℝ) :
    max ((b - (b - c)) / (b - 0)) ((b - (b - c)) / ((b - c) - (-c))) = c / b := by
  have h1 : b - (b - c) = c := by ring
  have h2 : b - 0 = b := by ring
  have h3 : (b - c) - (-c) = b := by ring
  rw [h1, h2, h3, max_self]

end

end Unification.Signalling.GameTheory.Reciprocity

#print axioms Unification.Signalling.GameTheory.Reciprocity.payoff_donation_eq_V
#print axioms Unification.Signalling.GameTheory.Reciprocity.payoff_grim_eq_V₀
#print axioms Unification.Signalling.GameTheory.Reciprocity.tft_collectivelyStable_iff
#print axioms Unification.Signalling.GameTheory.Reciprocity.allD_collectivelyStable
#print axioms Unification.Signalling.GameTheory.Reciprocity.donation_tft_threshold_eq
