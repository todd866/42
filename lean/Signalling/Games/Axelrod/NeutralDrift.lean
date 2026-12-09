/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Signalling.Games.Axelrod.ClusterInvasion
import Signalling.Games.ESS
import Games.Replicator

set_option linter.unusedSectionVars false

/-!
# Counter-Results (a): Neutral Drift and Failure of Pure Evolutionary Stability

Formalises the evolutionary-stability critique of tit-for-tat and pure repeated-game strategies
(Boyd & Lorberbaum 1987; Selten 1983), connecting directly to `Games.Replicator.IsESS` (upstream
`whole`) and `Signalling.Games.ESS.notESS_of_alternative_best_reply`.

Axelrod's collective stability (`∀ τ, V(τ, σ) ≤ V(σ, σ)`) is a *weak* (symmetric Nash) condition:
it allows neutral mutants that tie the resident. Maynard Smith's ESS condition requires that any
distinct alternative best reply `τ` earn strictly less against itself than the resident earns
against `τ` (`V(τ, τ) < V(σ, τ)`).

Main results:
* `allC_ties_tft_vs_tft`, `tft_ties_allC_vs_allC`, `allD_beats_allC`, `tft_allC_allD_drift_path`
  (PROVED, cf. Boyd & Lorberbaum 1987 [verify]; their general theorem is not proved here):
  always-cooperate ties tit-for-tat against both
  tit-for-tat and itself (`R / (1 - w)`), while always-defect strictly beats always-cooperate
  (`T / (1 - w) > R / (1 - w)`). This exhibits the neutral-drift path
  `TFT → ALLC (neutral) → ALLD invades ALLC`.
* `tft_not_ess_against_allC` (PROVED, cf. Boyd & Lorberbaum 1987): tit-for-tat fails `CooperationRules.IsESSAgainst` against
  always-cooperate for every `0 ≤ w < 1`.
* `tft_not_ess_threeStratGame` (PROVED, cf. Boyd & Lorberbaum 1987): in the 3-strategy symmetric game `{TFT, ALLC, ALLD}`
  packaged as an upstream `Games.Core.SymmetricGame (Fin 3)`, pure tit-for-tat is not an ESS
  (`¬ Games.Replicator.IsESS`), proved via `ESS.notESS_of_alternative_best_reply`.
* `tf2t_beats_tft_against_stft` (PROVED, cf. the two-mutant mechanism of Boyd & Lorberbaum 1987
  [verify]):
  tit-for-two-tats ties tit-for-tat against tit-for-tat, and whenever `0 < w < 1` and
  `w > (T - R) / (R - S)` (the exact upper branch of Axelrod's collective-stability condition),
  tit-for-two-tats strictly outscores tit-for-tat against suspicious tit-for-tat (`stft`).
* `no_pure_ess_in_strat` (PROVED, cf. Selten 1983 off-path behavioral equivalence [verify]; not
  Boyd & Lorberbaum's theorem and not Selten's extensive-form theorem): in the
  unrestricted deterministic strategy space `Strat := Hist → Act`, *every* pure strategy `σ` has
  a distinct mutant `τ ≠ σ` differing only at an unreached one-round history, so `V(τ, σ) =
  V(σ, σ)` and `V(σ, τ) = V(τ, τ)`. Note the distinction: this off-path tie holds for every `w`;
  Boyd & Lorberbaum's (1987) deeper result rules out pure ESS even among behaviourally distinct
  strategies (with small errors or two-mutant invasion) for large `w`, illustrated here by
  `tft_allC_allD_drift_path` and `tf2t_beats_tft_against_stft`.

## References
* R. Boyd & J. P. Lorberbaum, *No pure strategy is evolutionarily stable in the repeated
  Prisoner's Dilemma game*, Nature 327 (1987), 58–59.
* R. Selten, *Evolutionary stability in extensive two-person games*, Math. Soc. Sci. 5 (1983),
  269–363 [verify].
* J. Bendor & P. Swistak, *The evolutionary stability of cooperation*, Amer. Polit. Sci. Rev.
  91 (1997), 290–307 [verify].
-/

open Games.Core hiding disc summable_disc disc_const disc_mono disc_split
open Games.Replicator Unification.Landauer
open Unification.Signalling.GameTheory.GrimTrigger
open Unification.Signalling.GameTheory.CooperationRules
open Unification.Signalling.GameTheory.ESS

namespace Unification.Signalling.GameTheory.Reciprocity

noncomputable section

/-! ### Neutral-drift path: `TFT → ALLC → ALLD` -/

theorem payoff_allC_allC {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w < 1) (T R P S : ℝ) :
    payoff T R P S w allC allC = R / (1 - w) :=
  payoff_nice_nice hw0 hw1 T R P S allC_isNice allC_isNice

theorem payoff_allC_tft {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w < 1) (T R P S : ℝ) :
    payoff T R P S w allC tft = R / (1 - w) :=
  payoff_nice_nice hw0 hw1 T R P S allC_isNice tft_isNice

theorem payoff_tft_allC {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w < 1) (T R P S : ℝ) :
    payoff T R P S w tft allC = R / (1 - w) :=
  payoff_nice_nice hw0 hw1 T R P S tft_isNice allC_isNice

theorem payoff_allD_allC {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w < 1) (T R P S : ℝ) :
    payoff T R P S w allD allC = T / (1 - w) := by
  unfold payoff
  rw [← disc_const hw0 hw1 T]
  unfold disc
  refine tsum_congr fun t => ?_
  dsimp only
  rw [symPlay_allD_fst, symPlay_allC_snd]; rfl

/-- PROVED (cf. Boyd & Lorberbaum 1987). Always-cooperate ties tit-for-tat against tit-for-tat. -/
theorem allC_ties_tft_vs_tft {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w < 1) (T R P S : ℝ) :
    payoff T R P S w allC tft = payoff T R P S w tft tft := by
  rw [payoff_allC_tft hw0 hw1, payoff_tft_tft hw0 hw1]

/-- PROVED (cf. Boyd & Lorberbaum 1987). Tit-for-tat ties always-cooperate against
always-cooperate. -/
theorem tft_ties_allC_vs_allC {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w < 1) (T R P S : ℝ) :
    payoff T R P S w tft allC = payoff T R P S w allC allC := by
  rw [payoff_tft_allC hw0 hw1, payoff_allC_allC hw0 hw1]

/-- PROVED (cf. Boyd & Lorberbaum 1987). Always-defect strictly outscores always-cooperate
against always-cooperate. -/
theorem allD_beats_allC {T R P S w : ℝ} (hRT : R < T) (hw0 : 0 ≤ w) (hw1 : w < 1) :
    payoff T R P S w allC allC < payoff T R P S w allD allC := by
  rw [payoff_allC_allC hw0 hw1, payoff_allD_allC hw0 hw1]
  exact div_lt_div_of_pos_right hRT (by linarith)

/-- PROVED (cf. Boyd & Lorberbaum 1987). The neutral-drift vulnerability of tit-for-tat:
`allC` ties `tft` against `tft`, `tft` does not beat `allC` against `allC`, and `allD`
strictly invades `allC`. -/
theorem tft_allC_allD_drift_path {T R P S w : ℝ} (hRT : R < T) (hw0 : 0 ≤ w) (hw1 : w < 1) :
    payoff T R P S w allC tft = payoff T R P S w tft tft ∧
      payoff T R P S w tft allC = payoff T R P S w allC allC ∧
      payoff T R P S w allC allC < payoff T R P S w allD allC :=
  ⟨allC_ties_tft_vs_tft hw0 hw1 T R P S,
   tft_ties_allC_vs_allC hw0 hw1 T R P S,
   allD_beats_allC hRT hw0 hw1⟩

/-- PROVED (cf. Boyd & Lorberbaum 1987). Tit-for-tat fails Maynard Smith's ESS condition against
always-cooperate for every
`0 ≤ w < 1`. -/
theorem tft_not_ess_against_allC {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w < 1) (T R P S : ℝ) :
    ¬ IsESSAgainst (payoff T R P S w tft tft) (payoff T R P S w tft allC)
        (payoff T R P S w allC tft) (payoff T R P S w allC allC) := by
  unfold IsESSAgainst
  rw [allC_ties_tft_vs_tft hw0 hw1, tft_ties_allC_vs_allC hw0 hw1]
  rintro (h | ⟨-, h⟩) <;> exact lt_irrefl _ h

/-! ### Connection to upstream `Games.Replicator.IsESS` and `Signalling.Games.ESS` -/

/-- DEFINITION. Strategy index `0 = tft`, `1 = allC`, `2 = allD`. -/
def threeStrat : Fin 3 → Strat
  | 0 => tft
  | 1 => allC
  | 2 => allD

/-- DEFINITION. The three-strategy symmetric game `{tft, allC, allD}` over the repeated PD
payoffs, as an upstream `Games.Core.SymmetricGame (Fin 3)`. -/
def threeStratGame (T R P S w : ℝ) : SymmetricGame (Fin 3) where
  payoff i j := payoff T R P S w (threeStrat i) (threeStrat j)

private theorem threeStratGame_payoff_pure (T R P S w : ℝ) (i j : Fin 3) :
    (threeStratGame T R P S w).expectedPayoff (MixedStrategy.pure i) (MixedStrategy.pure j) =
      payoff T R P S w (threeStrat i) (threeStrat j) := by
  unfold SymmetricGame.expectedPayoff bilinearPayoff MixedStrategy.pure ProbDist.pointMass
  simp [threeStratGame]

/-- PROVED (cf. Boyd & Lorberbaum 1987). In `{tft, allC, allD}`, pure tit-for-tat is never an
upstream
`Games.Replicator.IsESS`, proved via `ESS.notESS_of_alternative_best_reply` with mutant `allC`. -/
theorem tft_not_ess_threeStratGame {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w < 1) (T R P S : ℝ) :
    ¬ IsESS (threeStratGame T R P S w) (MixedStrategy.pure (0 : Fin 3)) := by
  refine notESS_of_alternative_best_reply (y := MixedStrategy.pure (1 : Fin 3)) ?_ ?_ ?_
  · intro h
    have := congrArg (fun p : MixedStrategy (Fin 3) => p.prob 1) h
    simp [MixedStrategy.pure, ProbDist.pointMass] at this
  · rw [threeStratGame_payoff_pure, threeStratGame_payoff_pure]
    exact allC_ties_tft_vs_tft hw0 hw1 T R P S
  · rw [threeStratGame_payoff_pure, threeStratGame_payoff_pure]
    exact le_of_eq (tft_ties_allC_vs_allC hw0 hw1 T R P S)

/-! ### Two-mutant advantage: `TF2T` strictly beats `TFT` against `STFT` -/

/-- DEFINITION. Tit-for-two-tats: defects only if the opponent defected on both of the last
two rounds; cooperates otherwise. -/
def tf2t : Strat
  | (_, .D) :: (_, .D) :: _ => .D
  | _ => .C

theorem tf2t_isNice : IsNice tf2t := by
  intro h hc
  cases h with
  | nil => rfl
  | cons x xs =>
    have hx : x = (.C, .C) := hc x List.mem_cons_self
    subst hx
    cases xs <;> rfl

theorem payoff_tf2t_tft {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w < 1) (T R P S : ℝ) :
    payoff T R P S w tf2t tft = payoff T R P S w tft tft := by
  rw [payoff_nice_nice hw0 hw1 T R P S tf2t_isNice tft_isNice, payoff_tft_tft hw0 hw1]

theorem symPlay_tft_stft (t : ℕ) :
    symPlay tft stft t = if t % 2 = 0 then (.C, .D) else (.D, .C) := by
  rw [symPlay_swap, symPlay_stft_tft]
  split_ifs <;> rfl

theorem payoff_tft_stft {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w < 1) (T R P S : ℝ) :
    payoff T R P S w tft stft = (S + w * T) / (1 - w ^ 2) := by
  unfold payoff
  rw [← disc_alternating hw0 hw1 S T]
  unfold disc
  refine tsum_congr fun t => ?_
  dsimp only
  rw [symPlay_tft_stft]
  split_ifs <;> rfl

theorem symPlay_tf2t_stft_zero : symPlay tf2t stft 0 = (.C, .D) := rfl

theorem symPlay_tf2t_stft_succ (t : ℕ) : symPlay tf2t stft (t + 1) = (.C, .C) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change (tf2t (symPlay tf2t stft (t + 1) :: symHist tf2t stft (t + 1)),
            stft (swapH (symPlay tf2t stft (t + 1) :: symHist tf2t stft (t + 1)))) = _
    rw [ih]
    simp [tf2t, stft, ofMemOne, STFT, swapH, moveToAct, actToMove]

theorem payoff_tf2t_stft {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w < 1) (T R P S : ℝ) :
    payoff T R P S w tf2t stft = S + w * (R / (1 - w)) := by
  have hx : ∀ t, |u T R P S (symPlay tf2t stft t).1 (symPlay tf2t stft t).2| ≤
      |T| + |R| + |P| + |S| := fun t => u_bound T R P S _ _
  rw [payoff, disc_split hw0 hw1 hx 0, Finset.sum_range_one, pow_zero, one_mul, zero_add, pow_one]
  have h0 : u T R P S (symPlay tf2t stft 0).1 (symPlay tf2t stft 0).2 = S := rfl
  have htail : disc w (fun t => u T R P S (symPlay tf2t stft (t + 1)).1
      (symPlay tf2t stft (t + 1)).2) = R / (1 - w) := by
    rw [← disc_const hw0 hw1 R]
    unfold disc
    exact tsum_congr fun t => by dsimp only; rw [symPlay_tf2t_stft_succ]; rfl
  rw [h0, htail]

/-- PROVED (cf. Boyd & Lorberbaum 1987 [verify]). Tit-for-two-tats ties tit-for-tat against
tit-for-tat, and whenever `0 < w < 1` and `w > (T - R) / (R - S)` (precisely when tit-for-tat
is strictly stable against `stft`), tit-for-two-tats strictly outscores tit-for-tat against
suspicious tit-for-tat (`stft`). -/
theorem tf2t_beats_tft_against_stft {T R P S w : ℝ}
    (hSR : S < R) (hw0 : 0 < w) (hw1 : w < 1)
    (hw : (T - R) / (R - S) < w) :
    payoff T R P S w tf2t tft = payoff T R P S w tft tft ∧
      payoff T R P S w tft stft < payoff T R P S w tf2t stft := by
  refine ⟨payoff_tf2t_tft hw0.le hw1 T R P S, ?_⟩
  rw [payoff_tft_stft hw0.le hw1, payoff_tf2t_stft hw0.le hw1]
  have hRS : 0 < R - S := by linarith
  have h1w : 0 < 1 - w := by linarith
  have h1w2 : 0 < 1 - w ^ 2 := by nlinarith
  have hcond : T - R < w * (R - S) := (div_lt_iff₀ hRS).mp hw
  have hid : (S + w * (R / (1 - w))) - (S + w * T) / (1 - w ^ 2) =
      w * (w * (R - S) - (T - R)) / (1 - w ^ 2) := by
    have hne1 : 1 - w ≠ 0 := h1w.ne'
    have hne2 : 1 - w ^ 2 ≠ 0 := h1w2.ne'
    field_simp; ring
  have hpos : 0 < w * (w * (R - S) - (T - R)) / (1 - w ^ 2) :=
    div_pos (mul_pos hw0 (by linarith)) h1w2
  linarith

/-! ### General off-path non-ESS in unrestricted `Strat` (Selten 1983) -/

/-- DEFINITION. Flip an action (`C ↔ D`). -/
def flipAct : Act → Act
  | .C => .D
  | .D => .C

theorem flipAct_ne (a : Act) : flipAct a ≠ a := by cases a <;> decide

/-- DEFINITION. Given a pure strategy `σ : Strat`, construct a distinct mutant `offPathMutant σ`
that agrees with `σ` everywhere except on the one-round off-path history `[(flipAct (σ []), σ [])]`. -/
def offPathMutant (σ : Strat) : Strat := fun h =>
  if h = [(flipAct (σ []), σ [])] then flipAct (σ h) else σ h

theorem offPathMutant_ne (σ : Strat) : offPathMutant σ ≠ σ := by
  intro heq
  have h := congrFun heq [(flipAct (σ []), σ [])]
  simp only [offPathMutant, ↓reduceIte] at h
  exact flipAct_ne _ h

private theorem symHist_len (σ₀ σ₁ : Strat) (t : ℕ) : (symHist σ₀ σ₁ t).length = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [symHist_succ, ih]

private theorem offPath_ne_self_hist (σ : Strat) (t : ℕ) :
    symHist σ σ t ≠ [(flipAct (σ []), σ [])] := by
  cases t with
  | zero => simp [symHist]
  | succ t =>
    cases t with
    | zero =>
      simp only [symHist, swapH, List.map_nil, ne_eq, List.cons.injEq, Prod.mk.injEq, and_true]
      intro h
      exact (flipAct_ne (σ [])).symm h
    | succ t =>
      intro heq
      have hlen := congrArg List.length heq
      rw [symHist_len] at hlen
      simp at hlen

private theorem symHist_offPath_left (σ : Strat) (t : ℕ) :
    symHist (offPathMutant σ) σ t = symHist σ σ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [symHist, ih]
    have hne := offPath_ne_self_hist σ t
    simp [offPathMutant, hne]

private theorem symHist_offPath_both (σ : Strat) (t : ℕ) :
    symHist (offPathMutant σ) (offPathMutant σ) t = symHist σ σ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [symHist, ih]
    have hne := offPath_ne_self_hist σ t
    have hswap : swapH (symHist σ σ t) = symHist σ σ t := (symHist_swap σ σ t).symm
    simp [offPathMutant, hne, hswap]

/-- PROVED (cf. Selten 1983 off-path behavioral equivalence [verify]). In the unrestricted pure
strategy space `Strat := Hist → Act`, no pure strategy `σ` satisfies Maynard Smith's strict
ESS condition: `offPathMutant σ` is a distinct strategy (`≠ σ`) that generates identical play
against `σ` and against itself, so `V(τ, σ) = V(σ, σ)` and `V(σ, τ) = V(τ, τ)`. -/
theorem no_pure_ess_in_strat (T R P S w : ℝ) (σ : Strat) :
    ∃ τ : Strat, τ ≠ σ ∧
      ¬ IsESSAgainst (payoff T R P S w σ σ) (payoff T R P S w σ τ)
          (payoff T R P S w τ σ) (payoff T R P S w τ τ) := by
  refine ⟨offPathMutant σ, offPathMutant_ne σ, ?_⟩
  have h1 : payoff T R P S w (offPathMutant σ) σ = payoff T R P S w σ σ := by
    unfold payoff disc
    refine tsum_congr fun t => ?_
    have hhist := symHist_offPath_left σ t
    have hne := offPath_ne_self_hist σ t
    simp [symPlay, hhist, offPathMutant, hne]
  have h2 : payoff T R P S w σ (offPathMutant σ) = payoff T R P S w σ σ := by
    unfold payoff disc
    refine tsum_congr fun t => ?_
    have hsp : symPlay σ (offPathMutant σ) t = (symPlay (offPathMutant σ) σ t).swap :=
      symPlay_swap (offPathMutant σ) σ t
    have hhist := symHist_offPath_left σ t
    have hne := offPath_ne_self_hist σ t
    have hself := symPlay_swap σ σ t
    have hplay : symPlay (offPathMutant σ) σ t = symPlay σ σ t := by
      simp [symPlay, hhist, offPathMutant, hne]
    dsimp only
    rw [hsp, hplay, ← hself]
  have h3 : payoff T R P S w (offPathMutant σ) (offPathMutant σ) = payoff T R P S w σ σ := by
    unfold payoff disc
    refine tsum_congr fun t => ?_
    have hhist := symHist_offPath_both σ t
    have hne := offPath_ne_self_hist σ t
    have hswap : swapH (symHist σ σ t) = symHist σ σ t := (symHist_swap σ σ t).symm
    simp [symPlay, hhist, offPathMutant, hne, hswap]
  unfold IsESSAgainst
  rw [h1, h2, h3]
  rintro (h | ⟨-, h⟩) <;> exact lt_irrefl _ h

end

end Unification.Signalling.GameTheory.Reciprocity

#print axioms Unification.Signalling.GameTheory.Reciprocity.allC_ties_tft_vs_tft
#print axioms Unification.Signalling.GameTheory.Reciprocity.tft_ties_allC_vs_allC
#print axioms Unification.Signalling.GameTheory.Reciprocity.allD_beats_allC
#print axioms Unification.Signalling.GameTheory.Reciprocity.tft_allC_allD_drift_path
#print axioms Unification.Signalling.GameTheory.Reciprocity.tft_not_ess_against_allC
#print axioms Unification.Signalling.GameTheory.Reciprocity.tft_not_ess_threeStratGame
#print axioms Unification.Signalling.GameTheory.Reciprocity.tf2t_beats_tft_against_stft
#print axioms Unification.Signalling.GameTheory.Reciprocity.no_pure_ess_in_strat
