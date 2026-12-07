/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import FortyTwo.PoliticalEconomy
import FortyTwo.Bridge.Ageing
import FortyTwo.Literature.Antigone

/-!
# Leo Tolstoy, *The Death of Ivan Ilyich*: A Life Lived by Readouts

**CONJECTURE (`ivanIlyichConjecture`):** Reading Leo Tolstoy's *The Death of Ivan Ilyich*
(Louise & Aylmer Maude translation, Public Domain) — *"Ivan Ilych's life had been most simple
and most ordinary and therefore most terrible"*, structured around *comme il faut* social
decorum, official separation from human reality, doctors arguing *"between a floating kidney
and appendicitis"*, and the family's lie versus Gerasim's unvarnished honesty — through
`FortyTwo.Primitives`, `FortyTwo.Bridge.Ageing`, and `FortyTwo.PoliticalEconomy`.

## What the Formal Model Proves

1. **Social *comme il faut* readouts cannot determine a good life
   (`comme_il_faut_cannot_determine_good_life`):**
   No finite `k`-state decorum readout (`k < |Ω|`) can determine an `UndefinedGood` over human
   existence.
2. **Living strictly by readouts caps life complexity and collapses welfare
   (`living_by_readouts_caps_complexity_and_welfare`):**
   Forcing life choices through a low-dimensional decorum code with override removed (`a = 0`)
   caps behaviours and futures at `≤ k < |X|` and drives multilevel welfare strictly below zero.
3. **Lagging decorum & clinical markers hide whole-life decline
   (`decorum_lags_behind_declining_whole`, `optimizing_decorum_worsens_whole_life`):**
   Reusing `FortyTwo.Bridge.Ageing.bufferedMarker`: along any strictly declining inner-life
   trajectory `C`, an exponentially buffered social/clinical readout strictly overestimates
   true health at every `t ≥ 1` and gives false reassurance past fragility thresholds; optimizing
   surface decorum at the expense of coupled human truth strictly worsens the whole.
4. **The family's deception (suppressing the truth of dying) strictly degrades truth compared
   to Gerasim's honest disclosure (`family_lie_degrades_truth_vs_gerasim`):**
   Directly instantiating `ban_noticing_strict_unconstrained`: banning the correlated mortality
   feature strictly raises error (`0 < banNoticingPenalty`).
-/

namespace FortyTwo.Literature.IvanIlyich

noncomputable section

open FortyTwo.Primitives
open FortyTwo.PoliticalEconomy
open FortyTwo.Bridge.Ageing
open FortyTwo.Literature.Antigone

/-- Epistemic tag: identifying *The Death of Ivan Ilyich* with the readout-driven life and
lagging-marker model is a conjecture. -/
def ivanIlyichConjecture : ClaimStatus := .conjecture

/-- Ivan Ilyich's *comme il faut* social-decorum code enforced without authentic override. -/
def commeIlFautCode (X : Type*) {k : ℕ} (R : FaithfulReadout X k)
    (B kSens θ : ℝ) (hB : 0 < B) (hk : 0 < kSens) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    StrictRuleNoOverride X k where
  label := "Ivan Ilyich's comme il faut decorum readout (Leo Tolstoy, The Death of Ivan Ilyich)"
  status := .conjecture
  readout := R
  budget := B
  budget_pos := hB
  sensitivity := kSens
  sensitivity_pos := hk
  condition := θ
  condition_pos := hθ0
  condition_lt_one := hθ1

/-- **No finite *comme il faut* social readout can determine an `UndefinedGood` over human life.** -/
theorem comme_il_faut_cannot_determine_good_life {Ω Val : Type*} [Fintype Ω] {k : ℕ}
    (decorum : Ω → Fin k) (goodLife : UndefinedGood Ω Val) (hΩ : k < Fintype.card Ω) :
    ¬ ∃ f : Fin k → Val, ∀ ω : Ω, f (decorum ω) = goodLife.eval ω :=
  low_dim_rule_cannot_determine_good decorum goodLife hΩ

/-- **Living strictly by low-dimensional readouts (`a = 0`) caps life complexity and drives
multilevel welfare strictly negative, whereas authentic interior override restores positive welfare.** -/
theorem living_by_readouts_caps_complexity_and_welfare {X : Type*} {k : ℕ}
    (R : FaithfulReadout X k) (hX : k < Nat.card X) (n : ℕ)
    {B kSens θ : ℝ} (hB : 0 < B) (hk : 0 < kSens) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    let I := commeIlFautCode X R B kSens θ hB hk hθ0 hθ1
    multilevelWelfare I.budget I.sensitivity I.condition 0 < 0 ∧
      0 < multilevelWelfare I.budget I.sensitivity I.condition
        (goodOptimum I.budget I.sensitivity I.condition) ∧
      Nat.card (Set.range I.readout.behaviour) ≤ k ∧
      Nat.card (Set.range fun x => I.readout.future x n) < Nat.card X := by
  dsimp only
  let I := commeIlFautCode X R B kSens θ hB hk hθ0 hθ1
  have hw := strict_rule_no_override_welfare_loss I
  have hc := strict_rule_without_override_bounds_complexity I.readout hX n
  exact ⟨hw.1, hw.2.1, hc.1, hc.2.2.2⟩

/-- **Lagging social/clinical readout overestimates declining whole life:**
along any strictly declining trajectory `C` with buffered decorum/clinical marker
`bufferedMarker C α` (`0 < α < 1`), the marker strictly overestimates true vitality at every
step `t ≥ 1` and produces false reassurance across a fragility threshold `θCrit`. -/
theorem decorum_lags_behind_declining_whole (C : ℕ → ℝ) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hdec : ∀ t, C (t + 1) < C t) {t : ℕ} (ht : 1 ≤ t) :
    C t < bufferedMarker C α t ∧
      ∃ θCrit : ℝ, C t < θCrit ∧ θCrit < bufferedMarker C α t :=
  ⟨lagging_marker_overestimates_declining_whole C hα0 hα1 hdec t ht,
   lagging_marker_false_reassurance_at_threshold C hα0 hα1 hdec ht⟩

/-- **Optimizing social decorum (*"what people of high standing consider proper"*) at the
expense of authentic human truth strictly improves the surface readout while strictly lowering
whole-life value.** -/
theorem optimizing_decorum_worsens_whole_life
    {decorumFit authenticVitality couplingWeight δDecorum δAuth : ℝ}
    (hc : 0 < couplingWeight) (hδD : 0 < δDecorum)
    (hnet : δDecorum < couplingWeight * δAuth) :
    decorumFit < decorumFit + δDecorum ∧
      (decorumFit + δDecorum) + couplingWeight * (authenticVitality - δAuth) <
        decorumFit + couplingWeight * authenticVitality :=
  treating_marker_at_expense_of_resilience_worsens_whole hc hδD hnet

/-- **The family's lie (suppressing mortality) strictly raises truth error over Gerasim's
uncensored honesty (`banNoticingPenalty > 0`).** -/
theorem family_lie_degrades_truth_vs_gerasim {D d : ℕ} (hd : D + 1 ≤ d)
    {σy ρ : ℝ} (hσ : 0 < σy) (hρ : ρ ≠ 0) :
    0 < banNoticingPenalty D d σy ρ ∧
      banNoticingPenalty D d σy ρ = betweenVariance σy ρ :=
  ban_noticing_strict_unconstrained hd hσ hρ

end

end FortyTwo.Literature.IvanIlyich
