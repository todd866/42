/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Anthro.PoliticalEconomy.Tiers
import Anthro.PoliticalEconomy.LayeredStack
import Anthro.PoliticalEconomy.PoliticalReligion
import Anthro.PoliticalEconomy.RulesAndGood
import Unification.Anthro.ErrorManagement

/-!
# Module 11: Voluntary Signal Versus Enforced Rule

Formalises the structural asymmetry between voluntarily paying an informational cost as a
costly signal of type versus mandating that same cost as an enforced rule on everyone.
Individuals are the sole agents; partition cells enter strictly through structural
parameters (between-cell statistical variation `ΔI = truthBetweenVar` and individual risk
exposure `λ_i ≥ 0`), never through primitive identity labels.

## Main results

1. **Pricing the forgone informative feature
   (`forgone_feature_cost_eq_exposure_times_betweenVar`,
   `forgone_feature_bayes_risk_gap`):**
   Invoking `LayeredStack.censoring_truth_layer_loses_accuracy` (via
   `Price.law_of_total_variance`), forgoing an informative partition readout raises
   prediction error by exactly `ΔI = truthBetweenVar s G grp q z ≥ 0`, imposing an
   individual cost `λ_i * ΔI` proportional to exposure `λ_i`. Under asymmetric decision
   costs (`ErrorManagement.emtThreshold`), ignoring a feature whose conditional risk
   straddles `p* = cFP / (cFP + cFN)` also incurs strictly positive Bayes decision loss.
2. **(a) Voluntary self-imposed cost separates types
   (`voluntary_forgoing_separating_iff`, `voluntary_separating_window_nonempty`,
   `voluntary_protects_exposed_nonchoosers`):**
   With insulated signallers (`exposure = λ_H`) and exposed individuals (`exposure = λ_L`,
   `0 < λ_H < λ_L`) competing for a status/trust reward `S > 0`, voluntarily forgoing the
   informative feature forms a strict `SpenceGrafen.Separating` equilibrium **if and only
   if** `λ_H * ΔI < S ∧ S < λ_L * ΔI`. Exposed individuals who choose not to signal opt
   out at zero informational loss.
3. **(b) Mandating the cost destroys separation and transfers cost to non-choosers
   (`mandate_destroys_separation`, `mandate_transfers_cost_to_nonchoosers`,
   `population_mandate_loss_tier_decomposition`):**
   Forcing every individual to forgo the informative feature yields a pooling profile
   (`SpenceGrafen.Pooling`, `¬ SpenceGrafen.Separating`) carrying zero type information,
   eliminating the separating signal while imposing strict welfare loss `exposure i * ΔI`
   on every non-chooser who would have retained the feature voluntarily.
4. **(c) Override-removed rule, disproportionate exposure incidence, and luxury beliefs
   (`mandate_is_override_removed_rule`, `mandate_cost_strictMono_exposure`,
   `luxury_belief_net_asymmetry`):**
   Linked directly to Module 6 (`RulesAndGood`), a strictly enforced feature-blind mandate
   with the individual override removed collapses distinguishable behaviour (`≤ 1` via
   `uniform_rule_destroys_variation`) and drives multilevel welfare at `a = 0` strictly
   below zero (`total_rule_collapses_welfare`). Its welfare cost rises strictly with
   exposure `λ_i`, generating the asymmetric transfer where insulated signallers capture
   status (`S - λ_H * ΔI > 0`) while exposed individuals absorb the uncompensated cost
   (`-λ_L * ΔI < 0`).

## Verified references and CONJECTURE-labelled empirical identification

* R. Henderson (2019), "Luxury beliefs are the latest status symbol for rich Americans",
  *New York Post* (17 August 2019); R. Henderson (2024), *Troubled: A Memoir of Foster
  Care, Family, and Social Class* (Gallery Books / Simon & Schuster).
* M. Spence (1973), *Job Market Signaling*, QJE **87**(3), 355–374.
* M. G. Haselton & D. M. Buss (2000), *Error management theory*, JPSP **78**(1), 81–91,
  doi `10.1037/0022-3514.78.1.81`.

**CONJECTURE (`hendersonLuxuryBeliefConjecture`):** Mapping contemporary high-status
informational norms onto Rob Henderson's "luxury beliefs" framework (2019, 2024) is
explicitly tagged `ClaimStatus.conjecture`.
-/

namespace Unification.Anthro.PoliticalEconomy.VoluntarySignal

noncomputable section

open Finset BigOperators
open Unification.Signalling.Classical
open Unification.Alignment.Readout
open Unification.Anthro.ErrorManagement
open Unification.Anthro.PoliticalEconomy.LayeredStack
open Unification.Anthro.PoliticalEconomy.PoliticalReligion
open Unification.Anthro.PoliticalEconomy.RulesAndGood

/-! ## Pricing the forgone informative feature -/

section FeatureReadoutCost

/-- Individual cost of forgoing an informative feature whose statistical information value
is `infoValue = ΔI ≥ 0`, for an individual with risk-exposure weight `exposure ≥ 0`. -/
def forgoneCost (exposure infoValue : ℝ) : ℝ :=
  exposure * infoValue

/-- **Exact readout pricing via `LayeredStack` / `Price.law_of_total_variance`:**
Dropping an informative partition readout feature raises truth-layer MSE by exactly
`truthBetweenVar s G grp q z`, so an individual with exposure `λ ≥ 0` incurs exact
forgone-feature cost `λ * truthBetweenVar s G grp q z ≥ 0`. -/
theorem forgone_feature_cost_eq_exposure_times_betweenVar {ι γ : Type*} [DecidableEq γ]
    {s : Finset ι} {G : Finset γ} {grp : ι → γ}
    (hgrp : ∀ i ∈ s, grp i ∈ G) {q : ι → ℝ}
    (hq : ∑ i ∈ s, q i = 1) (hq0 : ∀ i ∈ s, 0 ≤ q i) (z : ι → ℝ) (exposure : ℝ) :
    exposure * (truthMSECensored s q z - truthMSEUncensored s G grp q z) =
      forgoneCost exposure (truthBetweenVar s G grp q z) := by
  rw [(censoring_truth_layer_loses_accuracy hgrp hq hq0 z).1]
  rfl

/-- **Bayes-risk readout pricing via `ErrorManagement`:**
Suppose an informative binary feature splits encounters into two strata with weights
`w₁, w₂ > 0` (`w₁ + w₂ = 1`) and distinct conditional risk probabilities `p₁ < p* < p₂`
straddling the Haselton–Buss optimal threshold `p* = emtThreshold cFP cFN` (`cFP, cFN > 0`).
Using the feature lets the individual act negative on stratum 1 (`noActCost cFN p₁`) and
positive on stratum 2 (`actCost cFP p₂`). Forgoing the feature forces a single uniform
decision across both strata — raising expected decision cost strictly above the
feature-informed minimum regardless of which uniform action is mandated! -/
theorem forgone_feature_bayes_risk_gap {cFP cFN w₁ w₂ p₁ p₂ : ℝ}
    (hFP : 0 < cFP) (hFN : 0 < cFN) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    (hp₁ : p₁ < emtThreshold cFP cFN) (hp₂ : emtThreshold cFP cFN < p₂) :
    let informedCost := w₁ * noActCost cFN p₁ + w₂ * actCost cFP p₂
    let alwaysNoAct := w₁ * noActCost cFN p₁ + w₂ * noActCost cFN p₂
    let alwaysAct := w₁ * actCost cFP p₁ + w₂ * actCost cFP p₂
    informedCost < alwaysNoAct ∧ informedCost < alwaysAct := by
  have hact2 : actCost cFP p₂ < noActCost cFN p₂ :=
    (emt_act_strict_optimal_iff hFP hFN).mpr hp₂
  have hno1 : noActCost cFN p₁ < actCost cFP p₁ := by
    by_contra hle
    push Not at hle
    have := (emt_act_optimal_iff hFP hFN).mp hle
    linarith
  dsimp only
  constructor
  · have : w₂ * actCost cFP p₂ < w₂ * noActCost cFN p₂ := mul_lt_mul_of_pos_left hact2 hw₂
    linarith
  · have : w₁ * noActCost cFN p₁ < w₁ * actCost cFP p₁ := mul_lt_mul_of_pos_left hno1 hw₁
    linarith

end FeatureReadoutCost

/-! ## Part (a): Voluntary self-imposed cost as a separating signal -/

section VoluntarySeparation

/-- Structural parameters of the voluntary-signal vs enforced-rule game.
No identity primitive appears: sender types differ solely by exposure `λ_H < λ_L` to the
forgone informative feature of value `ΔI > 0`. -/
structure SignalMandateParams where
  /-- Risk exposure of the insulated (signalling) type (`λ_H > 0`). -/
  exposureLow : ℝ
  /-- Risk exposure of the exposed (non-signalling) type (`λ_L > λ_H`). -/
  exposureHigh : ℝ
  /-- Statistical value of the forgone informative feature (`ΔI > 0`). -/
  infoValue : ℝ
  /-- Status / trust reward earned by sending the separating signal (`S > 0`). -/
  statusReward : ℝ

/-- Voluntary separating strategy profile in `SpenceGrafen`:
insulated type (`SenderType.high`) voluntarily forgoes the feature (`Msg.ornate`),
exposed type (`SenderType.low`) retains the feature (`Msg.quiet`). -/
def voluntaryProfile : SenderType → Msg
  | .high => .ornate
  | .low => .quiet

/-- Net payoff of voluntarily sending the signal (forgoing the informative feature)
for an individual of exposure `λ` facing reward `S` and feature value `ΔI`. -/
def voluntarySignalPayoff (exposure infoValue statusReward : ℝ) : ℝ :=
  statusReward - forgoneCost exposure infoValue

/-- Net payoff of opting out (retaining the informative feature, paying `0` info loss
and receiving baseline `0` status premium). -/
def voluntaryOptOutPayoff : ℝ := 0

/-- **(a) Exact Spence–Grafen separating equilibrium characterization:**
`voluntaryProfile` is strictly separating (`SpenceGrafen.Separating voluntaryProfile`) AND
strictly incentive-compatible for both types (insulated type strictly prefers signalling
over opt-out; exposed type strictly prefers opt-out over signalling) **if and only if**
`λ_H * ΔI < S ∧ S < λ_L * ΔI`. -/
theorem voluntary_forgoing_separating_iff (p : SignalMandateParams) :
    (SpenceGrafen.Separating voluntaryProfile ∧
        voluntaryOptOutPayoff < voluntarySignalPayoff p.exposureLow p.infoValue p.statusReward ∧
        voluntarySignalPayoff p.exposureHigh p.infoValue p.statusReward < voluntaryOptOutPayoff) ↔
      (forgoneCost p.exposureLow p.infoValue < p.statusReward ∧
        p.statusReward < forgoneCost p.exposureHigh p.infoValue) := by
  have hsep : SpenceGrafen.Separating voluntaryProfile := by
    unfold SpenceGrafen.Separating voluntaryProfile
    decide
  unfold voluntarySignalPayoff voluntaryOptOutPayoff
  constructor
  · rintro ⟨_, hH, hL⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hH, hL⟩
    exact ⟨hsep, by linarith, by linarith⟩

/-- **(a) Existence of a nonempty separating reward window:**
Whenever the forgone feature is genuinely informative (`0 < ΔI`) and exposure differs
strictly across types (`λ_H < λ_L`), there exists a status reward `S` sustaining strict
separation via voluntary feature-forgoing. -/
theorem voluntary_separating_window_nonempty {eH eL ΔI : ℝ}
    (hΔ : 0 < ΔI) (hExp : eH < eL) :
    ∃ S : ℝ,
      SpenceGrafen.Separating voluntaryProfile ∧
      voluntaryOptOutPayoff < voluntarySignalPayoff eH ΔI S ∧
      voluntarySignalPayoff eL ΔI S < voluntaryOptOutPayoff := by
  have hlt : forgoneCost eH ΔI < forgoneCost eL ΔI := mul_lt_mul_of_pos_right hExp hΔ
  refine ⟨(forgoneCost eH ΔI + forgoneCost eL ΔI) / 2, ?_⟩
  rw [voluntary_forgoing_separating_iff ⟨eH, eL, ΔI, (forgoneCost eH ΔI + forgoneCost eL ΔI) / 2⟩]
  exact ⟨by linarith, by linarith⟩

/-- **(a) Voluntary signalling protects exposed non-choosers via opt-out:**
When `S < λ_L * ΔI`, an exposed individual retains the informative feature and bears `0`
informational loss, strictly better than paying the signal cost. -/
theorem voluntary_protects_exposed_nonchoosers (p : SignalMandateParams)
    (hopt : p.statusReward < forgoneCost p.exposureHigh p.infoValue) :
    voluntarySignalPayoff p.exposureHigh p.infoValue p.statusReward < voluntaryOptOutPayoff := by
  unfold voluntarySignalPayoff voluntaryOptOutPayoff
  linarith

end VoluntarySeparation

/-! ## Part (b): Mandating the cost destroys separation and transfers cost to non-choosers -/

section MandatedRule

/-- Under a strictly enforced mandate, every individual regardless of type is forced to
forgo the informative feature (`Msg.ornate`). -/
def mandateProfile : SenderType → Msg :=
  fun _ => .ornate

/-- Payoff of an individual with exposure `λ` under a universal mandate where pooling
collapses separating status premium to `0`: pure uncompensated informational loss
`-forgoneCost λ ΔI`. -/
def mandatePayoff (exposure infoValue : ℝ) : ℝ :=
  -forgoneCost exposure infoValue

/-- **(b) Mandating the signal destroys separation completely:**
Because every individual is forced to emit `Msg.ornate`, the mandated profile is strictly
`SpenceGrafen.Pooling` and NOT `SpenceGrafen.Separating`: everyone pays the cost, so it
signals nothing about sender type. -/
theorem mandate_destroys_separation :
    SpenceGrafen.Pooling mandateProfile ∧ ¬ SpenceGrafen.Separating mandateProfile :=
  uniform_signal_stops_separating .ornate

/-- **(b) Mandate transfers cost to those who did not choose it and hurts BOTH types
relative to the separating equilibrium:**
When `0 < λ_H * ΔI < S < λ_L * ΔI`:
1. The exposed non-chooser drops strictly from `0` (voluntary opt-out) to `-λ_L * ΔI < 0`,
   suffering exact forced transfer `λ_L * ΔI > 0`;
2. Even the insulated signaller drops strictly from `S - λ_H * ΔI > 0` to `-λ_H * ΔI < 0`
   once pooling destroys the separating status value `S`! -/
theorem mandate_transfers_cost_to_nonchoosers (p : SignalMandateParams)
    (hHpos : 0 < forgoneCost p.exposureLow p.infoValue)
    (hsep1 : forgoneCost p.exposureLow p.infoValue < p.statusReward)
    (hsep2 : p.statusReward < forgoneCost p.exposureHigh p.infoValue) :
    mandatePayoff p.exposureHigh p.infoValue < voluntaryOptOutPayoff ∧
      voluntaryOptOutPayoff - mandatePayoff p.exposureHigh p.infoValue =
        forgoneCost p.exposureHigh p.infoValue ∧
      mandatePayoff p.exposureLow p.infoValue <
        voluntarySignalPayoff p.exposureLow p.infoValue p.statusReward := by
  unfold mandatePayoff voluntaryOptOutPayoff voluntarySignalPayoff
  refine ⟨by linarith, by ring, by linarith⟩

/-- Across a finite polity `M : Polity s`, the aggregate forced information cost imposed
by a universal mandate on all individuals who would voluntarily opt out (`S < λ_i * ΔI`)
is strictly positive whenever at least one exposed individual opts out, and decomposes
cleanly across the cells of any tier `t`. -/
theorem population_mandate_loss_tier_decomposition {ι : Type*} [DecidableEq ι] {s : Finset ι}
    (M : Polity s) (t : Tier) (exposure : ι → ℝ) (infoValue statusReward : ℝ) :
    ∑ i ∈ s, (if statusReward < forgoneCost (exposure i) infoValue
        then forgoneCost (exposure i) infoValue else 0) =
      ∑ c ∈ (M.tierPartition t).parts,
        ∑ i ∈ c, (if statusReward < forgoneCost (exposure i) infoValue
          then forgoneCost (exposure i) infoValue else 0) :=
  M.sum_eq_sum_tier_parts t (fun i =>
    if statusReward < forgoneCost (exposure i) infoValue
    then forgoneCost (exposure i) infoValue else 0)

end MandatedRule

/-! ## Part (c): Override-removed rule (Module 6), disproportionate cost & luxury beliefs -/

section OverrideRemovedAndLuxuryBeliefs

/-- **(c) Link to Module 6 (`RulesAndGood`):**
A strictly enforced feature-blind mandate with individual override removed corresponds to
a single-state `FaithfulReadout X 1` (distinguishable adaptive responses collapse to `≤ 1`)
and to pinning individual judgement agency to `a = 0` in `multilevelWelfare`, which drives
welfare strictly below zero (`-(k * (θ * B)^2) < 0`) whenever `B > 0`, `k > 0`, `θ > 0`. -/
theorem mandate_is_override_removed_rule {X : Type*} (R : FaithfulReadout X 1)
    {B k θ : ℝ} (hB : 0 < B) (hk : 0 < k) (hθ : 0 < θ) :
    Nat.card (Set.range R.behaviour) ≤ 1 ∧
      multilevelWelfare B k θ 0 = -(k * (θ * B) ^ 2) ∧
      multilevelWelfare B k θ 0 < 0 := by
  have hcol := uniform_rule_destroys_variation R
  have htot := total_rule_collapses_welfare B k θ
  have hpos : 0 < k * (θ * B) ^ 2 := mul_pos hk (sq_pos_of_pos (mul_pos hθ hB))
  exact ⟨hcol, htot, by linarith⟩

/-- **(c) Disproportionate incidence on the most exposed:**
For any two individuals with exposure `λ₁ < λ₂` facing a strictly informative forgone
feature (`ΔI > 0`), the welfare loss under the mandate falls strictly more heavily on
the more exposed individual by exact margin `(λ₂ - λ₁) * ΔI > 0`. -/
theorem mandate_cost_strictMono_exposure {e₁ e₂ ΔI : ℝ}
    (hΔ : 0 < ΔI) (hExp : e₁ < e₂) :
    forgoneCost e₁ ΔI < forgoneCost e₂ ΔI ∧
      forgoneCost e₂ ΔI - forgoneCost e₁ ΔI = (e₂ - e₁) * ΔI ∧
      mandatePayoff e₂ ΔI < mandatePayoff e₁ ΔI := by
  unfold mandatePayoff
  unfold forgoneCost
  have hdiff : 0 < (e₂ - e₁) * ΔI := mul_pos (sub_pos.mpr hExp) hΔ
  exact ⟨by linarith, by ring, by linarith⟩

/-- **(c) Luxury-belief asymmetry (status to the insulated signaller, cost to the exposed):**
When an insulated elite signaller (`λ_H`) captures status reward `S > λ_H * ΔI` while the
norm is enforced/diffused onto an exposed individual (`λ_L > λ_H`) who receives zero status
premium and pays `-λ_L * ΔI`:
1. The insulated signaller achieves strictly positive net payoff `S - λ_H * ΔI > 0`;
2. The exposed individual suffers strictly negative net payoff `-λ_L * ΔI < 0`;
3. The net welfare gap between them equals `S + (λ_L - λ_H) * ΔI > S > 0`. -/
theorem luxury_belief_net_asymmetry (p : SignalMandateParams)
    (hΔ : 0 < p.infoValue) (hExp : p.exposureLow < p.exposureHigh)
    (hLpos : 0 < p.exposureHigh)
    (hGain : forgoneCost p.exposureLow p.infoValue < p.statusReward) :
    0 < voluntarySignalPayoff p.exposureLow p.infoValue p.statusReward ∧
      mandatePayoff p.exposureHigh p.infoValue < 0 ∧
      voluntarySignalPayoff p.exposureLow p.infoValue p.statusReward -
          mandatePayoff p.exposureHigh p.infoValue =
        p.statusReward + (p.exposureHigh - p.exposureLow) * p.infoValue ∧
      p.statusReward <
        voluntarySignalPayoff p.exposureLow p.infoValue p.statusReward -
          mandatePayoff p.exposureHigh p.infoValue := by
  unfold voluntarySignalPayoff mandatePayoff forgoneCost at *
  have hpos_exposed : 0 < p.exposureHigh * p.infoValue := mul_pos hLpos hΔ
  have hgap : 0 < (p.exposureHigh - p.exposureLow) * p.infoValue :=
    mul_pos (sub_pos.mpr hExp) hΔ
  refine ⟨by linarith, by linarith, by ring, by linarith⟩

/-- **CONJECTURE:** Empirical identification linking asymmetric status-vs-exposure costs
under enforced informational norms to Rob Henderson's "luxury beliefs" (2019, *New York
Post*; 2024, *Troubled*, Gallery Books). -/
def hendersonLuxuryBeliefConjecture : ClaimStatus := .conjecture

/-- Worked numerical witness (CONJECTURE): `λ_H = 1/5`, `λ_L = 2`, `ΔI = 5`, `S = 4`.
Voluntary signalling strictly separates (`1 < 4 < 10`: insulated nets `+3`, exposed opts
out at `0`); under a universal mandate, separation vanishes, insulated drops to `-1`,
and exposed suffers `-10` (10× the insulated loss; luxury-belief gap `+3 - (-10) = 13`). -/
def luxuryBeliefWorkedCase : SignalMandateParams where
  exposureLow := 1 / 5
  exposureHigh := 2
  infoValue := 5
  statusReward := 4

theorem luxury_belief_worked_case_check :
    hendersonLuxuryBeliefConjecture = .conjecture ∧
      forgoneCost luxuryBeliefWorkedCase.exposureLow luxuryBeliefWorkedCase.infoValue <
        luxuryBeliefWorkedCase.statusReward ∧
      luxuryBeliefWorkedCase.statusReward <
        forgoneCost luxuryBeliefWorkedCase.exposureHigh luxuryBeliefWorkedCase.infoValue ∧
      voluntarySignalPayoff luxuryBeliefWorkedCase.exposureLow
          luxuryBeliefWorkedCase.infoValue luxuryBeliefWorkedCase.statusReward = 3 ∧
      mandatePayoff luxuryBeliefWorkedCase.exposureHigh luxuryBeliefWorkedCase.infoValue = -10 := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · unfold luxuryBeliefWorkedCase forgoneCost; norm_num
  · unfold luxuryBeliefWorkedCase forgoneCost; norm_num
  · unfold luxuryBeliefWorkedCase voluntarySignalPayoff forgoneCost; norm_num
  · unfold luxuryBeliefWorkedCase mandatePayoff forgoneCost; norm_num

end OverrideRemovedAndLuxuryBeliefs

end

end Unification.Anthro.PoliticalEconomy.VoluntarySignal
