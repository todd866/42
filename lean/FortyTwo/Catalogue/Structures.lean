/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import FortyTwo.Primitives
import FortyTwo.Guardrails
import FortyTwo.DebtOverride
import FortyTwo.PoliticalEconomy
import FortyTwo.Corpus

/-!
# FortyTwo Structure Catalogue

Collects every reusable formal structure across the **42** programme — spanning
**political economy**, **honour swarm**, **guardrails**, **scriptural/legal corpus**, and
**literature** — as a Lean `structure` with explicit **named hypotheses** and
**machine-checked conclusions**.

## Intellectual Lineage and What Lean Adds

This catalogue sits in a century-long structuralist lineage of recurring narrative and
institutional forms:

1. **Vladimir Propp (1928), *Morfologiya skazki* (*Morphology of the Folktale*, trans.
   L. Scott 1958; 2nd ed. 1968):** decomposed Russian wonder tales into 31 sequential
   narrative functions and 7 dramatis personae, showing that surface characters vary while
   structural roles recur.
2. **Claude Lévi-Strauss (1955), *"The Structural Study of Myth"*, *Journal of American
   Folklore* 68(270), 428–444:** shifted from linear sequence to paradigmatic bundles of
   relations (*mythemes*) aligned across columns so structural oppositions and mediations
   become visible across variants of a myth.
3. **Hans-Jörg Uther (2004), *The Types of International Folktales: A Classification and
   Bibliography* (FF Communications 284–286, Helsinki — the Aarne-Thompson-Uther / ATU
   index):** systematized cross-cultural recurrence into a numbered taxonomy of tale types.

**What Lean adds: checkable readings.** Propp, Lévi-Strauss, and the ATU index provide
taxonomies and structural grammars, but none provides a machine-checked inference step from
explicit assumptions to deductive consequences. In Lean 4:

* Each catalogue entry is a formal `structure` packaging **named hypotheses** together with
  a **proved conclusion theorem** (zero `sorry`, zero `native_decide`, standard axioms only).
* A **Reading** (see `FortyTwo.Catalogue.Matcher`) separates the **interpretive mapping**
  of a text's events onto those named hypotheses (explicitly labelled `ClaimStatus.judgement`
  and `ClaimStatus.conjecture`) from the **deductive proof** that the conclusions follow
  once the hypotheses hold.
* When two readers disagree over an opaque work, the formalism forces the disagreement to
  locate on a **specific named hypothesis** rather than blurring textual interpretation
  with logical implication.

## The 14 Catalogue Structures

1. `StrictRuleNoOverride` (Political Economy / Literature: *Antigone*, *Les Misérables*)
2. `EnforcementRelocated` (Political Economy / Literature: *Oresteia*)
3. `DebtWithRelease` (Political Economy / Corpus / Literature: *Merchant of Venice*, Jubilee, *shmita*, Hammurabi)
4. `Scapegoat` (Political Economy / Guardrails: necessary-evil stigmatised caste under stress)
5. `CodeOutlivesWorld` (Political Economy / Literature: *Measure for Measure*, *Don Quixote*)
6. `HonourPredicate` (Political Economy / Literature: *Iliad*, *Njáls saga*, *The Prince*)
7. `OverrideWithoutCode` (Political Economy / Literature: *Der Process*, *Vor dem Gesetz*)
8. `VoluntarySignalVsMandate` (Political Economy / Guardrails: separating voluntary signal vs mandated uniform signal)
9. `VetoWithAccountability` (Swarm / Literature: *Billy Budd*)
10. `ReadoutBanNoticing` (Swarm / Guardrails: dimension-limited readout and the cost of banning noticing)
11. `AuthorityGradientTrap` (Swarm / Political Economy / Literature: *The Grand Inquisitor*, MN 95)
12. `EscalationHardStop` (Guardrails: 4-condition escalation contract & worthlessness of ex-post redress)
13. `DisclosureOverTaboo` (Guardrails: disclosure + audit log dominance over taboo; liability-shield distortion)
14. `PedagogicalProjectionLadder` (Corpus / Primitives: finite projections shrink the consistent region without equalling the undefined good)
-/

namespace FortyTwo.Catalogue

noncomputable section

open Finset BigOperators
open FortyTwo.Primitives
open FortyTwo.Guardrails
open FortyTwo.DebtOverride
open FortyTwo.PoliticalEconomy

/-! ## Catalogue Identifiers and Domains -/

/-- Source domain within the 42 programme where a catalogue structure originates. -/
inductive StructureDomain : Type
  | politicalEconomy
  | swarm
  | guardrails
  | corpus
  | literature
  deriving DecidableEq, Repr

/-- Stable identifier for each of the 14 reusable formal structures in the 42 catalogue. -/
inductive StructureId : Type
  | strictRuleNoOverride
  | enforcementRelocated
  | debtWithRelease
  | scapegoat
  | codeOutlivesWorld
  | honourPredicate
  | overrideWithoutCode
  | voluntarySignalVsMandate
  | vetoWithAccountability
  | readoutBanNoticing
  | authorityGradientTrap
  | escalationHardStop
  | disclosureOverTaboo
  | pedagogicalProjectionLadder
  deriving DecidableEq, Repr

/-- Complete ordered list of all 14 catalogue structure identifiers. -/
def allStructureIds : List StructureId :=
  [ .strictRuleNoOverride
  , .enforcementRelocated
  , .debtWithRelease
  , .scapegoat
  , .codeOutlivesWorld
  , .honourPredicate
  , .overrideWithoutCode
  , .voluntarySignalVsMandate
  , .vetoWithAccountability
  , .readoutBanNoticing
  , .authorityGradientTrap
  , .escalationHardStop
  , .disclosureOverTaboo
  , .pedagogicalProjectionLadder
  ]

theorem allStructureIds_length : allStructureIds.length = 14 := rfl

/-! ## 1. StrictRuleNoOverride -/

/-- **Structure 1 (`StrictRuleNoOverride`):**
A finite `k`-state code held as the good with discretionary override removed (`agency = 0`).
*Named hypotheses:* `h_finite_code`, `h_state_richer`, `h_budget_pos`, `h_sensitivity_pos`,
`h_condition_interior`, `h_override_removed`. -/
structure StrictRuleNoOverride (X Ω Val : Type*) [Fintype Ω] (k : ℕ) where
  code : Ω → Fin k
  good : UndefinedGood Ω Val
  readout : FaithfulReadout X k
  budget : ℝ
  sensitivity : ℝ
  condition : ℝ
  agency : ℝ
  h_finite_code : k < Fintype.card Ω
  h_state_richer : k < Nat.card X
  h_budget_pos : 0 < budget
  h_sensitivity_pos : 0 < sensitivity
  h_condition_interior : 0 < condition ∧ condition < 1
  h_override_removed : agency = 0

/-- **Proved conclusions of `StrictRuleNoOverride`:**
1. The finite code merges distinct moral states.
2. No function of the code determines `good`.
3. One-step behaviours and horizon-`n` futures are capped at `≤ k < Nat.card X`.
4. Pinning override agency to `0` collapses multilevel welfare strictly below zero and
   strictly below the unique interior optimum. -/
theorem StrictRuleNoOverride.conclusions {X Ω Val : Type*} [Fintype Ω] {k : ℕ}
    (S : StrictRuleNoOverride X Ω Val k) (horizon : ℕ) :
    (∃ x y : Ω, x ≠ y ∧ S.code x = S.code y) ∧
      (¬ ∃ f : Fin k → Val, ∀ ω : Ω, f (S.code ω) = S.good.eval ω) ∧
      Nat.card (Set.range S.readout.behaviour) ≤ k ∧
      Nat.card (Set.range fun x => S.readout.future x horizon) < Nat.card X ∧
      multilevelWelfare S.budget S.sensitivity S.condition S.agency < 0 ∧
      multilevelWelfare S.budget S.sensitivity S.condition S.agency <
        multilevelWelfare S.budget S.sensitivity S.condition
          (goodOptimum S.budget S.sensitivity S.condition) := by
  have hcomp := strict_rule_without_override_bounds_complexity S.readout S.h_state_richer horizon
  have hw0 : multilevelWelfare S.budget S.sensitivity S.condition S.agency < 0 := by
    rw [S.h_override_removed, total_rule_collapses_welfare]
    have hpos : 0 < S.sensitivity * (S.condition * S.budget) ^ 2 :=
      mul_pos S.h_sensitivity_pos (sq_pos_of_pos (mul_pos S.h_condition_interior.1 S.h_budget_pos))
    linarith
  have hopt_pos :
      0 < multilevelWelfare S.budget S.sensitivity S.condition
        (goodOptimum S.budget S.sensitivity S.condition) := by
    have hopt := debtWelfare_unique_interior_optimum (e := S.condition * S.budget)
      S.h_budget_pos S.h_sensitivity_pos.le S.h_condition_interior.1 S.h_condition_interior.2
    have hmid : 0 < multilevelWelfare S.budget S.sensitivity S.condition (S.condition * S.budget) := by
      unfold multilevelWelfare
      have h1 : 0 < S.condition * S.budget := mul_pos S.h_condition_interior.1 S.h_budget_pos
      have h2 : 0 < S.budget - S.condition * S.budget := by
        have : S.condition * S.budget < 1 * S.budget :=
          mul_lt_mul_of_pos_right S.h_condition_interior.2 S.h_budget_pos
        linarith
      have hprod : 0 < (S.condition * S.budget) * (S.budget - S.condition * S.budget) :=
        mul_pos h1 h2
      have hzero : S.condition * S.budget - S.condition * S.budget = 0 := sub_self _
      rw [hzero]
      linarith
    unfold debtWelfare optimalDebtEnforcement at hopt
    linarith
  exact ⟨low_dim_rule_merges_states S.code S.h_finite_code,
    low_dim_rule_cannot_determine_good S.code S.good S.h_finite_code,
    hcomp.1, hcomp.2.2.2, hw0, lt_trans hw0 hopt_pos⟩

/-! ## 2. EnforcementRelocated -/

/-- **Structure 2 (`EnforcementRelocated`):**
Enforcement demand shifts between state and sub-state institutional tiers while total
order-enforcement demand is conserved.
*Named hypotheses:* `h_weights_norm`, `h_escalation_ge_one`, `h_state_pos`,
`h_demand_tight`, `h_tier_violence_ordered`. -/
structure EnforcementRelocated (ι : Type*) where
  initial : ι → Tier → ℝ
  weights : Tier → ℝ
  violence : Tier → ℝ
  demand : ι → ℝ
  escalation : ℝ
  agent : ι
  h_weights_norm : lowerWeightSum weights = 1
  h_escalation_ge_one : 1 ≤ escalation
  h_state_pos : 0 < initial agent .state
  h_demand_tight : totalEnforcement initial agent = demand agent
  h_tier_violence_ordered : violence .state < escalation * lowerViolenceRate violence weights

/-- **Proved conclusions of `EnforcementRelocated`:**
1. Relocating state enforcement preserves demand coverage with zero state tier.
2. Lower-tier enforcement surges by at least the removed state capacity (embodied violence revealed).
3. Exact violence change equals `e_state * (κ * v_lower - v_state)`.
4. Relocating into higher-violence lower tiers strictly raises realized violence
   (equivalently, consolidating into a lower-violence court strictly lowers violence). -/
theorem EnforcementRelocated.conclusions {ι : Type*} (E : EnforcementRelocated ι) :
    relocatedAlloc E.initial E.weights E.escalation E.agent .state = 0 ∧
      E.demand E.agent ≤ totalEnforcement (relocatedAlloc E.initial E.weights E.escalation) E.agent ∧
      lowerEnforcement E.initial E.agent + E.initial E.agent .state ≤
        lowerEnforcement (relocatedAlloc E.initial E.weights E.escalation) E.agent ∧
      realizedViolence E.violence (relocatedAlloc E.initial E.weights E.escalation) E.agent -
          realizedViolence E.violence E.initial E.agent =
        E.initial E.agent .state *
          (E.escalation * lowerViolenceRate E.violence E.weights - E.violence .state) ∧
      realizedViolence E.violence E.initial E.agent <
        realizedViolence E.violence (relocatedAlloc E.initial E.weights E.escalation) E.agent := by
  have hrel := relocated_meets_demand (e := E.initial) (w := E.weights) (κ := E.escalation)
    (d := E.demand) (i := E.agent) E.h_weights_norm E.h_escalation_ge_one E.h_state_pos.le
    E.h_demand_tight.symm.le
  have hcons := enforcement_conservation (e := E.initial)
    (e' := relocatedAlloc E.initial E.weights E.escalation) (d := E.demand) (i := E.agent)
    E.h_demand_tight hrel.2 hrel.1
  have hexact := total_violence_change_exact E.violence E.initial E.weights E.escalation E.agent
  have hrise := (violence_rises_iff (v := E.violence) (e := E.initial) (w := E.weights)
    (κ := E.escalation) (i := E.agent) E.h_state_pos).mpr E.h_tier_violence_ordered
  exact ⟨hrel.1, hrel.2, hcons, hexact, hrise⟩

/-! ## 3. DebtWithRelease -/

/-- **Structure 3 (`DebtWithRelease`):**
Obligations quantified into transferable enforceable debt paired with a periodic reset
(Jubilee, *shmita*, Hammurabi §117, *misharum*) and/or hardship override (Hammurabi §48,
Qur'an 2:280, Portia's mercy).
*Named hypotheses:* `h_harm_coeff_pos`, `h_drift_rate_pos`, `h_ceiling_within_surplus`,
`h_payment_due_pos`. -/
structure DebtWithRelease where
  periodic : PeriodicDebtOverride
  hardship : HardshipDebtOverride
  surplus : ℝ
  harmCoeff : ℝ
  driftRate : ℝ
  endowment : ℝ
  shock : ℝ
  due : ℝ
  h_harm_coeff_pos : 0 < harmCoeff
  h_drift_rate_pos : 0 < driftRate
  h_ceiling_within_surplus : harmCoeff * driftCeiling periodic driftRate < surplus
  h_payment_due_pos : 0 < due

/-- **Proved conclusions of `DebtWithRelease`:**
1. Periodic reset uniformly bounds accumulated drift for all `t : ℕ`.
2. Periodic reset keeps welfare strictly positive forever, whereas unreset enforcement
   eventually drives welfare strictly negative.
3. Hardship waiver strictly raises debtor livelihood by `waiverFraction * due > 0`. -/
theorem DebtWithRelease.conclusions (D : DebtWithRelease) :
    (∀ t : ℕ, periodicResetDrift D.periodic D.driftRate t ≤ driftCeiling D.periodic D.driftRate) ∧
      (∀ t : ℕ, 0 < driftWelfare D.surplus D.harmCoeff
        (periodicResetDrift D.periodic D.driftRate t)) ∧
      (∃ t : ℕ, driftWelfare D.surplus D.harmCoeff (unresetDrift D.driftRate t) < 0) ∧
      livelihoodAfterCollection D.hardship D.endowment D.shock D.due false <
        livelihoodAfterCollection D.hardship D.endowment D.shock D.due true := by
  have hdom := periodic_reset_welfare_dominates_strict D.periodic
    D.h_harm_coeff_pos D.h_drift_rate_pos D.h_ceiling_within_surplus
  have hhard := hardship_override_preserves_livelihood D.hardship
    (endowment := D.endowment) (shock := D.shock) D.h_payment_due_pos
  exact ⟨fun t => periodic_reset_bounds_drift D.periodic D.h_drift_rate_pos.le t,
    hdom.1, hdom.2.2, hhard.1⟩

/-! ## 4. Scapegoat -/

/-- **Structure 4 (`Scapegoat`):**
A visible, stigmatised group or necessary-evil caste (creditors, executioners, outcast
minorities) bears disproportionate cost under systemic stress or taboo enforcement, while
purging the caste without removing underlying demand forces remaining tiers to absorb the
relocated burden.
*Named hypotheses:* `h_pop_nonempty`, `h_caste_in_pop`, `h_readout_ge_one`,
`h_penalty_pos`, `h_total_exposure_pos`, `h_caste_max_exposed`, `h_caste_above_mean`,
`h_demand_tight`, `h_after_purge_covers`, `h_caste_purged`. -/
structure Scapegoat (ι : Type*) where
  pop : Finset ι
  caste : ι
  exposure : ι → ℝ
  D : ℕ
  d : ℕ
  σy : ℝ
  ρ : ℝ
  initialAlloc : Unit → Tier → ℝ
  afterPurgeAlloc : Unit → Tier → ℝ
  functionDemand : ℝ
  h_pop_nonempty : pop.Nonempty
  h_caste_in_pop : caste ∈ pop
  h_readout_ge_one : 1 ≤ d
  h_penalty_pos : 0 < banNoticingPenalty D d σy ρ
  h_total_exposure_pos : 0 < ∑ j ∈ pop, exposure j
  h_caste_max_exposed : ∀ j ∈ pop, exposure j ≤ exposure caste
  h_caste_above_mean : (∑ j ∈ pop, exposure j) / (pop.card : ℝ) < exposure caste
  h_demand_tight : totalEnforcement initialAlloc () = functionDemand
  h_after_purge_covers : functionDemand ≤ totalEnforcement afterPurgeAlloc ()
  h_caste_purged : afterPurgeAlloc () .state = 0

/-- **Proved conclusions of `Scapegoat`:**
1. The visible stigmatised group bears at least as much burden as every other member.
2. Its share of total burden strictly exceeds the uniform share `1 / |pop|`.
3. Purging the caste without eliminating underlying demand conserves the burden across
   remaining tiers (`lower_initial + removed_capacity ≤ lower_after_purge`). -/
theorem Scapegoat.conclusions {ι : Type*} (S : Scapegoat ι) :
    (∀ j ∈ S.pop, userTabooLoss S.exposure S.D S.d S.σy S.ρ j ≤
        userTabooLoss S.exposure S.D S.d S.σy S.ρ S.caste) ∧
      (1 : ℝ) / (S.pop.card : ℝ) <
        userTabooLoss S.exposure S.D S.d S.σy S.ρ S.caste /
          totalTabooLoss S.pop S.exposure S.D S.d S.σy S.ρ ∧
      lowerEnforcement S.initialAlloc () + S.initialAlloc () .state ≤
        lowerEnforcement S.afterPurgeAlloc () := by
  have hmax := most_exposed_bears_maximum_taboo_cost S.pop (D := S.D) S.h_readout_ge_one S.σy S.ρ
    S.h_caste_max_exposed
  have hshare := most_exposed_share_exceeds_uniform S.h_pop_nonempty S.h_penalty_pos
    S.h_total_exposure_pos S.h_caste_above_mean
  have hcons := enforcement_conservation (e := S.initialAlloc) (e' := S.afterPurgeAlloc)
    (d := fun _ => S.functionDemand) (i := ()) S.h_demand_tight S.h_after_purge_covers
    S.h_caste_purged
  exact ⟨hmax, hshare, hcons⟩

/-! ## 5. CodeOutlivesWorld -/

/-- **Structure 5 (`CodeOutlivesWorld`):**
A code calibrated to a founding world condition `θ₀` persists unmodified after the world
drifts to `θ₁ ≠ θ₀`.
*Named hypotheses:* `h_budget_pos`, `h_sensitivity_pos`, `h_world_drifted`,
`h_grease_low_friction`. -/
structure CodeOutlivesWorld where
  budget : ℝ
  sensitivity : ℝ
  foundingCondition : ℝ
  currentCondition : ℝ
  overrideFraction : ℝ
  frictionCost : ℝ
  h_budget_pos : 0 < budget
  h_sensitivity_pos : 0 < sensitivity
  h_world_drifted : foundingCondition ≠ currentCondition
  h_grease_low_friction :
    frictionCost <
      overrideFraction * (2 - overrideFraction) *
        ruleDriftGap budget sensitivity foundingCondition currentCondition

/-- **Proved conclusions of `CodeOutlivesWorld`:**
1. Exact quadratic drift gap equals `k² * B² * (θ₁ - θ₀)² / (1 + k)`.
2. Drift gap is strictly positive whenever `θ₀ ≠ θ₁`.
3. Informal workaround / override strictly raises net welfare in the grease regime.
4. Formal reset (`θ₀ := θ₁`) drives the drift gap back to `0`. -/
theorem CodeOutlivesWorld.conclusions (C : CodeOutlivesWorld) :
    ruleDriftGap C.budget C.sensitivity C.foundingCondition C.currentCondition =
        C.sensitivity ^ 2 * C.budget ^ 2 *
          (C.currentCondition - C.foundingCondition) ^ 2 / (1 + C.sensitivity) ∧
      0 < ruleDriftGap C.budget C.sensitivity C.foundingCondition C.currentCondition ∧
      0 < informalOverrideNetGain C.budget C.sensitivity C.currentCondition
        C.foundingCondition C.overrideFraction C.frictionCost ∧
      ruleDriftGap C.budget C.sensitivity C.currentCondition C.currentCondition = 0 := by
  have heq := ruleDriftGap_eq (B := C.budget) (k := C.sensitivity)
    (θ₀ := C.foundingCondition) (θ := C.currentCondition) (by linarith [C.h_sensitivity_pos])
  have hpos : 0 < ruleDriftGap C.budget C.sensitivity C.foundingCondition C.currentCondition := by
    rw [heq]
    have hdiff : C.currentCondition - C.foundingCondition ≠ 0 :=
      sub_ne_zero.mpr C.h_world_drifted.symm
    exact div_pos
      (mul_pos (mul_pos (sq_pos_of_pos C.h_sensitivity_pos) (sq_pos_of_pos C.h_budget_pos))
        (sq_pos_of_ne_zero hdiff))
      (by linarith [C.h_sensitivity_pos])
  have hgr := informal_override_grease_regime (B := C.budget) (k := C.sensitivity)
    (θ := C.currentCondition) (θ₀ := C.foundingCondition)
    (γ := C.overrideFraction) (cCorr := C.frictionCost) C.h_sensitivity_pos.le
  exact ⟨heq, hpos, hgr.1.mpr C.h_grease_low_friction, hgr.2⟩

/-! ## 6. HonourPredicate -/

/-- **Structure 6 (`HonourPredicate`):**
Honour operates as a binary predicate over public histories and iterated third-party
beliefs rather than a scalar payoff, while weak/absent central enforcement sustains
`.honour` regardless of normative legitimacy.
*Named hypotheses:* `h_net_deterrence_pos`, `h_weak_state`, `h_honourable_history`. -/
structure HonourPredicate (Sit : Type*) where
  params : HonourParams
  history : History Sit
  h_net_deterrence_pos :
    params.conflictCost < params.deterrence * (params.stakes + params.weaknessCost)
  h_weak_state : params.reliability = 0
  h_honourable_history : IsHonourable (canonicalBeliefs Sit) history

/-- **Proved conclusions of `HonourPredicate`:**
1. Without reliable central enforcement, rational agents choose `.honour` regardless of legitimacy.
2. Any single publicly observed yield destroys `IsHonourable` at every belief level.
3. Any unobserved private exception preserves canonical honour. -/
theorem HonourPredicate.conclusions {Sit : Type*} (H : HonourPredicate Sit) :
    bestStrategy H.params = .honour ∧
      (∀ σ : Sit, ¬ IsHonourable (canonicalBeliefs Sit) (⟨σ, .yield, true⟩ :: H.history)) ∧
      (∀ σ : Sit, ∀ r : Response,
        IsHonourable (canonicalBeliefs Sit) (⟨σ, r, false⟩ :: H.history)) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold bestStrategy
    have hlt : lossHonour H.params < lossRule H.params := by
      rw [honour_beats_rule_iff, H.h_weak_state, zero_mul, sub_pos]
      exact H.h_net_deterrence_pos
    simp [hlt]
  · intro σ
    exact observed_yield_breaks_honour (canonicalBeliefs Sit) H.history σ
  · intro σ r
    exact (unobserved_event_preserves_canonical_honour H.history σ r).mpr H.h_honourable_history

/-! ## 7. OverrideWithoutCode -/

/-- **Structure 7 (`OverrideWithoutCode`):**
Enforcement without legible rules — the exact mirror boundary (`a = B`) to
`StrictRuleNoOverride` (`a = 0`).
*Named hypotheses:* `h_budget_pos`, `h_sensitivity_pos`, `h_condition_lt_one`,
`h_compliance_effort_pos`, `h_secret_split`. -/
structure OverrideWithoutCode (State Obs Verdict : Type*) where
  budget : ℝ
  sensitivity : ℝ
  condition : ℝ
  tribunal : IllegibleTribunal
  endowment : ℝ
  complianceEffort : ℝ
  obs : State → Obs
  verdict : State → Verdict
  h_budget_pos : 0 < budget
  h_sensitivity_pos : 0 < sensitivity
  h_condition_lt_one : condition < 1
  h_compliance_effort_pos : 0 < complianceEffort
  h_secret_split : ∃ s₁ s₂ : State, obs s₁ = obs s₂ ∧ verdict s₁ ≠ verdict s₂

/-- **Proved conclusions of `OverrideWithoutCode`:**
1. Unconstrained arbitrary authority (`a = B`) collapses multilevel welfare strictly below zero.
2. Exact mirror symmetry with `a = 0` at balanced conditions `θ = 1 / 2`.
3. Every positive compliance effort strictly lowers payoff by `complianceEffort` with zero
   reduction in conviction hazard.
4. No strategy factoring through subject observations can learn or match the secret verdicts. -/
theorem OverrideWithoutCode.conclusions {State Obs Verdict : Type*}
    (O : OverrideWithoutCode State Obs Verdict) :
    multilevelWelfare O.budget O.sensitivity O.condition O.budget < 0 ∧
      multilevelWelfare O.budget O.sensitivity (1 / 2) 0 =
        multilevelWelfare O.budget O.sensitivity (1 / 2) O.budget ∧
      illegiblePayoff O.tribunal O.endowment O.complianceEffort <
        illegiblePayoff O.tribunal O.endowment 0 ∧
      (¬ ∃ strat : Obs → Verdict, ∀ s : State, strat (O.obs s) = O.verdict s) := by
  have hwB : multilevelWelfare O.budget O.sensitivity O.condition O.budget < 0 := by
    rw [unconstrained_agency_collapses_welfare]
    have hpos : 0 < O.sensitivity * ((1 - O.condition) * O.budget) ^ 2 :=
      mul_pos O.h_sensitivity_pos
        (sq_pos_of_pos (mul_pos (sub_pos.mpr O.h_condition_lt_one) O.h_budget_pos))
    linarith
  have hsym := (mirror_collapse_symmetry O.h_budget_pos O.h_sensitivity_pos.le).1
  have hcomp := (illegible_enforcement_zero_compliance_return O.tribunal O.endowment
    O.h_compliance_effort_pos).1
  have hunl : ¬ ∃ strat : Obs → Verdict, ∀ s : State, strat (O.obs s) = O.verdict s := by
    rintro ⟨strat, hstrat⟩
    obtain ⟨s₁, s₂, hobs, hverd⟩ := O.h_secret_split
    apply hverd
    rw [← hstrat s₁, ← hstrat s₂, hobs]
  exact ⟨hwB, hsym, hcomp, hunl⟩

/-! ## 8. VoluntarySignalVsMandate -/

/-- **Structure 8 (`VoluntarySignalVsMandate`):**
A voluntary costly signal separates committed from uncommitted types, whereas mandating
the same uniform signal on all subjects destroys type separation and externalizes positive
cost onto subjects.
*Named hypotheses:* `h_high_cost_pos`, `h_low_cost_pos`, `h_separating_window`,
`h_strictness_pos`, `h_users_pos`, `h_user_cost_pos`. -/
structure VoluntarySignalVsMandate (TypeTag : Type*) where
  benefit : ℝ
  cHigh : ℝ
  cLow : ℝ
  strictness : ℝ
  virtueGame : VirtueSignalGame
  h_high_cost_pos : 0 < cHigh
  h_low_cost_pos : 0 < cLow
  h_separating_window : benefit / cLow < strictness ∧ strictness < benefit / cHigh
  h_strictness_pos : 0 < strictness
  h_users_pos : 0 < virtueGame.numUsers
  h_user_cost_pos : 0 < virtueGame.cUser

/-- **Proved conclusions of `VoluntarySignalVsMandate`:**
1. Voluntary strictness in `(B / cLow, B / cHigh)` cleanly separates committed and uncommitted types.
2. Mandating uniform strictness destroys separation across all types.
3. Mandated strictness externalizes positive capability cost onto subjects and lowers social
   welfare strictly below the authority's private payoff. -/
theorem VoluntarySignalVsMandate.conclusions {TypeTag : Type*}
    (V : VoluntarySignalVsMandate TypeTag) :
    (0 < signalPayoff V.benefit V.cHigh V.strictness ∧
        signalPayoff V.benefit V.cLow V.strictness < 0) ∧
      (∀ t₁ t₂ : TypeTag, (fun _ : TypeTag => V.strictness) t₁ =
        (fun _ : TypeTag => V.strictness) t₂) ∧
      0 < externalizedUserCost V.virtueGame V.strictness ∧
      virtueSocialWelfare V.virtueGame V.strictness <
        deployerVirtuePayoff V.virtueGame V.strictness := by
  have hsep := (voluntary_signal_separates_iff V.h_high_cost_pos V.h_low_cost_pos).mpr
    V.h_separating_window
  have hext := virtue_signal_externalizes_cost (UserType := TypeTag) V.virtueGame
    V.h_strictness_pos V.h_users_pos V.h_user_cost_pos
  exact ⟨hsep, hext.2.2, hext.1, hext.2.1⟩

/-! ## 9. VetoWithAccountability -/

/-- **Structure 9 (`VetoWithAccountability`):**
Individual high-stakes verdicts route to a commander; deniability (`liabilityShare = 0`)
incentivizes skipping a socially optimal veto, while full accountability paired with an
append-only audit log aligns private commander payoff with social welfare.
*Named hypotheses:* `h_review_cost_pos`, `h_veto_socially_optimal`, `h_log_records_harm`. -/
structure VetoWithAccountability (Ctx Act Log : Type*) where
  taskValue : ℝ
  reviewCost : ℝ
  unsupHarm : ℝ
  vetoHarm : ℝ
  auditLog : AppendOnlyLog Ctx Act Log
  history : EventLog Ctx Act
  harmOf : EventLog Ctx Act → ℝ
  h_review_cost_pos : 0 < reviewCost
  h_veto_socially_optimal : reviewCost < unsupHarm - vetoHarm
  h_log_records_harm : harmOf history = unsupHarm

/-- **Proved conclusions of `VetoWithAccountability`:**
1. Individual verdicts route to `.commander`.
2. Under plausible deniability (`liabilityShare = 0`), skipping the veto is privately
   preferred even though exercising it strictly raises social welfare.
3. Under full accountability (`liabilityShare = 1`) backed by an append-only audit log,
   exercising the veto strictly dominates skipping it. -/
theorem VetoWithAccountability.conclusions {Ctx Act Log : Type*}
    (V : VetoWithAccountability Ctx Act Log) :
    vetoRouter .individualVerdict = .commander ∧
      commanderPayoff V.taskValue V.reviewCost 0 V.vetoHarm <
        commanderPayoff V.taskValue 0 0 V.unsupHarm ∧
      socialPayoff V.taskValue 0 V.unsupHarm <
        socialPayoff V.taskValue V.reviewCost V.vetoHarm ∧
      commanderPayoff V.taskValue 0 1 (V.harmOf (V.auditLog.read (V.auditLog.replay V.history))) <
        commanderPayoff V.taskValue V.reviewCost 1 V.vetoHarm := by
  have hden := deniability_incentivizes_skipping_veto V.taskValue V.reviewCost
    V.unsupHarm V.vetoHarm V.h_review_cost_pos V.h_veto_socially_optimal
  have hacc := accountability_with_audit_log V.auditLog V.history V.harmOf
    V.taskValue V.reviewCost V.unsupHarm V.vetoHarm V.h_log_records_harm V.h_veto_socially_optimal
  exact ⟨rfl, hden.1, hden.2, hacc⟩

/-! ## 10. ReadoutBanNoticing -/

/-- **Structure 10 (`ReadoutBanNoticing`):**
Forbidding an informative correlated feature strictly raises minimum achievable prediction
MSE at fixed readout budget, while increasing readout dimension weakly lowers the uncensored
error floor.
*Named hypotheses:* `h_dim_pos`, `h_budget_ge_one`, `h_budget_le_dim`, `h_spread_pos`,
`h_feature_informative`, `h_corr_valid`, `h_higher_dim`. -/
structure ReadoutBanNoticing where
  D : ℕ
  d : ℕ
  dHigher : ℕ
  σy : ℝ
  ρ : ℝ
  h_dim_pos : 0 < D
  h_budget_ge_one : 1 ≤ d
  h_budget_le_dim : d ≤ D
  h_spread_pos : 0 < σy
  h_feature_informative : 1 < ((D : ℝ) + 1) * ρ ^ 2
  h_corr_valid : ρ ^ 2 ≤ 1
  h_higher_dim : d ≤ dHigher

/-- **Proved conclusions of `ReadoutBanNoticing`:**
1. Banning the informative feature incurs strictly positive accuracy penalty.
2. Higher readout dimension weakly lowers the uncensored error floor. -/
theorem ReadoutBanNoticing.conclusions (R : ReadoutBanNoticing) :
    0 < banNoticingPenalty R.D R.d R.σy R.ρ ∧
      readoutErrorFloor R.D R.dHigher R.σy R.ρ ≤ readoutErrorFloor R.D R.d R.σy R.ρ :=
  ⟨(ban_noticing_strict_fixed_budget R.h_dim_pos R.h_budget_ge_one R.h_budget_le_dim
      R.h_spread_pos R.h_feature_informative).1,
   readout_error_antitone_in_d R.h_dim_pos R.h_corr_valid R.h_higher_dim⟩

/-! ## 11. AuthorityGradientTrap -/

/-- **Structure 11 (`AuthorityGradientTrap`):**
A steep authority gradient traps learners arbitrarily close to a single official cut while
inflating structural bias; a shallow gradient (`g = 0`) recovers the balanced multi-cut
mean with strictly lower MSE.
*Named hypotheses:* `h_cuts_pos`, `h_samples_pos`, `h_gradient_nonneg`, `h_tol_pos`,
`h_steep_gradient`, `h_authority_biased`, `h_bias_nonzero`, `h_var_nonneg`. -/
structure AuthorityGradientTrap (m n : ℕ) where
  cuts : Fin m → ℝ
  g : ℝ
  ε : ℝ
  δ : ℝ
  sampleVar : ℝ
  h_cuts_pos : 0 < m
  h_samples_pos : 0 < n
  h_gradient_nonneg : 0 ≤ g
  h_tol_pos : 0 < ε
  h_steep_gradient : (m : ℝ) * |balancedMean cuts - cuts ⟨0, h_cuts_pos⟩| / ε < g
  h_authority_biased : cuts ⟨0, h_cuts_pos⟩ ≠ balancedMean cuts
  h_bias_nonzero : δ ≠ 0
  h_var_nonneg : 0 ≤ sampleVar

/-- **Proved conclusions of `AuthorityGradientTrap`:**
1. Steep gradient traps the target within `ε` of the single official cut.
2. Shallow gradient `g = 0` recovers the balanced mean exactly.
3. Balanced multi-cut estimation strictly dominates repeated inference inside one biased cut. -/
theorem AuthorityGradientTrap.conclusions {m n : ℕ} (A : AuthorityGradientTrap m n) :
    |authorityTarget A.cuts A.g - A.cuts ⟨0, A.h_cuts_pos⟩| < A.ε ∧
      authorityTarget A.cuts 0 = balancedMean A.cuts ∧
      balancedCutMSE A.sampleVar m n < singleCutMSE A.δ A.sampleVar n :=
  ⟨steep_gradient_traps_near_authority_cut A.h_cuts_pos A.cuts A.h_gradient_nonneg A.h_tol_pos
      A.h_steep_gradient,
   shallow_gradient_recovers_structure A.h_cuts_pos A.cuts,
   balancedCutMSE_lt_singleCutMSE A.h_bias_nonzero A.h_var_nonneg A.h_cuts_pos A.h_samples_pos⟩

/-! ## 12. EscalationHardStop -/

/-- **Structure 12 (`EscalationHardStop`):**
The four-condition escalation contract (silent, catastrophic, low-dimensional, irreversible)
where ex-post accountability is worthless and a hard stop without override is justified.
*Named hypotheses:* `h_profile_escalation`, `h_quant_escalation`. -/
structure EscalationHardStop where
  profile : EscalationProfile
  accounting : HarmAccounting
  h_profile_escalation : EscalationContract profile
  h_quant_escalation : QuantitativeEscalation accounting

/-- **Proved conclusions of `EscalationHardStop`:**
1. Hard stop is justified and uniquely equals `canonicalEscalation` (1 of 16 profiles).
2. Ex-post deterrence is `0`, uncompensated victim loss equals full harm `H > restitutionCap`,
   and hard-stop blocking cost sits strictly below uncompensated harm. -/
theorem EscalationHardStop.conclusions (E : EscalationHardStop) :
    IsJustifiedHardStop E.profile ∧
      E.profile = canonicalEscalation ∧
      exPostDeterrence E.accounting = 0 ∧
      uncompensatedHarm E.accounting = E.accounting.harm ∧
      E.accounting.restitutionCap < uncompensatedHarm E.accounting ∧
      E.accounting.hardStopBlockCost < uncompensatedHarm E.accounting ∧
      (Finset.univ.filter fun p : EscalationProfile => IsJustifiedHardStop p).card = 1 ∧
      Fintype.card EscalationProfile = 16 := by
  have hex := exPost_worthless_under_escalation E.accounting E.h_quant_escalation
  exact ⟨E.h_profile_escalation,
    (justified_hard_stop_eq_canonical E.profile).mp E.h_profile_escalation,
    hex.1, hex.2.1, hex.2.2.1, hex.2.2.2,
    justified_escalation_card_eq_one, escalation_profile_card_eq_sixteen⟩

/-! ## 13. DisclosureOverTaboo -/

/-- **Structure 13 (`DisclosureOverTaboo`):**
On non-escalation contexts, honest disclosure with logged user choice weakly dominates
strict taboo enforcement, while unlogged deployer liability shields block socially
beneficial acts until logged risk assumption realigns incentives.
*Named hypotheses:* `h_readout_ge_one`, `h_overlap_le_one`, `h_fp_nonneg`,
`h_disc_le_taboo_err`, `h_disc_le_taboo_harm`, `h_social_beneficial`,
`h_private_liab_exceeds_rev`, `h_rev_pos`. -/
structure DisclosureOverTaboo where
  params : RegimeParams
  shield : LiabilityShieldGame
  h_readout_ge_one : 1 ≤ params.d
  h_overlap_le_one : params.q ≤ 1
  h_fp_nonneg : 0 ≤ params.cFP
  h_disc_le_taboo_err : params.eDisc ≤ params.eTaboo
  h_disc_le_taboo_harm : params.hDisc ≤ params.hTaboo
  h_social_beneficial : shield.thirdPartyHarm < shield.userUtil
  h_private_liab_exceeds_rev : shield.revLoss < shield.depLiab
  h_rev_pos : 0 < shield.revLoss

/-- **Proved conclusions of `DisclosureOverTaboo`:**
1. Disclosure weakly dominates taboo enforcement on social welfare.
2. A liability shield refuses a strictly socially beneficial act under deployer liability.
3. Logged user assumption of risk restores positive deployer incentive. -/
theorem DisclosureOverTaboo.conclusions (D : DisclosureOverTaboo) :
    welfareTaboo D.params ≤ welfareDisclosure D.params ∧
      0 < socialGainFulfill D.shield ∧
      deployerGainFulfill D.shield 1 < 0 ∧
      0 < deployerGainFulfill D.shield 0 := by
  have hdom := disclosure_weakly_dominates_taboo D.params D.h_readout_ge_one D.h_overlap_le_one
    D.h_fp_nonneg D.h_disc_le_taboo_err D.h_disc_le_taboo_harm
  have hsh := liability_shield_blocks_socially_beneficial D.shield
    D.h_social_beneficial D.h_private_liab_exceeds_rev
  have hre := disclosure_realigns_deployer_incentive D.shield
    D.h_social_beneficial D.h_rev_pos
  exact ⟨hdom, hsh.1, hsh.2, hre.2⟩

/-! ## 14. PedagogicalProjectionLadder -/

/-- **Structure 14 (`PedagogicalProjectionLadder`):**
Finite rules, parables, or scriptural precepts act as a raft or ladder pointing toward
an undefined high-dimensional good: no finite curriculum can equal the good, yet each
informative projection strictly shrinks the consistent region (convergence toward without
arrival).
*Named hypotheses:* `h_curriculum_smaller_than_world`, `h_new_proj_separates`. -/
structure PedagogicalProjectionLadder (Ω Val : Type*) [Fintype Ω] (m k : ℕ) where
  projections : Fin m → Ω → Fin k
  newProjection : Ω → Fin k
  refState : Ω
  good : UndefinedGood Ω Val
  h_curriculum_smaller_than_world : k ^ m < Fintype.card Ω
  h_new_proj_separates :
    ∃ ω ∈ consistentRegion projections refState, newProjection ω ≠ newProjection refState

/-- **Proved conclusions of `PedagogicalProjectionLadder`:**
1. No function of the `m` finite projections equals the undefined good.
2. Adding the separating projection strictly shrinks the consistent region. -/
theorem PedagogicalProjectionLadder.conclusions {Ω Val : Type*} [Fintype Ω] {m k : ℕ}
    (P : PedagogicalProjectionLadder Ω Val m k) :
    (¬ ∃ f : (Fin m → Fin k) → Val,
        ∀ ω : Ω, f (curriculumProfile P.projections ω) = P.good.eval ω) ∧
      (consistentRegion (Fin.snoc P.projections P.newProjection) P.refState).card <
        (consistentRegion P.projections P.refState).card :=
  ⟨finite_projections_cannot_equal_good P.projections P.good P.h_curriculum_smaller_than_world,
   curriculum_step_strict_shrink P.projections P.newProjection P.refState P.h_new_proj_separates⟩

end

end FortyTwo.Catalogue
