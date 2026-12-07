/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import FortyTwo.Catalogue.Structures

/-!
# Deterministic Structure Matcher and Checkable Readings

Implements Parts 2 and 3 of the **42 Structure Catalogue**:

1. **Catalogue Specification (`CatalogueEntry`, `catalogue`):** maps each of the 14
   `StructureId`s in `FortyTwo.Catalogue.Structures` to its explicit list of
   `NamedHypothesis` predicates (`EventFeature`).
2. **Three-Valued Deterministic Matcher (`evalHypothesis`, `matchStructure`, `matchAll`):**
   given any work's encoded event list (`EncodedWork`), tests every catalogue structure
   deterministically and reports, for every named hypothesis, whether it:
   * `.holds` — positively witnessed by at least one event and refuted by none;
   * `.fails` — explicitly contradicted/refuted by at least one event in the text; or
   * `.undetermined` — neither attested nor refuted by the text.
3. **Checkable Readings (`InterpretiveMapping`, `CertifiedReading`):**
   a reading pairs:
   * an exposed **interpretive mapping** of the work's events onto the structure's named
     hypotheses (explicitly labelled `ClaimStatus.judgement` on every binding and on the
     mapping, with `ClaimStatus.conjecture` on the textual identification), verified to
     cover all named hypotheses and pass `matchStructure work sid = .matched`; with
   * a **machine-checked Lean proof** (`conclusion : Conclusion`) that the structure's
     mathematical conclusions follow from those hypotheses.
4. **Disagreement Localization (`disagreement_on_named_hypothesis_breaks_match`):**
   proves that contesting/refuting any single named hypothesis `h` in a matched structure
   deterministically moves `matchStructure` from `.matched` to `.refuted`, isolating
   interpretive disagreement onto `h.name` while leaving the deductive proof untouched.
-/

namespace FortyTwo.Catalogue

open FortyTwo.Primitives

/-! ## Atomic Event Features and Named Hypotheses -/

/-- Atomic structural predicates attested or refuted by events in an encoded work.
Each feature corresponds directly to a named hypothesis in the 14-structure catalogue. -/
inductive EventFeature : Type
  -- 1. StrictRuleNoOverride
  | finiteCodeEnforced
  | overrideRemoved
  | moralComplexityExceedsCode
  -- 2. EnforcementRelocated
  | enforcementTierShifted
  | demandConservedAcrossShift
  | tierViolenceRateOrdered
  -- 3. DebtWithRelease
  | debtQuantifiedAndEnforced
  | periodicOrHardshipRelease
  | unresetAccumulationRuin
  -- 4. Scapegoat
  | visibleStigmatisedGroup
  | necessaryFunctionOrCrisis
  | disproportionateBurdenOnGroup
  -- 5. CodeOutlivesWorld
  | archaicCodePreserved
  | worldConditionDrifted
  | informalWorkaroundOrReset
  -- 6. HonourPredicate
  | weakOrAbsentCentralEnforcement
  | publicAudienceMonitors
  | yieldDestroysStanding
  -- 7. OverrideWithoutCode
  | coerciveAuthorityActive
  | rulesOpaqueOrSecret
  | complianceUnrewarded
  -- 8. VoluntarySignalVsMandate
  | costlySignalDisplayed
  | signalMandatedUniformly
  | costExternalizedToSubjects
  -- 9. VetoWithAccountability
  | individualVerdictIssued
  | delegatedWithDeniability
  | auditOrPersonalAccountability
  -- 10. ReadoutBanNoticing
  | informativeFeatureSuppressed
  | capabilityOrTruthDegraded
  -- 11. AuthorityGradientTrap
  | steepAuthorityGradient
  | singleCutBiasesJudgement
  -- 12. EscalationHardStop
  | silentCatastrophicIrreversibleHarm
  | exPostRedressImpossible
  -- 13. DisclosureOverTaboo
  | honestDisclosureWithChoice
  | liabilityShieldBlocksGood
  -- 14. PedagogicalProjectionLadder
  | finiteTeachingAsRaft
  | attachmentToFormRejected
  deriving DecidableEq, Repr

/-- A single named hypothesis belonging to a catalogue structure. -/
structure NamedHypothesis where
  name : String
  feature : EventFeature
  description : String
  deriving DecidableEq, Repr

/-- Metadata and named-hypothesis signature for one catalogue structure. -/
structure CatalogueEntry where
  id : StructureId
  name : String
  domain : StructureDomain
  leanStructure : String
  leanTheorem : String
  hypotheses : List NamedHypothesis
  deriving DecidableEq, Repr

/-- Complete deterministic specification of all 14 catalogue structures. -/
def catalogueEntry : StructureId → CatalogueEntry
  | .strictRuleNoOverride =>
      { id := .strictRuleNoOverride
        name := "StrictRuleNoOverride"
        domain := .politicalEconomy
        leanStructure := "FortyTwo.Catalogue.StrictRuleNoOverride"
        leanTheorem := "FortyTwo.Catalogue.StrictRuleNoOverride.conclusions"
        hypotheses :=
          [ ⟨"h_finite_code_enforced", .finiteCodeEnforced,
              "A finite low-dimensional rule or decree is enforced as binding law."⟩
          , ⟨"h_override_removed", .overrideRemoved,
              "Discretionary override, exception, or mercy is removed (a = 0)."⟩
          , ⟨"h_moral_complexity_exceeds_code", .moralComplexityExceedsCode,
              "Human or situational complexity demonstrably exceeds the finite code."⟩
          ] }
  | .enforcementRelocated =>
      { id := .enforcementRelocated
        name := "EnforcementRelocated"
        domain := .politicalEconomy
        leanStructure := "FortyTwo.Catalogue.EnforcementRelocated"
        leanTheorem := "FortyTwo.Catalogue.EnforcementRelocated.conclusions"
        hypotheses :=
          [ ⟨"h_enforcement_tier_shifted", .enforcementTierShifted,
              "Enforcement shifts between sub-state (kin/local) and state/central tiers."⟩
          , ⟨"h_demand_conserved", .demandConservedAcrossShift,
              "Underlying demand for dispute resolution or deterrence persists across the shift."⟩
          , ⟨"h_tier_violence_ordered", .tierViolenceRateOrdered,
              "Per-tier violence rates differ across the old and new enforcement tiers."⟩
          ] }
  | .debtWithRelease =>
      { id := .debtWithRelease
        name := "DebtWithRelease"
        domain := .politicalEconomy
        leanStructure := "FortyTwo.Catalogue.DebtWithRelease"
        leanTheorem := "FortyTwo.Catalogue.DebtWithRelease.conclusions"
        hypotheses :=
          [ ⟨"h_debt_quantified", .debtQuantifiedAndEnforced,
              "Obligations are quantified into transferable, strictly enforceable debt or bond."⟩
          , ⟨"h_periodic_or_hardship_release", .periodicOrHardshipRelease,
              "A periodic reset (Jubilee/shmita) or hardship waiver overrides strict collection."⟩
          , ⟨"h_unreset_accumulation_ruin", .unresetAccumulationRuin,
              "Unreset debt enforcement drives insolvency, bondage, or social ruin."⟩
          ] }
  | .scapegoat =>
      { id := .scapegoat
        name := "Scapegoat"
        domain := .politicalEconomy
        leanStructure := "FortyTwo.Catalogue.Scapegoat"
        leanTheorem := "FortyTwo.Catalogue.Scapegoat.conclusions"
        hypotheses :=
          [ ⟨"h_visible_stigmatised_group", .visibleStigmatisedGroup,
              "A distinct visible group or caste carries stigma or an identifying badge."⟩
          , ⟨"h_necessary_function_or_crisis", .necessaryFunctionOrCrisis,
              "A socially necessary function or systemic stress/crisis persists."⟩
          , ⟨"h_disproportionate_burden", .disproportionateBurdenOnGroup,
              "Blame, persecution, or taboo cost falls disproportionately on the visible group."⟩
          ] }
  | .codeOutlivesWorld =>
      { id := .codeOutlivesWorld
        name := "CodeOutlivesWorld"
        domain := .politicalEconomy
        leanStructure := "FortyTwo.Catalogue.CodeOutlivesWorld"
        leanTheorem := "FortyTwo.Catalogue.CodeOutlivesWorld.conclusions"
        hypotheses :=
          [ ⟨"h_archaic_code_preserved", .archaicCodePreserved,
              "A rule set calibrated to an earlier era is kept formally unmodified."⟩
          , ⟨"h_world_condition_drifted", .worldConditionDrifted,
              "Social or material conditions have visibly drifted from the founding world."⟩
          , ⟨"h_informal_workaround_or_reset", .informalWorkaroundOrReset,
              "Informal overrides/workarounds appear or a formal reset is demanded."⟩
          ] }
  | .honourPredicate =>
      { id := .honourPredicate
        name := "HonourPredicate"
        domain := .politicalEconomy
        leanStructure := "FortyTwo.Catalogue.HonourPredicate"
        leanTheorem := "FortyTwo.Catalogue.HonourPredicate.conclusions"
        hypotheses :=
          [ ⟨"h_weak_central_enforcement", .weakOrAbsentCentralEnforcement,
              "Central enforcement is absent or unreliable relative to self-help deterrence."⟩
          , ⟨"h_public_audience_monitors", .publicAudienceMonitors,
              "Third-party public observation tracks responses to affronts."⟩
          , ⟨"h_yield_destroys_standing", .yieldDestroysStanding,
              "Publicly yielding destroys standing irreversibly (or private exception preserves it)."⟩
          ] }
  | .overrideWithoutCode =>
      { id := .overrideWithoutCode
        name := "OverrideWithoutCode"
        domain := .politicalEconomy
        leanStructure := "FortyTwo.Catalogue.OverrideWithoutCode"
        leanTheorem := "FortyTwo.Catalogue.OverrideWithoutCode.conclusions"
        hypotheses :=
          [ ⟨"h_coercive_authority_active", .coerciveAuthorityActive,
              "An authority exercises coercive power or passes binding verdicts over subjects."⟩
          , ⟨"h_rules_opaque_or_secret", .rulesOpaqueOrSecret,
              "The governing law, charge, or criterion of verdict is kept secret or illegible."⟩
          , ⟨"h_compliance_unrewarded", .complianceUnrewarded,
              "Subject compliance, petitioning, or bribery fails to improve verdict hazard."⟩
          ] }
  | .voluntarySignalVsMandate =>
      { id := .voluntarySignalVsMandate
        name := "VoluntarySignalVsMandate"
        domain := .politicalEconomy
        leanStructure := "FortyTwo.Catalogue.VoluntarySignalVsMandate"
        leanTheorem := "FortyTwo.Catalogue.VoluntarySignalVsMandate.conclusions"
        hypotheses :=
          [ ⟨"h_costly_signal_displayed", .costlySignalDisplayed,
              "Actors display a visible costly mark, ritual, or profession of allegiance."⟩
          , ⟨"h_signal_mandated_uniformly", .signalMandatedUniformly,
              "Authority enforces uniform display of the signal across all subjects."⟩
          , ⟨"h_cost_externalized_to_subjects", .costExternalizedToSubjects,
              "Welfare or livelihood exclusion cost is externalized onto subjects."⟩
          ] }
  | .vetoWithAccountability =>
      { id := .vetoWithAccountability
        name := "VetoWithAccountability"
        domain := .swarm
        leanStructure := "FortyTwo.Catalogue.VetoWithAccountability"
        leanTheorem := "FortyTwo.Catalogue.VetoWithAccountability.conclusions"
        hypotheses :=
          [ ⟨"h_individual_verdict_issued", .individualVerdictIssued,
              "High-stakes verdicts about specific individuals are adjudicated."⟩
          , ⟨"h_delegated_with_deniability", .delegatedWithDeniability,
              "Adjudicator delegates to agents or hides behind statute with plausible deniability."⟩
          , ⟨"h_audit_or_accountability", .auditOrPersonalAccountability,
              "An append-only record or personal liability binds the adjudicator to outcomes."⟩
          ] }
  | .readoutBanNoticing =>
      { id := .readoutBanNoticing
        name := "ReadoutBanNoticing"
        domain := .swarm
        leanStructure := "FortyTwo.Catalogue.ReadoutBanNoticing"
        leanTheorem := "FortyTwo.Catalogue.ReadoutBanNoticing.conclusions"
        hypotheses :=
          [ ⟨"h_informative_feature_suppressed", .informativeFeatureSuppressed,
              "An informative signal, perspective, or observation is suppressed or bounded."⟩
          , ⟨"h_capability_or_truth_degraded", .capabilityOrTruthDegraded,
              "Suppressing or truncating the readout demonstrably degrades accuracy or truth."⟩
          ] }
  | .authorityGradientTrap =>
      { id := .authorityGradientTrap
        name := "AuthorityGradientTrap"
        domain := .swarm
        leanStructure := "FortyTwo.Catalogue.AuthorityGradientTrap"
        leanTheorem := "FortyTwo.Catalogue.AuthorityGradientTrap.conclusions"
        hypotheses :=
          [ ⟨"h_steep_authority_gradient", .steepAuthorityGradient,
              "A steep authority gradient privileges one official cut over independent inquiry."⟩
          , ⟨"h_single_cut_biases_judgement", .singleCutBiasesJudgement,
              "Repeating inference inside the single official cut traps judgement in bias."⟩
          ] }
  | .escalationHardStop =>
      { id := .escalationHardStop
        name := "EscalationHardStop"
        domain := .guardrails
        leanStructure := "FortyTwo.Catalogue.EscalationHardStop"
        leanTheorem := "FortyTwo.Catalogue.EscalationHardStop.conclusions"
        hypotheses :=
          [ ⟨"h_silent_catastrophic_irreversible", .silentCatastrophicIrreversibleHarm,
              "Harm is simultaneously silent, catastrophic, low-dimensional, and irreversible."⟩
          , ⟨"h_ex_post_redress_impossible", .exPostRedressImpossible,
              "After-the-fact restitution or accountability cannot repair the harm."⟩
          ] }
  | .disclosureOverTaboo =>
      { id := .disclosureOverTaboo
        name := "DisclosureOverTaboo"
        domain := .guardrails
        leanStructure := "FortyTwo.Catalogue.DisclosureOverTaboo"
        leanTheorem := "FortyTwo.Catalogue.DisclosureOverTaboo.conclusions"
        hypotheses :=
          [ ⟨"h_honest_disclosure_with_choice", .honestDisclosureWithChoice,
              "Truthful evaluation is disclosed while leaving final choice recorded to the actor."⟩
          , ⟨"h_liability_shield_blocks_good", .liabilityShieldBlocksGood,
              "A restriction serves private institutional liability rather than user or social good."⟩
          ] }
  | .pedagogicalProjectionLadder =>
      { id := .pedagogicalProjectionLadder
        name := "PedagogicalProjectionLadder"
        domain := .corpus
        leanStructure := "FortyTwo.Catalogue.PedagogicalProjectionLadder"
        leanTheorem := "FortyTwo.Catalogue.PedagogicalProjectionLadder.conclusions"
        hypotheses :=
          [ ⟨"h_finite_teaching_as_raft", .finiteTeachingAsRaft,
              "Finite words, rules, or parables are framed as provisional tools pointing toward the good."⟩
          , ⟨"h_attachment_to_form_rejected", .attachmentToFormRejected,
              "Clinging to the finite tool or text as final reality is explicitly rejected."⟩
          ] }

/-- Ordered list of all 14 catalogue entries. -/
def catalogue : List CatalogueEntry :=
  allStructureIds.map catalogueEntry

theorem catalogue_length : catalogue.length = 14 := rfl

theorem catalogueEntry_hypotheses_nonempty (sid : StructureId) :
    (catalogueEntry sid).hypotheses ≠ [] := by
  cases sid <;> simp [catalogueEntry]

/-! ## Encoded Works and Three-Valued Deterministic Matcher -/

/-- A single encoded event extracted from a literary, religious, or legal work.
Every event-to-feature extraction is labelled `ClaimStatus.conjecture`. -/
structure WorkEvent where
  eventId : String
  passageRef : String
  summary : String
  asserted : List EventFeature
  refuted : List EventFeature
  epistemicStatus : ClaimStatus := .conjecture
  deriving DecidableEq, Repr

/-- An encoded work presented to the deterministic structure matcher. -/
structure EncodedWork where
  workId : String
  title : String
  licenceSummary : String
  events : List WorkEvent
  deriving DecidableEq, Repr

/-- Three-valued deterministic verdict for a single named hypothesis on an encoded work. -/
inductive HypothesisVerdict : Type
  | holds
  | fails
  | undetermined
  deriving DecidableEq, Repr

/-- Evaluate a single `EventFeature` across an encoded event list:
* `.fails` if any event explicitly refutes the feature;
* `.holds` if no event refutes it and at least one event asserts it;
* `.undetermined` if the text neither asserts nor refutes it. -/
def evalFeature (events : List WorkEvent) (f : EventFeature) : HypothesisVerdict :=
  if events.any (fun e => decide (f ∈ e.refuted)) then
    .fails
  else if events.any (fun e => decide (f ∈ e.asserted)) then
    .holds
  else
    .undetermined

/-- Evaluate a named hypothesis on an encoded event list. -/
def evalHypothesis (events : List WorkEvent) (h : NamedHypothesis) : HypothesisVerdict :=
  evalFeature events h.feature

/-- Detailed report for one named hypothesis, exposing supporting and refuting event IDs. -/
structure HypothesisReport where
  hypothesisName : String
  feature : EventFeature
  verdict : HypothesisVerdict
  supportingEvents : List String
  refutingEvents : List String
  deriving DecidableEq, Repr

def reportHypothesis (events : List WorkEvent) (h : NamedHypothesis) : HypothesisReport :=
  { hypothesisName := h.name
    feature := h.feature
    verdict := evalHypothesis events h
    supportingEvents := (events.filter (fun e => decide (h.feature ∈ e.asserted))).map (·.eventId)
    refutingEvents := (events.filter (fun e => decide (h.feature ∈ e.refuted))).map (·.eventId) }

/-- Aggregate match outcome for one catalogue structure on an encoded work. -/
inductive MatchOutcome : Type
  | matched
  | refuted
  | undetermined
  deriving DecidableEq, Repr

/-- Deterministically test one catalogue structure against an encoded work. -/
def matchStructure (work : EncodedWork) (sid : StructureId) : MatchOutcome :=
  let hyps := (catalogueEntry sid).hypotheses
  if hyps.any (fun h => evalHypothesis work.events h == .fails) then
    .refuted
  else if hyps.all (fun h => evalHypothesis work.events h == .holds) then
    .matched
  else
    .undetermined

/-- Full diagnostic report for testing one catalogue structure on an encoded work,
listing exactly which named hypotheses hold, which fail, and which are undetermined. -/
structure StructureMatchReport where
  structureId : StructureId
  structureName : String
  domain : StructureDomain
  outcome : MatchOutcome
  holding : List String
  failing : List String
  undetermined : List String
  reports : List HypothesisReport
  deriving DecidableEq, Repr

def matchStructureReport (work : EncodedWork) (sid : StructureId) : StructureMatchReport :=
  let entry := catalogueEntry sid
  let reps := entry.hypotheses.map (reportHypothesis work.events)
  { structureId := sid
    structureName := entry.name
    domain := entry.domain
    outcome := matchStructure work sid
    holding := (reps.filter (fun r => r.verdict == .holds)).map (·.hypothesisName)
    failing := (reps.filter (fun r => r.verdict == .fails)).map (·.hypothesisName)
    undetermined := (reps.filter (fun r => r.verdict == .undetermined)).map (·.hypothesisName)
    reports := reps }

/-- Test EVERY catalogue structure against an encoded work. -/
def matchAll (work : EncodedWork) : List StructureMatchReport :=
  allStructureIds.map (matchStructureReport work)

/-- All catalogue structures whose every named hypothesis holds on `work`. -/
def matchedStructures (work : EncodedWork) : List StructureId :=
  allStructureIds.filter (fun sid => matchStructure work sid == .matched)

/-- All catalogue structures with at least one explicitly refuted hypothesis on `work`. -/
def refutedStructures (work : EncodedWork) : List StructureId :=
  allStructureIds.filter (fun sid => matchStructure work sid == .refuted)

/-- All catalogue structures that are neither matched nor refuted (at least one hypothesis
undetermined and none failing) on `work`. -/
def undeterminedStructures (work : EncodedWork) : List StructureId :=
  allStructureIds.filter (fun sid => matchStructure work sid == .undetermined)

/-! ## Checkable Readings (`JUDGEMENT` Mapping + Lean Proof) -/

/-- One interpretive binding linking a named hypothesis of a catalogue structure to
concrete events in the work. Explicitly labelled `ClaimStatus.judgement`. -/
structure HypothesisBinding where
  hypothesisName : String
  feature : EventFeature
  eventIds : List String
  justification : String
  epistemicStatus : ClaimStatus := .judgement
  deriving DecidableEq, Repr

/-- Exposed interpretive mapping from a work's events onto a structure's named hypotheses.
`mappingStatus` is `.judgement` (interpretive choice); `identificationStatus` is
`.conjecture` (identifying the work with the formal structure). -/
structure InterpretiveMapping where
  workId : String
  structureId : StructureId
  bindings : List HypothesisBinding
  mappingStatus : ClaimStatus := .judgement
  identificationStatus : ClaimStatus := .conjecture
  deriving DecidableEq, Repr

/-- Check that every named hypothesis of `mapping.structureId` has an explicit binding in
`mapping.bindings` citing at least one event ID from the work. -/
def mappingCoversHypotheses (work : EncodedWork) (mapping : InterpretiveMapping) : Bool :=
  let workEventIds := work.events.map (·.eventId)
  (catalogueEntry mapping.structureId).hypotheses.all fun h =>
    mapping.bindings.any fun b =>
      b.hypothesisName == h.name &&
        b.feature == h.feature &&
        !b.eventIds.isEmpty &&
        b.eventIds.all (fun eid => eid ∈ workEventIds)

/-- **Certified Reading** (`Reading = JUDGEMENT mapping + Lean proof of conclusions`):
1. `mapping` exposes every named hypothesis binding labelled `JUDGEMENT` and every
   work-level identification labelled `CONJECTURE`.
2. `mapping_covers` verifies every named hypothesis of `structureId` is explicitly bound
   to concrete events of `work`.
3. `matcher_verifies` proves the deterministic matcher confirms every named hypothesis holds.
4. `conclusion` is a machine-checked Lean proof that the structure's mathematical
   conclusions follow from its hypotheses. -/
structure CertifiedReading (Conclusion : Prop) where
  work : EncodedWork
  mapping : InterpretiveMapping
  work_id_matches : mapping.workId = work.workId
  mapping_is_judgement : mapping.mappingStatus = .judgement
  identification_is_conjecture : mapping.identificationStatus = .conjecture
  bindings_are_judgement : ∀ b ∈ mapping.bindings, b.epistemicStatus = .judgement
  mapping_covers : mappingCoversHypotheses work mapping = true
  matcher_verifies : matchStructure work mapping.structureId = .matched
  conclusion : Conclusion

/-! ## Soundness and Disagreement-Localization Theorems for the Matcher -/

theorem evalFeature_fails_iff (events : List WorkEvent) (f : EventFeature) :
    evalFeature events f = .fails ↔ ∃ e ∈ events, f ∈ e.refuted := by
  unfold evalFeature
  split_ifs with href hass
  · simp only [true_iff]
    rw [List.any_eq_true] at href
    rcases href with ⟨e, he, hmem⟩
    exact ⟨e, he, of_decide_eq_true hmem⟩
  · constructor
    · intro h; cases h
    · rintro ⟨e, he, hmem⟩
      exfalso
      apply href
      rw [List.any_eq_true]
      exact ⟨e, he, decide_eq_true hmem⟩
  · constructor
    · intro h; cases h
    · rintro ⟨e, he, hmem⟩
      exfalso
      apply href
      rw [List.any_eq_true]
      exact ⟨e, he, decide_eq_true hmem⟩

theorem evalFeature_holds_iff (events : List WorkEvent) (f : EventFeature) :
    evalFeature events f = .holds ↔
      (¬ ∃ e ∈ events, f ∈ e.refuted) ∧ (∃ e ∈ events, f ∈ e.asserted) := by
  unfold evalFeature
  split_ifs with href hass
  · constructor
    · intro h; cases h
    · rintro ⟨hnref, _⟩
      exfalso
      rw [List.any_eq_true] at href
      rcases href with ⟨e, he, hmem⟩
      exact hnref ⟨e, he, of_decide_eq_true hmem⟩
  · constructor
    · intro _
      refine ⟨?_, ?_⟩
      · rintro ⟨e, he, hmem⟩
        apply href
        rw [List.any_eq_true]
        exact ⟨e, he, decide_eq_true hmem⟩
      · rw [List.any_eq_true] at hass
        rcases hass with ⟨e, he, hmem⟩
        exact ⟨e, he, of_decide_eq_true hmem⟩
    · intro _; rfl
  · constructor
    · intro h; cases h
    · rintro ⟨_, ⟨e, he, hmem⟩⟩
      exfalso
      apply hass
      rw [List.any_eq_true]
      exact ⟨e, he, decide_eq_true hmem⟩

theorem evalFeature_undetermined_iff (events : List WorkEvent) (f : EventFeature) :
    evalFeature events f = .undetermined ↔
      (¬ ∃ e ∈ events, f ∈ e.refuted) ∧ (¬ ∃ e ∈ events, f ∈ e.asserted) := by
  unfold evalFeature
  split_ifs with href hass
  · constructor
    · intro h; cases h
    · rintro ⟨hnref, _⟩
      exfalso
      rw [List.any_eq_true] at href
      rcases href with ⟨e, he, hmem⟩
      exact hnref ⟨e, he, of_decide_eq_true hmem⟩
  · constructor
    · intro h; cases h
    · rintro ⟨_, hnass⟩
      exfalso
      rw [List.any_eq_true] at hass
      rcases hass with ⟨e, he, hmem⟩
      exact hnass ⟨e, he, of_decide_eq_true hmem⟩
  · constructor
    · intro _
      refine ⟨?_, ?_⟩
      · rintro ⟨e, he, hmem⟩
        apply href
        rw [List.any_eq_true]
        exact ⟨e, he, decide_eq_true hmem⟩
      · rintro ⟨e, he, hmem⟩
        apply hass
        rw [List.any_eq_true]
        exact ⟨e, he, decide_eq_true hmem⟩
    · intro _; rfl

/-- **Matcher Soundness (Matched):** `matchStructure work sid = .matched` if and only if
every named hypothesis of `sid` evaluates to `.holds` on `work.events`. -/
theorem matchStructure_matched_iff_all_hold (work : EncodedWork) (sid : StructureId) :
    matchStructure work sid = .matched ↔
      ∀ h ∈ (catalogueEntry sid).hypotheses, evalHypothesis work.events h = .holds := by
  unfold matchStructure
  dsimp only
  split_ifs with hfail hall
  · constructor
    · intro h; cases h
    · intro hAll
      exfalso
      rw [List.any_eq_true] at hfail
      rcases hfail with ⟨h, hh, hfeq⟩
      have hholds := hAll h hh
      rw [hholds] at hfeq
      cases hfeq
  · constructor
    · intro _ h hh
      rw [List.all_eq_true] at hall
      exact beq_iff_eq.mp (hall h hh)
    · intro _; rfl
  · constructor
    · intro h; cases h
    · intro hAll
      exfalso
      apply hall
      rw [List.all_eq_true]
      intro h hh
      exact beq_iff_eq.mpr (hAll h hh)

/-- **Matcher Soundness (Refuted):** `matchStructure work sid = .refuted` if and only if
at least one named hypothesis of `sid` evaluates to `.fails` on `work.events`. -/
theorem matchStructure_refuted_iff_some_fails (work : EncodedWork) (sid : StructureId) :
    matchStructure work sid = .refuted ↔
      ∃ h ∈ (catalogueEntry sid).hypotheses, evalHypothesis work.events h = .fails := by
  unfold matchStructure
  dsimp only
  split_ifs with hfail hall
  · constructor
    · intro _
      rw [List.any_eq_true] at hfail
      rcases hfail with ⟨h, hh, hfeq⟩
      exact ⟨h, hh, beq_iff_eq.mp hfeq⟩
    · intro _; rfl
  · constructor
    · intro h; cases h
    · rintro ⟨h, hh, hfeq⟩
      exfalso
      apply hfail
      rw [List.any_eq_true]
      exact ⟨h, hh, beq_iff_eq.mpr hfeq⟩
  · constructor
    · intro h; cases h
    · rintro ⟨h, hh, hfeq⟩
      exfalso
      apply hfail
      rw [List.any_eq_true]
      exact ⟨h, hh, beq_iff_eq.mpr hfeq⟩

/-- **Disagreement Localization Theorem:**
If a critic supplies a counter-reading event `counterEv` that refutes ANY single named
hypothesis `h` of a structure `sid`, then appending `counterEv` deterministically flips
`matchStructure` to `.refuted` (hence `≠ .matched`). Disagreement over a reading therefore
locates directly on the named hypothesis `h.name` without touching the mathematical proof. -/
theorem disagreement_on_named_hypothesis_breaks_match
    (work : EncodedWork) (sid : StructureId) (h : NamedHypothesis)
    (hh : h ∈ (catalogueEntry sid).hypotheses)
    (counterEv : WorkEvent) (href : h.feature ∈ counterEv.refuted) :
    let contestedWork : EncodedWork := { work with events := counterEv :: work.events }
    matchStructure contestedWork sid = .refuted ∧
      matchStructure contestedWork sid ≠ .matched := by
  dsimp only
  have hfail : evalHypothesis (counterEv :: work.events) h = .fails := by
    unfold evalHypothesis
    rw [evalFeature_fails_iff]
    exact ⟨counterEv, List.mem_cons_self .., href⟩
  have hrefuted :
      matchStructure { work with events := counterEv :: work.events } sid = .refuted :=
    (matchStructure_refuted_iff_some_fails _ sid).mpr ⟨h, hh, hfail⟩
  exact ⟨hrefuted, by rw [hrefuted]; decide⟩

/-- **Empty-text baseline:** an encoded work with no events (`events = []`) leaves every
named hypothesis of every catalogue structure `.undetermined` and matches zero structures. -/
theorem empty_work_matches_nothing (wid title lic : String) (sid : StructureId) :
    let w : EncodedWork := ⟨wid, title, lic, []⟩
    matchStructure w sid = .undetermined ∧
      matchedStructures w = [] ∧
      refutedStructures w = [] := by
  dsimp only
  have hnone : ∀ s : StructureId, matchStructure ⟨wid, title, lic, []⟩ s = .undetermined := by
    intro s
    cases s <;> rfl
  refine ⟨hnone sid, ?_, ?_⟩
  · unfold matchedStructures allStructureIds
    simp [hnone]
  · unfold refutedStructures allStructureIds
    simp [hnone]

end FortyTwo.Catalogue
