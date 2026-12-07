/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import FortyTwo.Catalogue.Matcher

/-!
# Deterministic Matcher Trials on Five Deliberately Opaque Public-Domain Works

Applies the 14-structure 42 catalogue (`FortyTwo.Catalogue.Structures`) and three-valued
deterministic matcher (`FortyTwo.Catalogue.Matcher`) to five deliberately opaque,
verified Public Domain works:

1. **Franz Kafka, *Der Process* (1925 German original, PD, Project Gutenberg #69327)** —
   zero English translation stored; verbatim German only.
2. **Franz Kafka, *Vor dem Gesetz* (1915/1925 German original, PD, embedded in Ch. 9 *Im Dom*
   of PG #69327)** — evaluated standalone to test a minimal opaque parable.
3. **Book of Revelation (World English Bible, Public Domain)**.
4. **Zhuangzi (*The Writings of Kwang-dze*, James Legge 1891, *Sacred Books of the East*
   Vols. 39–40, Public Domain)**.
5. **William Blake, *The Marriage of Heaven and Hell* (1790–1793, Public Domain, Project
   Gutenberg #45315)**.

## Epistemic Discipline

* Every event extraction and work-to-structure identification is labelled `ClaimStatus.conjecture`.
* Every interpretive mapping from events onto named hypotheses (and every individual
  `HypothesisBinding`) is labelled `ClaimStatus.judgement`.
* Every matched structure is packaged as a `CertifiedReading` combining the exposed
  `JUDGEMENT` mapping, `rfl`-verified `matchStructure = .matched`, and a machine-checked
  Lean proof of the structure's mathematical conclusions.
* Every refuted structure and every structure where the matcher found nothing
  (`.undetermined`) is proved explicitly.
* `vorDemGesetz_disagreement_localizes_on_compliance` demonstrates concretely how a
  critic's counter-reading on a single named hypothesis (`h_compliance_unrewarded`)
  flips `OverrideWithoutCode` from `.matched` to `.refuted` without disturbing the
  underlying theorem.
-/

namespace FortyTwo.Catalogue.OpaqueTrials

noncomputable section

open FortyTwo.Primitives
open FortyTwo.Guardrails
open FortyTwo.DebtOverride
open FortyTwo.PoliticalEconomy
open FortyTwo.Catalogue

/-! ## Canonical Parametric Conclusions for Each Structure

Each `Conclusion_*` proposition quantifies over any valid instantiation of the corresponding
catalogue structure, proving unconditionally that whenever the named hypotheses hold, the
mathematical conclusions follow. -/

def StrictRuleNoOverrideConclusion : Prop :=
  ∀ (X Ω Val : Type) [Fintype Ω] (k horizon : ℕ) (S : StrictRuleNoOverride X Ω Val k),
    (∃ x y : Ω, x ≠ y ∧ S.code x = S.code y) ∧
      (¬ ∃ f : Fin k → Val, ∀ ω : Ω, f (S.code ω) = S.good.eval ω) ∧
      Nat.card (Set.range S.readout.behaviour) ≤ k ∧
      Nat.card (Set.range fun x => S.readout.future x horizon) < Nat.card X ∧
      multilevelWelfare S.budget S.sensitivity S.condition S.agency < 0 ∧
      multilevelWelfare S.budget S.sensitivity S.condition S.agency <
        multilevelWelfare S.budget S.sensitivity S.condition
          (goodOptimum S.budget S.sensitivity S.condition)

theorem strictRuleNoOverride_proved : StrictRuleNoOverrideConclusion :=
  fun _ _ _ _ _ horizon S => S.conclusions horizon

def EnforcementRelocatedConclusion : Prop :=
  ∀ (ι : Type) (E : EnforcementRelocated ι),
    relocatedAlloc E.initial E.weights E.escalation E.agent .state = 0 ∧
      E.demand E.agent ≤ totalEnforcement (relocatedAlloc E.initial E.weights E.escalation) E.agent ∧
      lowerEnforcement E.initial E.agent + E.initial E.agent .state ≤
        lowerEnforcement (relocatedAlloc E.initial E.weights E.escalation) E.agent ∧
      realizedViolence E.violence (relocatedAlloc E.initial E.weights E.escalation) E.agent -
          realizedViolence E.violence E.initial E.agent =
        E.initial E.agent .state *
          (E.escalation * lowerViolenceRate E.violence E.weights - E.violence .state) ∧
      realizedViolence E.violence E.initial E.agent <
        realizedViolence E.violence (relocatedAlloc E.initial E.weights E.escalation) E.agent

theorem enforcementRelocated_proved : EnforcementRelocatedConclusion :=
  fun _ E => E.conclusions

def DebtWithReleaseConclusion : Prop :=
  ∀ (D : DebtWithRelease),
    (∀ t : ℕ, periodicResetDrift D.periodic D.driftRate t ≤ driftCeiling D.periodic D.driftRate) ∧
      (∀ t : ℕ, 0 < driftWelfare D.surplus D.harmCoeff
        (periodicResetDrift D.periodic D.driftRate t)) ∧
      (∃ t : ℕ, driftWelfare D.surplus D.harmCoeff (unresetDrift D.driftRate t) < 0) ∧
      livelihoodAfterCollection D.hardship D.endowment D.shock D.due false <
        livelihoodAfterCollection D.hardship D.endowment D.shock D.due true

theorem debtWithRelease_proved : DebtWithReleaseConclusion :=
  fun D => D.conclusions

def ScapegoatConclusion : Prop :=
  ∀ (ι : Type) (S : Scapegoat ι),
    (∀ j ∈ S.pop, userTabooLoss S.exposure S.D S.d S.σy S.ρ j ≤
        userTabooLoss S.exposure S.D S.d S.σy S.ρ S.caste) ∧
      (1 : ℝ) / (S.pop.card : ℝ) <
        userTabooLoss S.exposure S.D S.d S.σy S.ρ S.caste /
          totalTabooLoss S.pop S.exposure S.D S.d S.σy S.ρ ∧
      lowerEnforcement S.initialAlloc () + S.initialAlloc () .state ≤
        lowerEnforcement S.afterPurgeAlloc ()

theorem scapegoat_proved : ScapegoatConclusion :=
  fun _ S => S.conclusions

def CodeOutlivesWorldConclusion : Prop :=
  ∀ (C : CodeOutlivesWorld),
    ruleDriftGap C.budget C.sensitivity C.foundingCondition C.currentCondition =
        C.sensitivity ^ 2 * C.budget ^ 2 *
          (C.currentCondition - C.foundingCondition) ^ 2 / (1 + C.sensitivity) ∧
      0 < ruleDriftGap C.budget C.sensitivity C.foundingCondition C.currentCondition ∧
      0 < informalOverrideNetGain C.budget C.sensitivity C.currentCondition
        C.foundingCondition C.overrideFraction C.frictionCost ∧
      ruleDriftGap C.budget C.sensitivity C.currentCondition C.currentCondition = 0

theorem codeOutlivesWorld_proved : CodeOutlivesWorldConclusion :=
  fun C => C.conclusions

def OverrideWithoutCodeConclusion : Prop :=
  ∀ (State Obs Verdict : Type) (O : OverrideWithoutCode State Obs Verdict),
    multilevelWelfare O.budget O.sensitivity O.condition O.budget < 0 ∧
      multilevelWelfare O.budget O.sensitivity (1 / 2) 0 =
        multilevelWelfare O.budget O.sensitivity (1 / 2) O.budget ∧
      illegiblePayoff O.tribunal O.endowment O.complianceEffort <
        illegiblePayoff O.tribunal O.endowment 0 ∧
      (¬ ∃ strat : Obs → Verdict, ∀ s : State, strat (O.obs s) = O.verdict s)

theorem overrideWithoutCode_proved : OverrideWithoutCodeConclusion :=
  fun _ _ _ O => O.conclusions

def VoluntarySignalVsMandateConclusion : Prop :=
  ∀ (TypeTag : Type) (V : VoluntarySignalVsMandate TypeTag),
    (0 < signalPayoff V.benefit V.cHigh V.strictness ∧
        signalPayoff V.benefit V.cLow V.strictness < 0) ∧
      (∀ t₁ t₂ : TypeTag, (fun _ : TypeTag => V.strictness) t₁ =
        (fun _ : TypeTag => V.strictness) t₂) ∧
      0 < externalizedUserCost V.virtueGame V.strictness ∧
      virtueSocialWelfare V.virtueGame V.strictness <
        deployerVirtuePayoff V.virtueGame V.strictness

theorem voluntarySignalVsMandate_proved : VoluntarySignalVsMandateConclusion :=
  fun _ V => V.conclusions

def ReadoutBanNoticingConclusion : Prop :=
  ∀ (R : ReadoutBanNoticing),
    0 < banNoticingPenalty R.D R.d R.σy R.ρ ∧
      readoutErrorFloor R.D R.dHigher R.σy R.ρ ≤ readoutErrorFloor R.D R.d R.σy R.ρ

theorem readoutBanNoticing_proved : ReadoutBanNoticingConclusion :=
  fun R => R.conclusions

def AuthorityGradientTrapConclusion : Prop :=
  ∀ (m n : ℕ) (A : AuthorityGradientTrap m n),
    |authorityTarget A.cuts A.g - A.cuts ⟨0, A.h_cuts_pos⟩| < A.ε ∧
      authorityTarget A.cuts 0 = balancedMean A.cuts ∧
      balancedCutMSE A.sampleVar m n < singleCutMSE A.δ A.sampleVar n

theorem authorityGradientTrap_proved : AuthorityGradientTrapConclusion :=
  fun _ _ A => A.conclusions

def PedagogicalProjectionLadderConclusion : Prop :=
  ∀ (Ω Val : Type) [Fintype Ω] (m k : ℕ) (P : PedagogicalProjectionLadder Ω Val m k),
    (¬ ∃ f : (Fin m → Fin k) → Val,
        ∀ ω : Ω, f (curriculumProfile P.projections ω) = P.good.eval ω) ∧
      (consistentRegion (Fin.snoc P.projections P.newProjection) P.refState).card <
        (consistentRegion P.projections P.refState).card

theorem pedagogicalProjectionLadder_proved : PedagogicalProjectionLadderConclusion :=
  fun _ _ _ _ _ P => P.conclusions

/-! =========================================================================
    TRIAL 1: Franz Kafka, *Der Process* (1925 German original, PD, PG #69327)
    ========================================================================= -/

/-- **CONJECTURE:** Encoded event list for Franz Kafka's *Der Process* (1925 German original,
Public Domain, Project Gutenberg #69327; zero English translation stored). -/
def derProcessWork : EncodedWork where
  workId := "der_process"
  title := "Franz Kafka, Der Process (1925 German original)"
  licenceSummary := "Public Domain (1925 German original, PG #69327; zero English translation stored)"
  events :=
    [ { eventId := "dp_ev1"
        passageRef := "Kapitel 1 (Verhaftung)"
        summary := "Josef K. is arrested without named charge; warders deny knowing any statute."
        asserted := [.coerciveAuthorityActive, .rulesOpaqueOrSecret,
          .individualVerdictIssued, .delegatedWithDeniability]
        refuted := [.finiteCodeEnforced]
        epistemicStatus := .conjecture }
    , { eventId := "dp_ev2"
        passageRef := "Kapitel 3 (Im leeren Sitzungssaal)"
        summary := "The magistrate's law books hold obscene pictures; case files remain hidden from the accused."
        asserted := [.rulesOpaqueOrSecret, .informativeFeatureSuppressed, .capabilityOrTruthDegraded]
        refuted := [.honestDisclosureWithChoice]
        epistemicStatus := .conjecture }
    , { eventId := "dp_ev3"
        passageRef := "Kapitel 7 (Advokat - Fabrikant - Maler)"
        summary := "Huld's petitions and Titorelli's painted acquittals never alter real conviction hazard; official lore traps inquiry."
        asserted := [.complianceUnrewarded, .delegatedWithDeniability,
          .steepAuthorityGradient, .singleCutBiasesJudgement]
        refuted := [.auditOrPersonalAccountability]
        epistemicStatus := .conjecture }
    , { eventId := "dp_ev4"
        passageRef := "Kapitel 10 (Ende)"
        summary := "Two silent officers execute Josef K. in the quarry with no disclosed verdict or release."
        asserted := [.coerciveAuthorityActive, .individualVerdictIssued]
        refuted := [.periodicOrHardshipRelease]
        epistemicStatus := .conjecture }
    ]

/-- Exact deterministic matcher partition for *Der Process*:
* **Matched (3):** `OverrideWithoutCode`, `ReadoutBanNoticing`, `AuthorityGradientTrap`.
* **Refuted (4):** `StrictRuleNoOverride`, `DebtWithRelease`, `VetoWithAccountability`, `DisclosureOverTaboo`.
* **Undetermined / found nothing (7):** `EnforcementRelocated`, `Scapegoat`,
  `CodeOutlivesWorld`, `HonourPredicate`, `VoluntarySignalVsMandate`, `EscalationHardStop`,
  `PedagogicalProjectionLadder`. -/
theorem derProcess_matcher_partition :
    matchedStructures derProcessWork =
        [.overrideWithoutCode, .readoutBanNoticing, .authorityGradientTrap] ∧
      refutedStructures derProcessWork =
        [.strictRuleNoOverride, .debtWithRelease, .vetoWithAccountability, .disclosureOverTaboo] ∧
      undeterminedStructures derProcessWork =
        [.enforcementRelocated, .scapegoat, .codeOutlivesWorld, .honourPredicate,
         .voluntarySignalVsMandate, .escalationHardStop, .pedagogicalProjectionLadder] :=
  ⟨rfl, rfl, rfl⟩

/-- **Certified Reading 1.1:** *Der Process* → `OverrideWithoutCode`. -/
def derProcess_reading_overrideWithoutCode : CertifiedReading OverrideWithoutCodeConclusion where
  work := derProcessWork
  mapping :=
    { workId := "der_process"
      structureId := .overrideWithoutCode
      bindings :=
        [ ⟨"h_coercive_authority_active", .coerciveAuthorityActive, ["dp_ev1", "dp_ev4"],
            "JUDGEMENT: Arrest and quarry execution exercise binding coercive power over Josef K.", .judgement⟩
        , ⟨"h_rules_opaque_or_secret", .rulesOpaqueOrSecret, ["dp_ev1", "dp_ev2"],
            "JUDGEMENT: Neither warders nor magistrate's law books disclose any legible charge or law.", .judgement⟩
        , ⟨"h_compliance_unrewarded", .complianceUnrewarded, ["dp_ev3"],
            "JUDGEMENT: Petitions via Huld and consultations with Titorelli do not yield real acquittal.", .judgement⟩
        ]
      mappingStatus := .judgement
      identificationStatus := .conjecture }
  work_id_matches := rfl
  mapping_is_judgement := rfl
  identification_is_conjecture := rfl
  bindings_are_judgement := by
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl <;> rfl
  mapping_covers := rfl
  matcher_verifies := rfl
  conclusion := overrideWithoutCode_proved

/-- **Certified Reading 1.2:** *Der Process* → `ReadoutBanNoticing`. -/
def derProcess_reading_readoutBanNoticing : CertifiedReading ReadoutBanNoticingConclusion where
  work := derProcessWork
  mapping :=
    { workId := "der_process"
      structureId := .readoutBanNoticing
      bindings :=
        [ ⟨"h_informative_feature_suppressed", .informativeFeatureSuppressed, ["dp_ev2"],
            "JUDGEMENT: The court seals its indictment, records, and statutes from the accused.", .judgement⟩
        , ⟨"h_capability_or_truth_degraded", .capabilityOrTruthDegraded, ["dp_ev2"],
            "JUDGEMENT: Without access to the dossier, Josef K. cannot mount a relevant defence.", .judgement⟩
        ]
      mappingStatus := .judgement
      identificationStatus := .conjecture }
  work_id_matches := rfl
  mapping_is_judgement := rfl
  identification_is_conjecture := rfl
  bindings_are_judgement := by
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> rfl
  mapping_covers := rfl
  matcher_verifies := rfl
  conclusion := readoutBanNoticing_proved

/-- **Certified Reading 1.3:** *Der Process* → `AuthorityGradientTrap`. -/
def derProcess_reading_authorityGradientTrap : CertifiedReading AuthorityGradientTrapConclusion where
  work := derProcessWork
  mapping :=
    { workId := "der_process"
      structureId := .authorityGradientTrap
      bindings :=
        [ ⟨"h_steep_authority_gradient", .steepAuthorityGradient, ["dp_ev3"],
            "JUDGEMENT: An unreachable court hierarchy dictates all procedural commentary.", .judgement⟩
        , ⟨"h_single_cut_biases_judgement", .singleCutBiasesJudgement, ["dp_ev3"],
            "JUDGEMENT: Huld's and Titorelli's closed lore traps K. inside the court's framing.", .judgement⟩
        ]
      mappingStatus := .judgement
      identificationStatus := .conjecture }
  work_id_matches := rfl
  mapping_is_judgement := rfl
  identification_is_conjecture := rfl
  bindings_are_judgement := by
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> rfl
  mapping_covers := rfl
  matcher_verifies := rfl
  conclusion := authorityGradientTrap_proved

/-! =========================================================================
    TRIAL 2: Franz Kafka, *Vor dem Gesetz* (1915/1925 German original, PD)
    ========================================================================= -/

/-- **CONJECTURE:** Encoded event list for Franz Kafka's standalone parable *Vor dem Gesetz*
(1915/1925 German original, Public Domain, verbatim from Ch. 9 *Im Dom* of PG #69327;
zero English translation stored). -/
def vorDemGesetzWork : EncodedWork where
  workId := "vor_dem_gesetz"
  title := "Franz Kafka, Vor dem Gesetz (1915/1925 German original)"
  licenceSummary := "Public Domain (1915/1925 German original, Ch. 9 of PG #69327; zero English translation stored)"
  events :=
    [ { eventId := "vdg_ev1"
        passageRef := "Vor dem Gesetz (Eingang und Türhüter)"
        summary := "The doorkeeper bars entry ('jetzt aber nicht') and invokes an endless hierarchy of mightier doorkeepers."
        asserted := [.coerciveAuthorityActive, .rulesOpaqueOrSecret, .steepAuthorityGradient]
        refuted := [.honestDisclosureWithChoice]
        epistemicStatus := .conjecture }
    , { eventId := "vdg_ev2"
        passageRef := "Vor dem Gesetz (Bestechung)"
        summary := "The doorkeeper accepts all bribes saying 'Ich nehme es nur an, damit du nicht glaubst, etwas versäumt zu haben.'"
        asserted := [.complianceUnrewarded]
        refuted := []
        epistemicStatus := .conjecture }
    , { eventId := "vdg_ev3"
        passageRef := "Vor dem Gesetz (Schluß und Auslegung im Dom)"
        summary := "At death the doorkeeper declares the door was only for him and shuts it; the priest cites unchangeable Scripture."
        asserted := [.rulesOpaqueOrSecret, .singleCutBiasesJudgement]
        refuted := [.finiteCodeEnforced]
        epistemicStatus := .conjecture }
    ]

/-- Exact deterministic matcher partition for *Vor dem Gesetz*:
* **Matched (2):** `OverrideWithoutCode`, `AuthorityGradientTrap`.
* **Refuted (2):** `StrictRuleNoOverride`, `DisclosureOverTaboo`.
* **Undetermined / found nothing (10):** `EnforcementRelocated`, `DebtWithRelease`,
  `Scapegoat`, `CodeOutlivesWorld`, `HonourPredicate`, `VoluntarySignalVsMandate`,
  `VetoWithAccountability`, `ReadoutBanNoticing`, `EscalationHardStop`,
  `PedagogicalProjectionLadder`. -/
theorem vorDemGesetz_matcher_partition :
    matchedStructures vorDemGesetzWork =
        [.overrideWithoutCode, .authorityGradientTrap] ∧
      refutedStructures vorDemGesetzWork =
        [.strictRuleNoOverride, .disclosureOverTaboo] ∧
      undeterminedStructures vorDemGesetzWork =
        [.enforcementRelocated, .debtWithRelease, .scapegoat, .codeOutlivesWorld,
         .honourPredicate, .voluntarySignalVsMandate, .vetoWithAccountability,
         .readoutBanNoticing, .escalationHardStop, .pedagogicalProjectionLadder] :=
  ⟨rfl, rfl, rfl⟩

/-- **Certified Reading 2.1:** *Vor dem Gesetz* → `OverrideWithoutCode`. -/
def vorDemGesetz_reading_overrideWithoutCode : CertifiedReading OverrideWithoutCodeConclusion where
  work := vorDemGesetzWork
  mapping :=
    { workId := "vor_dem_gesetz"
      structureId := .overrideWithoutCode
      bindings :=
        [ ⟨"h_coercive_authority_active", .coerciveAuthorityActive, ["vdg_ev1"],
            "JUDGEMENT: Doorkeeper's prohibition and threatened hierarchy deter the man from entering.", .judgement⟩
        , ⟨"h_rules_opaque_or_secret", .rulesOpaqueOrSecret, ["vdg_ev1", "vdg_ev3"],
            "JUDGEMENT: Admission conditions are never stated; the door turns out to be private and unrepeatable.", .judgement⟩
        , ⟨"h_compliance_unrewarded", .complianceUnrewarded, ["vdg_ev2"],
            "JUDGEMENT: Doorkeeper explicitly takes every bribe solely so the man will not think he neglected anything.", .judgement⟩
        ]
      mappingStatus := .judgement
      identificationStatus := .conjecture }
  work_id_matches := rfl
  mapping_is_judgement := rfl
  identification_is_conjecture := rfl
  bindings_are_judgement := by
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl <;> rfl
  mapping_covers := rfl
  matcher_verifies := rfl
  conclusion := overrideWithoutCode_proved

/-- **Certified Reading 2.2:** *Vor dem Gesetz* → `AuthorityGradientTrap`. -/
def vorDemGesetz_reading_authorityGradientTrap : CertifiedReading AuthorityGradientTrapConclusion where
  work := vorDemGesetzWork
  mapping :=
    { workId := "vor_dem_gesetz"
      structureId := .authorityGradientTrap
      bindings :=
        [ ⟨"h_steep_authority_gradient", .steepAuthorityGradient, ["vdg_ev1"],
            "JUDGEMENT: Graded doorkeepers from hall to hall establish an overwhelming authority gradient.", .judgement⟩
        , ⟨"h_single_cut_biases_judgement", .singleCutBiasesJudgement, ["vdg_ev3"],
            "JUDGEMENT: The priest's commentary traps K. inside unchangeable official exegesis.", .judgement⟩
        ]
      mappingStatus := .judgement
      identificationStatus := .conjecture }
  work_id_matches := rfl
  mapping_is_judgement := rfl
  identification_is_conjecture := rfl
  bindings_are_judgement := by
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> rfl
  mapping_covers := rfl
  matcher_verifies := rfl
  conclusion := authorityGradientTrap_proved

/-- **Concrete Disagreement Localization on *Vor dem Gesetz*:**
A critic who reads the open gate (*"Da das Tor zum Gesetz offensteht wie immer"*) as
evidence that walking through would have worked — thereby refuting `h_compliance_unrewarded` —
deterministically flips `OverrideWithoutCode` from `.matched` to `.refuted`, while leaving
`overrideWithoutCode_proved` intact. -/
theorem vorDemGesetz_disagreement_localizes_on_compliance :
    let criticEvent : WorkEvent :=
      { eventId := "vdg_critic_open_gate"
        passageRef := "Vor dem Gesetz (offenes Tor)"
        summary := "Critic reading: the gate stood open; bold entry might have changed the outcome."
        asserted := []
        refuted := [.complianceUnrewarded]
        epistemicStatus := .conjecture }
    matchStructure vorDemGesetzWork .overrideWithoutCode = .matched ∧
      matchStructure { vorDemGesetzWork with events := criticEvent :: vorDemGesetzWork.events }
        .overrideWithoutCode = .refuted :=
  ⟨rfl, rfl⟩

/-! =========================================================================
    TRIAL 3: Book of Revelation (World English Bible, Public Domain)
    ========================================================================= -/

/-- **CONJECTURE:** Encoded event list for the Book of Revelation (World English Bible,
Public Domain). -/
def revelationWork : EncodedWork where
  workId := "book_of_revelation"
  title := "Book of Revelation (World English Bible)"
  licenceSummary := "Public Domain (World English Bible, bible-api.com/?translation=web)"
  events :=
    [ { eventId := "rev_ev1"
        passageRef := "Revelation 6:9-10"
        summary := "Souls of slain witnesses beneath the altar defer blood vengeance to the sovereign heavenly tribunal."
        asserted := [.enforcementTierShifted, .demandConservedAcrossShift, .tierViolenceRateOrdered,
          .visibleStigmatisedGroup, .necessaryFunctionOrCrisis, .disproportionateBurdenOnGroup]
        refuted := [.weakOrAbsentCentralEnforcement]
        epistemicStatus := .conjecture }
    , { eventId := "rev_ev2"
        passageRef := "Revelation 13:16-17"
        summary := "The Beast forces a uniform mark on all small and great, barring anyone without it from buying or selling."
        asserted := [.costlySignalDisplayed, .signalMandatedUniformly, .costExternalizedToSubjects,
          .finiteCodeEnforced, .overrideRemoved]
        refuted := []
        epistemicStatus := .conjecture }
    , { eventId := "rev_ev3"
        passageRef := "Revelation 18:11-13, 18:24"
        summary := "Babylon's imperial ledger commodifies even 'people's bodies and souls' and sheds the blood of witnesses."
        asserted := [.debtQuantifiedAndEnforced, .unresetAccumulationRuin,
          .moralComplexityExceedsCode, .disproportionateBurdenOnGroup]
        refuted := []
        epistemicStatus := .conjecture }
    , { eventId := "rev_ev4"
        passageRef := "Revelation 20:12"
        summary := "Books are opened before the throne and every dead person is judged directly from the written record."
        asserted := [.individualVerdictIssued, .auditOrPersonalAccountability]
        refuted := [.delegatedWithDeniability, .rulesOpaqueOrSecret]
        epistemicStatus := .conjecture }
    , { eventId := "rev_ev5"
        passageRef := "Revelation 21:1, 21:4-5"
        summary := "A new heaven and new earth replace the passed-away first order ('Behold, I am making all things new')."
        asserted := [.periodicOrHardshipRelease, .worldConditionDrifted, .informalWorkaroundOrReset]
        refuted := []
        epistemicStatus := .conjecture }
    ]

/-- Exact deterministic matcher partition for the Book of Revelation:
* **Matched (5):** `StrictRuleNoOverride`, `EnforcementRelocated`, `DebtWithRelease`,
  `Scapegoat`, `VoluntarySignalVsMandate`.
* **Refuted (3):** `HonourPredicate`, `OverrideWithoutCode`, `VetoWithAccountability`.
* **Undetermined / found nothing (6):** `CodeOutlivesWorld`, `ReadoutBanNoticing`,
  `AuthorityGradientTrap`, `EscalationHardStop`, `DisclosureOverTaboo`,
  `PedagogicalProjectionLadder`. -/
theorem revelation_matcher_partition :
    matchedStructures revelationWork =
        [.strictRuleNoOverride, .enforcementRelocated, .debtWithRelease,
         .scapegoat, .voluntarySignalVsMandate] ∧
      refutedStructures revelationWork =
        [.honourPredicate, .overrideWithoutCode, .vetoWithAccountability] ∧
      undeterminedStructures revelationWork =
        [.codeOutlivesWorld, .readoutBanNoticing, .authorityGradientTrap,
         .escalationHardStop, .disclosureOverTaboo, .pedagogicalProjectionLadder] :=
  ⟨rfl, rfl, rfl⟩

/-- **Certified Reading 3.1:** Book of Revelation → `StrictRuleNoOverride`. -/
def revelation_reading_strictRuleNoOverride : CertifiedReading StrictRuleNoOverrideConclusion where
  work := revelationWork
  mapping :=
    { workId := "book_of_revelation"
      structureId := .strictRuleNoOverride
      bindings :=
        [ ⟨"h_finite_code_enforced", .finiteCodeEnforced, ["rev_ev2"],
            "JUDGEMENT: Rev 13:16-17 enforces a binary mark criterion for all commerce.", .judgement⟩
        , ⟨"h_override_removed", .overrideRemoved, ["rev_ev2"],
            "JUDGEMENT: No exception is allowed to buy or sell without the Beast's mark.", .judgement⟩
        , ⟨"h_moral_complexity_exceeds_code", .moralComplexityExceedsCode, ["rev_ev3"],
            "JUDGEMENT: Rev 18:13 exposes the moral outrage of reducing 'people's bodies and souls' to cargo.", .judgement⟩
        ]
      mappingStatus := .judgement
      identificationStatus := .conjecture }
  work_id_matches := rfl
  mapping_is_judgement := rfl
  identification_is_conjecture := rfl
  bindings_are_judgement := by
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl <;> rfl
  mapping_covers := rfl
  matcher_verifies := rfl
  conclusion := strictRuleNoOverride_proved

/-- **Certified Reading 3.2:** Book of Revelation → `EnforcementRelocated`. -/
def revelation_reading_enforcementRelocated : CertifiedReading EnforcementRelocatedConclusion where
  work := revelationWork
  mapping :=
    { workId := "book_of_revelation"
      structureId := .enforcementRelocated
      bindings :=
        [ ⟨"h_enforcement_tier_shifted", .enforcementTierShifted, ["rev_ev1"],
            "JUDGEMENT: Rev 6:9-10 transfers blood vengeance from earthly retaliation to the heavenly court.", .judgement⟩
        , ⟨"h_demand_conserved", .demandConservedAcrossShift, ["rev_ev1"],
            "JUDGEMENT: The cry for justice persists undiminished beneath the altar until adjudicated.", .judgement⟩
        , ⟨"h_tier_violence_ordered", .tierViolenceRateOrdered, ["rev_ev1"],
            "JUDGEMENT: Earthly imperial slaughter is contrasted with righteous sovereign adjudication.", .judgement⟩
        ]
      mappingStatus := .judgement
      identificationStatus := .conjecture }
  work_id_matches := rfl
  mapping_is_judgement := rfl
  identification_is_conjecture := rfl
  bindings_are_judgement := by
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl <;> rfl
  mapping_covers := rfl
  matcher_verifies := rfl
  conclusion := enforcementRelocated_proved

/-- **Certified Reading 3.3:** Book of Revelation → `DebtWithRelease`. -/
def revelation_reading_debtWithRelease : CertifiedReading DebtWithReleaseConclusion where
  work := revelationWork
  mapping :=
    { workId := "book_of_revelation"
      structureId := .debtWithRelease
      bindings :=
        [ ⟨"h_debt_quantified", .debtQuantifiedAndEnforced, ["rev_ev3"],
            "JUDGEMENT: Rev 18:11-13 depicts Babylon's mercantile ledger pricing even human bodies and souls.", .judgement⟩
        , ⟨"h_periodic_or_hardship_release", .periodicOrHardshipRelease, ["rev_ev5"],
            "JUDGEMENT: Rev 21:1-5 proclaims the comprehensive renewal wiping away the first order.", .judgement⟩
        , ⟨"h_unreset_accumulation_ruin", .unresetAccumulationRuin, ["rev_ev3"],
            "JUDGEMENT: Babylon's unchecked mercantile accumulation ends in catastrophic ruin.", .judgement⟩
        ]
      mappingStatus := .judgement
      identificationStatus := .conjecture }
  work_id_matches := rfl
  mapping_is_judgement := rfl
  identification_is_conjecture := rfl
  bindings_are_judgement := by
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl <;> rfl
  mapping_covers := rfl
  matcher_verifies := rfl
  conclusion := debtWithRelease_proved

/-- **Certified Reading 3.4:** Book of Revelation → `Scapegoat`. -/
def revelation_reading_scapegoat : CertifiedReading ScapegoatConclusion where
  work := revelationWork
  mapping :=
    { workId := "book_of_revelation"
      structureId := .scapegoat
      bindings :=
        [ ⟨"h_visible_stigmatised_group", .visibleStigmatisedGroup, ["rev_ev1"],
            "JUDGEMENT: Slain witnesses are singled out visibly by their testimony of the Lamb.", .judgement⟩
        , ⟨"h_necessary_function_or_crisis", .necessaryFunctionOrCrisis, ["rev_ev1"],
            "JUDGEMENT: Imperial crisis and moral witness persist throughout the tribulation.", .judgement⟩
        , ⟨"h_disproportionate_burden", .disproportionateBurdenOnGroup, ["rev_ev1", "rev_ev3"],
            "JUDGEMENT: Martyrs and saints absorb lethal imperial persecution in Babylon.", .judgement⟩
        ]
      mappingStatus := .judgement
      identificationStatus := .conjecture }
  work_id_matches := rfl
  mapping_is_judgement := rfl
  identification_is_conjecture := rfl
  bindings_are_judgement := by
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl <;> rfl
  mapping_covers := rfl
  matcher_verifies := rfl
  conclusion := scapegoat_proved

/-- **Certified Reading 3.5:** Book of Revelation → `VoluntarySignalVsMandate`. -/
def revelation_reading_voluntarySignalVsMandate :
    CertifiedReading VoluntarySignalVsMandateConclusion where
  work := revelationWork
  mapping :=
    { workId := "book_of_revelation"
      structureId := .voluntarySignalVsMandate
      bindings :=
        [ ⟨"h_costly_signal_displayed", .costlySignalDisplayed, ["rev_ev2"],
            "JUDGEMENT: Allegiance is displayed visibly as a mark on hand or forehead.", .judgement⟩
        , ⟨"h_signal_mandated_uniformly", .signalMandatedUniformly, ["rev_ev2"],
            "JUDGEMENT: Rev 13:16 forces the mark uniformly on small and great, rich and poor, free and slave.", .judgement⟩
        , ⟨"h_cost_externalized_to_subjects", .costExternalizedToSubjects, ["rev_ev2"],
            "JUDGEMENT: Rev 13:17 externalizes total economic exclusion onto non-compliant subjects.", .judgement⟩
        ]
      mappingStatus := .judgement
      identificationStatus := .conjecture }
  work_id_matches := rfl
  mapping_is_judgement := rfl
  identification_is_conjecture := rfl
  bindings_are_judgement := by
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl <;> rfl
  mapping_covers := rfl
  matcher_verifies := rfl
  conclusion := voluntarySignalVsMandate_proved

/-! =========================================================================
    TRIAL 4: Zhuangzi (James Legge 1891, Sacred Books of the East 39–40, PD)
    ========================================================================= -/

/-- **CONJECTURE:** Encoded event list for Zhuangzi (*The Writings of Kwang-dze*, James
Legge translation, 1891, *Sacred Books of the East* Vols. 39–40, Public Domain). -/
def zhuangziWork : EncodedWork where
  workId := "zhuangzi_legge"
  title := "Zhuangzi (The Writings of Kwang-dze, trans. James Legge 1891)"
  licenceSummary := "Public Domain (James Legge 1891, Sacred Books of the East Vols. 39-40, Internet Archive)"
  events :=
    [ { eventId := "zz_ev1"
        passageRef := "Book III (Yang Shăng Kû: Cook Ting)"
        summary := "The cook carves an ox effortlessly by moving through natural hollows beyond any fixed technique."
        asserted := [.moralComplexityExceedsCode]
        refuted := []
        epistemicStatus := .conjecture }
    , { eventId := "zz_ev2"
        passageRef := "Book X (Khü Khieh: Rifling Trunks) & Book XI"
        summary := "He who steals a girdle-hook dies while he who steals a state becomes prince; sectarian codes bind the weak."
        asserted := [.finiteCodeEnforced, .overrideRemoved,
          .steepAuthorityGradient, .singleCutBiasesJudgement]
        refuted := []
        epistemicStatus := .conjecture }
    , { eventId := "zz_ev3"
        passageRef := "Book XIII (Wheelwright Phien) & Book XIV (Grass-dogs)"
        summary := "Sages' books are 'dregs and sediments of those old men'; reusing ancient ritual grass-dogs brings nightmares."
        asserted := [.archaicCodePreserved, .worldConditionDrifted, .informalWorkaroundOrReset]
        refuted := []
        epistemicStatus := .conjecture }
    , { eventId := "zz_ev4"
        passageRef := "Book XVII (Khiû Shui: Autumn Floods)"
        summary := "A frog in a well cannot speak of the sea; a scholar of limited views is confined by received teachings."
        asserted := [.informativeFeatureSuppressed, .capabilityOrTruthDegraded]
        refuted := []
        epistemicStatus := .conjecture }
    , { eventId := "zz_ev5"
        passageRef := "Book XXVI (Wâi Wû: Fishing-stakes and Snares)"
        summary := "Fishing-stakes and snares are forgotten once fish and hares are caught; words are forgotten once ideas are grasped."
        asserted := [.finiteTeachingAsRaft, .attachmentToFormRejected]
        refuted := [.silentCatastrophicIrreversibleHarm]
        epistemicStatus := .conjecture }
    ]

/-- Exact deterministic matcher partition for Zhuangzi (Legge 1891):
* **Matched (5):** `StrictRuleNoOverride`, `CodeOutlivesWorld`, `ReadoutBanNoticing`,
  `AuthorityGradientTrap`, `PedagogicalProjectionLadder`.
* **Refuted (1):** `EscalationHardStop`.
* **Undetermined / found nothing (8):** `EnforcementRelocated`, `DebtWithRelease`,
  `Scapegoat`, `HonourPredicate`, `OverrideWithoutCode`, `VoluntarySignalVsMandate`,
  `VetoWithAccountability`, `DisclosureOverTaboo`. -/
theorem zhuangzi_matcher_partition :
    matchedStructures zhuangziWork =
        [.strictRuleNoOverride, .codeOutlivesWorld, .readoutBanNoticing,
         .authorityGradientTrap, .pedagogicalProjectionLadder] ∧
      refutedStructures zhuangziWork = [.escalationHardStop] ∧
      undeterminedStructures zhuangziWork =
        [.enforcementRelocated, .debtWithRelease, .scapegoat, .honourPredicate,
         .overrideWithoutCode, .voluntarySignalVsMandate, .vetoWithAccountability,
         .disclosureOverTaboo] :=
  ⟨rfl, rfl, rfl⟩

/-- **Certified Reading 4.1:** Zhuangzi → `StrictRuleNoOverride`. -/
def zhuangzi_reading_strictRuleNoOverride : CertifiedReading StrictRuleNoOverrideConclusion where
  work := zhuangziWork
  mapping :=
    { workId := "zhuangzi_legge"
      structureId := .strictRuleNoOverride
      bindings :=
        [ ⟨"h_finite_code_enforced", .finiteCodeEnforced, ["zz_ev2"],
            "JUDGEMENT: Book X depicts rigid penal codes and weights/measures enforced mechanically.", .judgement⟩
        , ⟨"h_override_removed", .overrideRemoved, ["zz_ev2"],
            "JUDGEMENT: Petty theft of a hook triggers inflexible execution without contextual override.", .judgement⟩
        , ⟨"h_moral_complexity_exceeds_code", .moralComplexityExceedsCode, ["zz_ev1"],
            "JUDGEMENT: Cook Ting's living mastery of the ox's anatomy exceeds any finite rule set.", .judgement⟩
        ]
      mappingStatus := .judgement
      identificationStatus := .conjecture }
  work_id_matches := rfl
  mapping_is_judgement := rfl
  identification_is_conjecture := rfl
  bindings_are_judgement := by
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl <;> rfl
  mapping_covers := rfl
  matcher_verifies := rfl
  conclusion := strictRuleNoOverride_proved

/-- **Certified Reading 4.2:** Zhuangzi → `CodeOutlivesWorld`. -/
def zhuangzi_reading_codeOutlivesWorld : CertifiedReading CodeOutlivesWorldConclusion where
  work := zhuangziWork
  mapping :=
    { workId := "zhuangzi_legge"
      structureId := .codeOutlivesWorld
      bindings :=
        [ ⟨"h_archaic_code_preserved", .archaicCodePreserved, ["zz_ev3"],
            "JUDGEMENT: Ancient kings' rites and dead sages' books are preserved verbatim.", .judgement⟩
        , ⟨"h_world_condition_drifted", .worldConditionDrifted, ["zz_ev3"],
            "JUDGEMENT: The sacrifice has ended and historical conditions have shifted.", .judgement⟩
        , ⟨"h_informal_workaround_or_reset", .informalWorkaroundOrReset, ["zz_ev3"],
            "JUDGEMENT: Zhuangzi urges discarding used grass-dogs rather than sleeping under stale rites.", .judgement⟩
        ]
      mappingStatus := .judgement
      identificationStatus := .conjecture }
  work_id_matches := rfl
  mapping_is_judgement := rfl
  identification_is_conjecture := rfl
  bindings_are_judgement := by
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl <;> rfl
  mapping_covers := rfl
  matcher_verifies := rfl
  conclusion := codeOutlivesWorld_proved

/-- **Certified Reading 4.3:** Zhuangzi → `ReadoutBanNoticing`. -/
def zhuangzi_reading_readoutBanNoticing : CertifiedReading ReadoutBanNoticingConclusion where
  work := zhuangziWork
  mapping :=
    { workId := "zhuangzi_legge"
      structureId := .readoutBanNoticing
      bindings :=
        [ ⟨"h_informative_feature_suppressed", .informativeFeatureSuppressed, ["zz_ev4"],
            "JUDGEMENT: Book XVII's well-frog and narrow scholar exclude perspectives outside their hole or doctrine.", .judgement⟩
        , ⟨"h_capability_or_truth_degraded", .capabilityOrTruthDegraded, ["zz_ev4"],
            "JUDGEMENT: That bounded readout prevents apprehending the sea or the Tâo.", .judgement⟩
        ]
      mappingStatus := .judgement
      identificationStatus := .conjecture }
  work_id_matches := rfl
  mapping_is_judgement := rfl
  identification_is_conjecture := rfl
  bindings_are_judgement := by
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> rfl
  mapping_covers := rfl
  matcher_verifies := rfl
  conclusion := readoutBanNoticing_proved

/-- **Certified Reading 4.4:** Zhuangzi → `AuthorityGradientTrap`. -/
def zhuangzi_reading_authorityGradientTrap : CertifiedReading AuthorityGradientTrapConclusion where
  work := zhuangziWork
  mapping :=
    { workId := "zhuangzi_legge"
      structureId := .authorityGradientTrap
      bindings :=
        [ ⟨"h_steep_authority_gradient", .steepAuthorityGradient, ["zz_ev2"],
            "JUDGEMENT: Princely gates and orthodox schools monopolize sanctioned moral vocabulary.", .judgement⟩
        , ⟨"h_single_cut_biases_judgement", .singleCutBiasesJudgement, ["zz_ev2"],
            "JUDGEMENT: Rival Confucian and Mohist schools lock followers into mutual recrimination.", .judgement⟩
        ]
      mappingStatus := .judgement
      identificationStatus := .conjecture }
  work_id_matches := rfl
  mapping_is_judgement := rfl
  identification_is_conjecture := rfl
  bindings_are_judgement := by
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> rfl
  mapping_covers := rfl
  matcher_verifies := rfl
  conclusion := authorityGradientTrap_proved

/-- **Certified Reading 4.5:** Zhuangzi → `PedagogicalProjectionLadder`. -/
def zhuangzi_reading_pedagogicalProjectionLadder :
    CertifiedReading PedagogicalProjectionLadderConclusion where
  work := zhuangziWork
  mapping :=
    { workId := "zhuangzi_legge"
      structureId := .pedagogicalProjectionLadder
      bindings :=
        [ ⟨"h_finite_teaching_as_raft", .finiteTeachingAsRaft, ["zz_ev5"],
            "JUDGEMENT: Book XXVI explicitly likens words to fishing-stakes and hare-snares used to catch meaning.", .judgement⟩
        , ⟨"h_attachment_to_form_rejected", .attachmentToFormRejected, ["zz_ev5"],
            "JUDGEMENT: Once the idea is apprehended, clinging to the words is rejected ('forget the words').", .judgement⟩
        ]
      mappingStatus := .judgement
      identificationStatus := .conjecture }
  work_id_matches := rfl
  mapping_is_judgement := rfl
  identification_is_conjecture := rfl
  bindings_are_judgement := by
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> rfl
  mapping_covers := rfl
  matcher_verifies := rfl
  conclusion := pedagogicalProjectionLadder_proved

/-! =========================================================================
    TRIAL 5: William Blake, *The Marriage of Heaven and Hell* (1790–1793, PD)
    ========================================================================= -/

/-- **CONJECTURE:** Encoded event list for William Blake's *The Marriage of Heaven and Hell*
(1790–1793, Public Domain, Project Gutenberg #45315). -/
def blakeMarriageWork : EncodedWork where
  workId := "marriage_of_heaven_and_hell"
  title := "William Blake, The Marriage of Heaven and Hell (1790-1793)"
  licenceSummary := "Public Domain (1790-1793 English original, Project Gutenberg #45315)"
  events :=
    [ { eventId := "mhh_ev1"
        passageRef := "Plate 3 (Without Contraries)"
        summary := "'Without contraries is no progression': single-axis passivity distorts human existence."
        asserted := [.singleCutBiasesJudgement, .moralComplexityExceedsCode]
        refuted := []
        epistemicStatus := .conjecture }
    , { eventId := "mhh_ev2"
        passageRef := "Plates 8 & 24 (Proverbs of Hell / One Law)"
        summary := "'Prisons are built with stones of law' and 'One law for the lion and ox is Oppression.'"
        asserted := [.finiteCodeEnforced, .overrideRemoved]
        refuted := []
        epistemicStatus := .conjecture }
    , { eventId := "mhh_ev3"
        passageRef := "Plate 11 (The Ancient Poets and Priesthood)"
        summary := "Priesthood abstracts living poetic myths into rigid divine commands, forgetting deities reside in the human breast."
        asserted := [.archaicCodePreserved, .worldConditionDrifted, .informalWorkaroundOrReset,
          .steepAuthorityGradient, .finiteTeachingAsRaft, .attachmentToFormRejected]
        refuted := []
        epistemicStatus := .conjecture }
    , { eventId := "mhh_ev4"
        passageRef := "Plate 14 (Doors of Perception)"
        summary := "Man has closed himself up to view the infinite through 'narrow chinks of his cavern'."
        asserted := [.informativeFeatureSuppressed, .capabilityOrTruthDegraded]
        refuted := [.honestDisclosureWithChoice]
        epistemicStatus := .conjecture }
    ]

/-- Exact deterministic matcher partition for Blake's *The Marriage of Heaven and Hell*:
* **Matched (5):** `StrictRuleNoOverride`, `CodeOutlivesWorld`, `ReadoutBanNoticing`,
  `AuthorityGradientTrap`, `PedagogicalProjectionLadder`.
* **Refuted (1):** `DisclosureOverTaboo`.
* **Undetermined / found nothing (8):** `EnforcementRelocated`, `DebtWithRelease`,
  `Scapegoat`, `HonourPredicate`, `OverrideWithoutCode`, `VoluntarySignalVsMandate`,
  `VetoWithAccountability`, `EscalationHardStop`. -/
theorem blake_matcher_partition :
    matchedStructures blakeMarriageWork =
        [.strictRuleNoOverride, .codeOutlivesWorld, .readoutBanNoticing,
         .authorityGradientTrap, .pedagogicalProjectionLadder] ∧
      refutedStructures blakeMarriageWork = [.disclosureOverTaboo] ∧
      undeterminedStructures blakeMarriageWork =
        [.enforcementRelocated, .debtWithRelease, .scapegoat, .honourPredicate,
         .overrideWithoutCode, .voluntarySignalVsMandate, .vetoWithAccountability,
         .escalationHardStop] :=
  ⟨rfl, rfl, rfl⟩

/-- **Certified Reading 5.1:** *The Marriage of Heaven and Hell* → `StrictRuleNoOverride`. -/
def blake_reading_strictRuleNoOverride : CertifiedReading StrictRuleNoOverrideConclusion where
  work := blakeMarriageWork
  mapping :=
    { workId := "marriage_of_heaven_and_hell"
      structureId := .strictRuleNoOverride
      bindings :=
        [ ⟨"h_finite_code_enforced", .finiteCodeEnforced, ["mhh_ev2"],
            "JUDGEMENT: Plate 24 names uniform statutory law applied across unlike beings ('lion and ox').", .judgement⟩
        , ⟨"h_override_removed", .overrideRemoved, ["mhh_ev2"],
            "JUDGEMENT: Enforcing one unyielding law without exception produces 'Oppression' and 'Prisons'.", .judgement⟩
        , ⟨"h_moral_complexity_exceeds_code", .moralComplexityExceedsCode, ["mhh_ev1"],
            "JUDGEMENT: Plate 3 grounds human existence in living contraries exceeding passive rule-obedience.", .judgement⟩
        ]
      mappingStatus := .judgement
      identificationStatus := .conjecture }
  work_id_matches := rfl
  mapping_is_judgement := rfl
  identification_is_conjecture := rfl
  bindings_are_judgement := by
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl <;> rfl
  mapping_covers := rfl
  matcher_verifies := rfl
  conclusion := strictRuleNoOverride_proved

/-- **Certified Reading 5.2:** *The Marriage of Heaven and Hell* → `CodeOutlivesWorld`. -/
def blake_reading_codeOutlivesWorld : CertifiedReading CodeOutlivesWorldConclusion where
  work := blakeMarriageWork
  mapping :=
    { workId := "marriage_of_heaven_and_hell"
      structureId := .codeOutlivesWorld
      bindings :=
        [ ⟨"h_archaic_code_preserved", .archaicCodePreserved, ["mhh_ev3"],
            "JUDGEMENT: Plate 11 describes Priesthood freezing ancient poetic tales into fixed forms of worship.", .judgement⟩
        , ⟨"h_world_condition_drifted", .worldConditionDrifted, ["mhh_ev3"],
            "JUDGEMENT: The living poetic world that generated those forms has been forgotten.", .judgement⟩
        , ⟨"h_informal_workaround_or_reset", .informalWorkaroundOrReset, ["mhh_ev3"],
            "JUDGEMENT: Blake's prophetic contraries break the frozen system to recover living origin.", .judgement⟩
        ]
      mappingStatus := .judgement
      identificationStatus := .conjecture }
  work_id_matches := rfl
  mapping_is_judgement := rfl
  identification_is_conjecture := rfl
  bindings_are_judgement := by
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl <;> rfl
  mapping_covers := rfl
  matcher_verifies := rfl
  conclusion := codeOutlivesWorld_proved

/-- **Certified Reading 5.3:** *The Marriage of Heaven and Hell* → `ReadoutBanNoticing`. -/
def blake_reading_readoutBanNoticing : CertifiedReading ReadoutBanNoticingConclusion where
  work := blakeMarriageWork
  mapping :=
    { workId := "marriage_of_heaven_and_hell"
      structureId := .readoutBanNoticing
      bindings :=
        [ ⟨"h_informative_feature_suppressed", .informativeFeatureSuppressed, ["mhh_ev4"],
            "JUDGEMENT: Plate 14 describes perception restricted to 'narrow chinks of his cavern'.", .judgement⟩
        , ⟨"h_capability_or_truth_degraded", .capabilityOrTruthDegraded, ["mhh_ev4"],
            "JUDGEMENT: Narrowing the doors of perception hides the infinite reality of things as they are.", .judgement⟩
        ]
      mappingStatus := .judgement
      identificationStatus := .conjecture }
  work_id_matches := rfl
  mapping_is_judgement := rfl
  identification_is_conjecture := rfl
  bindings_are_judgement := by
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> rfl
  mapping_covers := rfl
  matcher_verifies := rfl
  conclusion := readoutBanNoticing_proved

/-- **Certified Reading 5.4:** *The Marriage of Heaven and Hell* → `AuthorityGradientTrap`. -/
def blake_reading_authorityGradientTrap : CertifiedReading AuthorityGradientTrapConclusion where
  work := blakeMarriageWork
  mapping :=
    { workId := "marriage_of_heaven_and_hell"
      structureId := .authorityGradientTrap
      bindings :=
        [ ⟨"h_steep_authority_gradient", .steepAuthorityGradient, ["mhh_ev3"],
            "JUDGEMENT: Priesthood claims divine command to elevate a single system over poetic perception.", .judgement⟩
        , ⟨"h_single_cut_biases_judgement", .singleCutBiasesJudgement, ["mhh_ev1"],
            "JUDGEMENT: Suppressing contraries traps reason inside one passive biased cut.", .judgement⟩
        ]
      mappingStatus := .judgement
      identificationStatus := .conjecture }
  work_id_matches := rfl
  mapping_is_judgement := rfl
  identification_is_conjecture := rfl
  bindings_are_judgement := by
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> rfl
  mapping_covers := rfl
  matcher_verifies := rfl
  conclusion := authorityGradientTrap_proved

/-- **Certified Reading 5.5:** *The Marriage of Heaven and Hell* → `PedagogicalProjectionLadder`. -/
def blake_reading_pedagogicalProjectionLadder :
    CertifiedReading PedagogicalProjectionLadderConclusion where
  work := blakeMarriageWork
  mapping :=
    { workId := "marriage_of_heaven_and_hell"
      structureId := .pedagogicalProjectionLadder
      bindings :=
        [ ⟨"h_finite_teaching_as_raft", .finiteTeachingAsRaft, ["mhh_ev3"],
            "JUDGEMENT: Ancient poetic figures serve as imaginative projections of living perception.", .judgement⟩
        , ⟨"h_attachment_to_form_rejected", .attachmentToFormRejected, ["mhh_ev3"],
            "JUDGEMENT: Mistaking abstracted forms of worship for autonomous external deities is rejected.", .judgement⟩
        ]
      mappingStatus := .judgement
      identificationStatus := .conjecture }
  work_id_matches := rfl
  mapping_is_judgement := rfl
  identification_is_conjecture := rfl
  bindings_are_judgement := by
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> rfl
  mapping_covers := rfl
  matcher_verifies := rfl
  conclusion := pedagogicalProjectionLadder_proved

/-! =========================================================================
    CROSS-OPAQUE-WORK STRUCTURAL UNIFICATION & EPISTEMIC AUDIT
    ========================================================================= -/

/-- **Cross-Tradition Structural Isomorphism Discovered by the Matcher:**
Zhuangzi (3rd c. BCE China, Legge 1891) and William Blake's *The Marriage of Heaven and Hell*
(1790–1793 London) match the *exact same* five catalogue structures, while Kafka's
*Der Process* and *Vor dem Gesetz* share `OverrideWithoutCode` and `AuthorityGradientTrap`
(and both refute `StrictRuleNoOverride`), and the Book of Revelation refutes
`OverrideWithoutCode` while matching `VoluntarySignalVsMandate`, `Scapegoat`,
`DebtWithRelease`, `EnforcementRelocated`, and `StrictRuleNoOverride`. -/
theorem opaque_trials_cross_work_discovery :
    matchedStructures zhuangziWork = matchedStructures blakeMarriageWork ∧
      (∀ sid ∈ matchedStructures vorDemGesetzWork, sid ∈ matchedStructures derProcessWork) ∧
      matchStructure derProcessWork .overrideWithoutCode = .matched ∧
      matchStructure revelationWork .overrideWithoutCode = .refuted ∧
      matchStructure revelationWork .strictRuleNoOverride = .matched ∧
      matchStructure derProcessWork .strictRuleNoOverride = .refuted := by
  refine ⟨rfl, ?_, rfl, rfl, rfl, rfl⟩
  intro sid hsid
  change sid ∈ [StructureId.overrideWithoutCode, StructureId.authorityGradientTrap] at hsid
  change sid ∈ [StructureId.overrideWithoutCode, StructureId.readoutBanNoticing,
    StructureId.authorityGradientTrap]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hsid ⊢
  rcases hsid with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inr rfl)

/-- All five opaque trial works in canonical order. -/
def allOpaqueTrialWorks : List EncodedWork :=
  [derProcessWork, vorDemGesetzWork, revelationWork, zhuangziWork, blakeMarriageWork]

/-- **Epistemic Discipline Audit (Opaque Trials):**
Every encoded event across all five opaque trial works is tagged `ClaimStatus.conjecture`. -/
theorem all_opaque_trial_events_conjecture :
    ∀ w ∈ allOpaqueTrialWorks, ∀ e ∈ w.events, e.epistemicStatus = .conjecture := by
  intro w hw e he
  simp only [allOpaqueTrialWorks, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl <;>
    · simp only [derProcessWork, vorDemGesetzWork, revelationWork, zhuangziWork, blakeMarriageWork,
        List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl <;> rfl

end

end FortyTwo.Catalogue.OpaqueTrials
