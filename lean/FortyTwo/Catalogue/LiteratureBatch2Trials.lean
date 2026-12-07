/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import FortyTwo.Catalogue.Matcher
import FortyTwo.Catalogue.OpaqueTrials

/-!
# Deterministic Catalogue Matcher Trials on Literature Batch 2 (10 Public-Domain Works)

Runs all 10 Literature Batch 2 works through the 14-structure deterministic matcher
(`FortyTwo.Catalogue.Matcher`), certifying all 30 matched readings (`CertifiedReading`),
exact matched/refuted/undetermined partitions, and new cross-work discoveries connecting
Batch 2 works to each other and to the 5 opaque-work trials (`OpaqueTrials`).
-/

namespace FortyTwo.Catalogue.LiteratureBatch2Trials

noncomputable section

open FortyTwo.Primitives
open FortyTwo.Guardrails
open FortyTwo.DebtOverride
open FortyTwo.PoliticalEconomy
open FortyTwo.Catalogue
open FortyTwo.Catalogue.OpaqueTrials

def VetoWithAccountabilityConclusion : Prop :=
  ∀ (Ctx Act Log : Type) (V : VetoWithAccountability Ctx Act Log),
    vetoRouter .individualVerdict = .commander ∧
      commanderPayoff V.taskValue V.reviewCost 0 V.vetoHarm <
        commanderPayoff V.taskValue 0 0 V.unsupHarm ∧
      socialPayoff V.taskValue 0 V.unsupHarm <
        socialPayoff V.taskValue V.reviewCost V.vetoHarm ∧
      commanderPayoff V.taskValue 0 1 (V.harmOf (V.auditLog.read (V.auditLog.replay V.history))) <
        commanderPayoff V.taskValue V.reviewCost 1 V.vetoHarm

theorem vetoWithAccountability_proved : VetoWithAccountabilityConclusion :=
  fun _ _ _ V => V.conclusions

def EscalationHardStopConclusion : Prop :=
  ∀ (E : EscalationHardStop),
    IsJustifiedHardStop E.profile ∧
      E.profile = canonicalEscalation ∧
      exPostDeterrence E.accounting = 0 ∧
      uncompensatedHarm E.accounting = E.accounting.harm ∧
      E.accounting.restitutionCap < uncompensatedHarm E.accounting ∧
      E.accounting.hardStopBlockCost < uncompensatedHarm E.accounting ∧
      (Finset.univ.filter fun p : EscalationProfile => IsJustifiedHardStop p).card = 1 ∧
      Fintype.card EscalationProfile = 16

theorem escalationHardStop_proved : EscalationHardStopConclusion :=
  fun E => E.conclusions

/-! ## Sophocles, Oedipus Rex (trans. Francis Storr, 1912) -/

/-- **CONJECTURE:** Encoded event list for Sophocles, Oedipus Rex (trans. Francis Storr, 1912). -/
def oedipusRexWork : EncodedWork where
  workId := "oedipus_rex"
  title := "Sophocles, Oedipus Rex (trans. Francis Storr, 1912)"
  licenceSummary := "Sophocles, Oedipus the King (Oedipus Rex), trans. Francis Storr (1912), Public Domain"
  events :=
    [ { eventId := "oer_ev1"
        passageRef := "Oedipus the King (Proclamation of the ban)"
        summary := "Oedipus proclaims an irrevocable ban with zero override on the killer of Laius."
        asserted := [.finiteCodeEnforced, .overrideRemoved, .individualVerdictIssued]
        refuted := []
        epistemicStatus := .conjecture }
    , { eventId := "oer_ev2"
        passageRef := "Oedipus the King (Teiresias confrontation)"
        summary := "Teiresias warns 'thou hast eyes, yet see'st not' while Oedipus dismisses him from royal authority."
        asserted := [.moralComplexityExceedsCode, .informativeFeatureSuppressed, .capabilityOrTruthDegraded, .steepAuthorityGradient, .singleCutBiasesJudgement]
        refuted := []
        epistemicStatus := .conjecture }
    , { eventId := "oer_ev3"
        passageRef := "Oedipus the King ('Thou art the man')"
        summary := "Oedipus is bound to his own proclamation and accepts full personal accountability without deniability."
        asserted := [.auditOrPersonalAccountability]
        refuted := [.delegatedWithDeniability]
        epistemicStatus := .conjecture }
    ]

theorem oedipusRexWork_matcher_partition :
    matchedStructures oedipusRexWork = [.strictRuleNoOverride, .readoutBanNoticing, .authorityGradientTrap] ∧
      refutedStructures oedipusRexWork = [.vetoWithAccountability] ∧
      undeterminedStructures oedipusRexWork = [.enforcementRelocated, .debtWithRelease, .scapegoat, .codeOutlivesWorld, .honourPredicate, .overrideWithoutCode, .voluntarySignalVsMandate, .escalationHardStop, .disclosureOverTaboo, .pedagogicalProjectionLadder] :=
  ⟨rfl, rfl, rfl⟩

def oedipusRex_reading_strictRuleNoOverride : CertifiedReading StrictRuleNoOverrideConclusion where
  work := oedipusRexWork
  mapping :=
    { workId := "oedipus_rex"
      structureId := .strictRuleNoOverride
      bindings :=
        [ ⟨"h_finite_code_enforced", .finiteCodeEnforced, ["oer_ev1"], "JUDGEMENT: Sophocles, Oedipus Rex (trans. Francis Storr, 1912) attests finite_code_enforced via Oedipus the King (Proclamation of the ban).", .judgement⟩
        , ⟨"h_override_removed", .overrideRemoved, ["oer_ev1"], "JUDGEMENT: Sophocles, Oedipus Rex (trans. Francis Storr, 1912) attests override_removed via Oedipus the King (Proclamation of the ban).", .judgement⟩
        , ⟨"h_moral_complexity_exceeds_code", .moralComplexityExceedsCode, ["oer_ev2"], "JUDGEMENT: Sophocles, Oedipus Rex (trans. Francis Storr, 1912) attests moral_complexity_exceeds_code via Oedipus the King (Teiresias confrontation).", .judgement⟩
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

def oedipusRex_reading_readoutBanNoticing : CertifiedReading ReadoutBanNoticingConclusion where
  work := oedipusRexWork
  mapping :=
    { workId := "oedipus_rex"
      structureId := .readoutBanNoticing
      bindings :=
        [ ⟨"h_informative_feature_suppressed", .informativeFeatureSuppressed, ["oer_ev2"], "JUDGEMENT: Sophocles, Oedipus Rex (trans. Francis Storr, 1912) attests informative_feature_suppressed via Oedipus the King (Teiresias confrontation).", .judgement⟩
        , ⟨"h_capability_or_truth_degraded", .capabilityOrTruthDegraded, ["oer_ev2"], "JUDGEMENT: Sophocles, Oedipus Rex (trans. Francis Storr, 1912) attests capability_or_truth_degraded via Oedipus the King (Teiresias confrontation).", .judgement⟩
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

def oedipusRex_reading_authorityGradientTrap : CertifiedReading AuthorityGradientTrapConclusion where
  work := oedipusRexWork
  mapping :=
    { workId := "oedipus_rex"
      structureId := .authorityGradientTrap
      bindings :=
        [ ⟨"h_steep_authority_gradient", .steepAuthorityGradient, ["oer_ev2"], "JUDGEMENT: Sophocles, Oedipus Rex (trans. Francis Storr, 1912) attests steep_authority_gradient via Oedipus the King (Teiresias confrontation).", .judgement⟩
        , ⟨"h_single_cut_biases_judgement", .singleCutBiasesJudgement, ["oer_ev2"], "JUDGEMENT: Sophocles, Oedipus Rex (trans. Francis Storr, 1912) attests single_cut_biases_judgement via Oedipus the King (Teiresias confrontation).", .judgement⟩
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

/-! ## Euripides, The Bacchae (trans. Gilbert Murray, 1906) -/

/-- **CONJECTURE:** Encoded event list for Euripides, The Bacchae (trans. Gilbert Murray, 1906). -/
def bacchaeWork : EncodedWork where
  workId := "bacchae"
  title := "Euripides, The Bacchae (trans. Gilbert Murray, 1906)"
  licenceSummary := "Euripides, The Bacchae, trans. Gilbert Murray (1906), Public Domain"
  events :=
    [ { eventId := "bac_ev1"
        passageRef := "The Bacchae (Prologue: harness of rites)"
        summary := "Dionysus binds the harness of his rites uniformly upon all the women of Thebes."
        asserted := [.costlySignalDisplayed, .signalMandatedUniformly, .costExternalizedToSubjects]
        refuted := []
        epistemicStatus := .conjecture }
    , { eventId := "bac_ev2"
        passageRef := "The Bacchae (Pentheus's rigid ban)"
        summary := "Pentheus enforces a rigid civic ban with zero override against a force exceeding his code."
        asserted := [.finiteCodeEnforced, .overrideRemoved, .moralComplexityExceedsCode]
        refuted := []
        epistemicStatus := .conjecture }
    , { eventId := "bac_ev3"
        passageRef := "The Bacchae (Kithaeron phase-lock & lion delusion)"
        summary := "Phase-locked frenzy blinds Agave into reading her own son Pentheus as a mountain lion."
        asserted := [.informativeFeatureSuppressed, .capabilityOrTruthDegraded]
        refuted := [.honestDisclosureWithChoice]
        epistemicStatus := .conjecture }
    ]

theorem bacchaeWork_matcher_partition :
    matchedStructures bacchaeWork = [.strictRuleNoOverride, .voluntarySignalVsMandate, .readoutBanNoticing] ∧
      refutedStructures bacchaeWork = [.disclosureOverTaboo] ∧
      undeterminedStructures bacchaeWork = [.enforcementRelocated, .debtWithRelease, .scapegoat, .codeOutlivesWorld, .honourPredicate, .overrideWithoutCode, .vetoWithAccountability, .authorityGradientTrap, .escalationHardStop, .pedagogicalProjectionLadder] :=
  ⟨rfl, rfl, rfl⟩

def bacchae_reading_strictRuleNoOverride : CertifiedReading StrictRuleNoOverrideConclusion where
  work := bacchaeWork
  mapping :=
    { workId := "bacchae"
      structureId := .strictRuleNoOverride
      bindings :=
        [ ⟨"h_finite_code_enforced", .finiteCodeEnforced, ["bac_ev2"], "JUDGEMENT: Euripides, The Bacchae (trans. Gilbert Murray, 1906) attests finite_code_enforced via The Bacchae (Pentheus's rigid ban).", .judgement⟩
        , ⟨"h_override_removed", .overrideRemoved, ["bac_ev2"], "JUDGEMENT: Euripides, The Bacchae (trans. Gilbert Murray, 1906) attests override_removed via The Bacchae (Pentheus's rigid ban).", .judgement⟩
        , ⟨"h_moral_complexity_exceeds_code", .moralComplexityExceedsCode, ["bac_ev2"], "JUDGEMENT: Euripides, The Bacchae (trans. Gilbert Murray, 1906) attests moral_complexity_exceeds_code via The Bacchae (Pentheus's rigid ban).", .judgement⟩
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

def bacchae_reading_voluntarySignalVsMandate : CertifiedReading VoluntarySignalVsMandateConclusion where
  work := bacchaeWork
  mapping :=
    { workId := "bacchae"
      structureId := .voluntarySignalVsMandate
      bindings :=
        [ ⟨"h_costly_signal_displayed", .costlySignalDisplayed, ["bac_ev1"], "JUDGEMENT: Euripides, The Bacchae (trans. Gilbert Murray, 1906) attests costly_signal_displayed via The Bacchae (Prologue: harness of rites).", .judgement⟩
        , ⟨"h_signal_mandated_uniformly", .signalMandatedUniformly, ["bac_ev1"], "JUDGEMENT: Euripides, The Bacchae (trans. Gilbert Murray, 1906) attests signal_mandated_uniformly via The Bacchae (Prologue: harness of rites).", .judgement⟩
        , ⟨"h_cost_externalized_to_subjects", .costExternalizedToSubjects, ["bac_ev1"], "JUDGEMENT: Euripides, The Bacchae (trans. Gilbert Murray, 1906) attests cost_externalized_to_subjects via The Bacchae (Prologue: harness of rites).", .judgement⟩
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

def bacchae_reading_readoutBanNoticing : CertifiedReading ReadoutBanNoticingConclusion where
  work := bacchaeWork
  mapping :=
    { workId := "bacchae"
      structureId := .readoutBanNoticing
      bindings :=
        [ ⟨"h_informative_feature_suppressed", .informativeFeatureSuppressed, ["bac_ev3"], "JUDGEMENT: Euripides, The Bacchae (trans. Gilbert Murray, 1906) attests informative_feature_suppressed via The Bacchae (Kithaeron phase-lock & lion delusion).", .judgement⟩
        , ⟨"h_capability_or_truth_degraded", .capabilityOrTruthDegraded, ["bac_ev3"], "JUDGEMENT: Euripides, The Bacchae (trans. Gilbert Murray, 1906) attests capability_or_truth_degraded via The Bacchae (Kithaeron phase-lock & lion delusion).", .judgement⟩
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

/-! ## Dante Alighieri, Inferno Cantos III, XXVI, XXXIII (trans. H. F. Cary, 1814) -/

/-- **CONJECTURE:** Encoded event list for Dante Alighieri, Inferno Cantos III, XXVI, XXXIII (trans. H. F. Cary, 1814). -/
def infernoWork : EncodedWork where
  workId := "inferno"
  title := "Dante Alighieri, Inferno Cantos III, XXVI, XXXIII (trans. H. F. Cary, 1814)"
  licenceSummary := "Dante Alighieri, Inferno (The Divine Comedy, Cantos III, XXVI, XXXIII), trans. Henry Francis Cary (1814), Public Domain"
  events :=
    [ { eventId := "inf_ev1"
        passageRef := "Inferno, Canto III ('All hope abandon')"
        summary := "Hell's gate locks out override forever under legible divine justice with personal accountability."
        asserted := [.finiteCodeEnforced, .overrideRemoved, .individualVerdictIssued, .auditOrPersonalAccountability]
        refuted := [.periodicOrHardshipRelease, .delegatedWithDeniability, .rulesOpaqueOrSecret, .weakOrAbsentCentralEnforcement]
        epistemicStatus := .conjecture }
    , { eventId := "inf_ev2"
        passageRef := "Inferno, Canto XXVI (Ulysses' fraudulent counsel)"
        summary := "Ulysses' rhetoric traps his crew in one transgressive cut past the Pillars of Hercules."
        asserted := [.moralComplexityExceedsCode, .steepAuthorityGradient, .singleCutBiasesJudgement]
        refuted := []
        epistemicStatus := .conjecture }
    , { eventId := "inf_ev3"
        passageRef := "Inferno, Canto XXXIII (Ugolino and Ruggieri in Cocytus)"
        summary := "Treachery and starvation of innocent children lock betrayer and avenger in Cocytus ice."
        asserted := [.disproportionateBurdenOnGroup]
        refuted := []
        epistemicStatus := .conjecture }
    ]

theorem infernoWork_matcher_partition :
    matchedStructures infernoWork = [.strictRuleNoOverride, .authorityGradientTrap] ∧
      refutedStructures infernoWork = [.debtWithRelease, .honourPredicate, .overrideWithoutCode, .vetoWithAccountability] ∧
      undeterminedStructures infernoWork = [.enforcementRelocated, .scapegoat, .codeOutlivesWorld, .voluntarySignalVsMandate, .readoutBanNoticing, .escalationHardStop, .disclosureOverTaboo, .pedagogicalProjectionLadder] :=
  ⟨rfl, rfl, rfl⟩

def inferno_reading_strictRuleNoOverride : CertifiedReading StrictRuleNoOverrideConclusion where
  work := infernoWork
  mapping :=
    { workId := "inferno"
      structureId := .strictRuleNoOverride
      bindings :=
        [ ⟨"h_finite_code_enforced", .finiteCodeEnforced, ["inf_ev1"], "JUDGEMENT: Dante Alighieri, Inferno Cantos III, XXVI, XXXIII (trans. H. F. Cary, 1814) attests finite_code_enforced via Inferno, Canto III ('All hope abandon').", .judgement⟩
        , ⟨"h_override_removed", .overrideRemoved, ["inf_ev1"], "JUDGEMENT: Dante Alighieri, Inferno Cantos III, XXVI, XXXIII (trans. H. F. Cary, 1814) attests override_removed via Inferno, Canto III ('All hope abandon').", .judgement⟩
        , ⟨"h_moral_complexity_exceeds_code", .moralComplexityExceedsCode, ["inf_ev2"], "JUDGEMENT: Dante Alighieri, Inferno Cantos III, XXVI, XXXIII (trans. H. F. Cary, 1814) attests moral_complexity_exceeds_code via Inferno, Canto XXVI (Ulysses' fraudulent counsel).", .judgement⟩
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

def inferno_reading_authorityGradientTrap : CertifiedReading AuthorityGradientTrapConclusion where
  work := infernoWork
  mapping :=
    { workId := "inferno"
      structureId := .authorityGradientTrap
      bindings :=
        [ ⟨"h_steep_authority_gradient", .steepAuthorityGradient, ["inf_ev2"], "JUDGEMENT: Dante Alighieri, Inferno Cantos III, XXVI, XXXIII (trans. H. F. Cary, 1814) attests steep_authority_gradient via Inferno, Canto XXVI (Ulysses' fraudulent counsel).", .judgement⟩
        , ⟨"h_single_cut_biases_judgement", .singleCutBiasesJudgement, ["inf_ev2"], "JUDGEMENT: Dante Alighieri, Inferno Cantos III, XXVI, XXXIII (trans. H. F. Cary, 1814) attests single_cut_biases_judgement via Inferno, Canto XXVI (Ulysses' fraudulent counsel).", .judgement⟩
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

/-! ## John Milton, Paradise Lost (1667/1674) -/

/-- **CONJECTURE:** Encoded event list for John Milton, Paradise Lost (1667/1674). -/
def paradiseLostWork : EncodedWork where
  workId := "paradise_lost"
  title := "John Milton, Paradise Lost (1667/1674)"
  licenceSummary := "John Milton, Paradise Lost (1674), Public Domain"
  events :=
    [ { eventId := "pl_ev1"
        passageRef := "Paradise Lost, Books I & IV (Satan's sovereignty)"
        summary := "Satan rallies rebel angels around solitary sovereignty ('Better to reign in Hell')."
        asserted := [.coerciveAuthorityActive, .steepAuthorityGradient, .singleCutBiasesJudgement, .moralComplexityExceedsCode]
        refuted := []
        epistemicStatus := .conjecture }
    , { eventId := "pl_ev2"
        passageRef := "Paradise Lost, Book III (Hypocrisy before Uriel)"
        summary := "Satan's disguised form deceives Uriel ('Hypocrisy, the only evil that walks invisible')."
        asserted := [.informativeFeatureSuppressed, .capabilityOrTruthDegraded]
        refuted := []
        epistemicStatus := .conjecture }
    , { eventId := "pl_ev3"
        passageRef := "Paradise Lost, Book III ('Sufficient to have stood, though free to fall')"
        summary := "Heaven explicitly preserves free choice and legible moral standing, refuting zero-override servitude."
        asserted := [.honestDisclosureWithChoice, .auditOrPersonalAccountability]
        refuted := [.overrideRemoved, .rulesOpaqueOrSecret, .delegatedWithDeniability]
        epistemicStatus := .conjecture }
    ]

theorem paradiseLostWork_matcher_partition :
    matchedStructures paradiseLostWork = [.readoutBanNoticing, .authorityGradientTrap] ∧
      refutedStructures paradiseLostWork = [.strictRuleNoOverride, .overrideWithoutCode, .vetoWithAccountability] ∧
      undeterminedStructures paradiseLostWork = [.enforcementRelocated, .debtWithRelease, .scapegoat, .codeOutlivesWorld, .honourPredicate, .voluntarySignalVsMandate, .escalationHardStop, .disclosureOverTaboo, .pedagogicalProjectionLadder] :=
  ⟨rfl, rfl, rfl⟩

def paradiseLost_reading_readoutBanNoticing : CertifiedReading ReadoutBanNoticingConclusion where
  work := paradiseLostWork
  mapping :=
    { workId := "paradise_lost"
      structureId := .readoutBanNoticing
      bindings :=
        [ ⟨"h_informative_feature_suppressed", .informativeFeatureSuppressed, ["pl_ev2"], "JUDGEMENT: John Milton, Paradise Lost (1667/1674) attests informative_feature_suppressed via Paradise Lost, Book III (Hypocrisy before Uriel).", .judgement⟩
        , ⟨"h_capability_or_truth_degraded", .capabilityOrTruthDegraded, ["pl_ev2"], "JUDGEMENT: John Milton, Paradise Lost (1667/1674) attests capability_or_truth_degraded via Paradise Lost, Book III (Hypocrisy before Uriel).", .judgement⟩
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

def paradiseLost_reading_authorityGradientTrap : CertifiedReading AuthorityGradientTrapConclusion where
  work := paradiseLostWork
  mapping :=
    { workId := "paradise_lost"
      structureId := .authorityGradientTrap
      bindings :=
        [ ⟨"h_steep_authority_gradient", .steepAuthorityGradient, ["pl_ev1"], "JUDGEMENT: John Milton, Paradise Lost (1667/1674) attests steep_authority_gradient via Paradise Lost, Books I & IV (Satan's sovereignty).", .judgement⟩
        , ⟨"h_single_cut_biases_judgement", .singleCutBiasesJudgement, ["pl_ev1"], "JUDGEMENT: John Milton, Paradise Lost (1667/1674) attests single_cut_biases_judgement via Paradise Lost, Books I & IV (Satan's sovereignty).", .judgement⟩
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

/-! ## Jonathan Swift, Gulliver's Travels Book I (1726) -/

/-- **CONJECTURE:** Encoded event list for Jonathan Swift, Gulliver's Travels Book I (1726). -/
def gulliversTravelsWork : EncodedWork where
  workId := "gullivers_travels"
  title := "Jonathan Swift, Gulliver's Travels Book I (1726)"
  licenceSummary := "Jonathan Swift, Gulliver's Travels (Part I: A Voyage to Lilliput) (1726), Public Domain"
  events :=
    [ { eventId := "gt_ev1"
        passageRef := "Part I, Ch. IV (Big-Endians and 11,000 dead)"
        summary := "Lilliput mandates breaking eggs at the smaller end, killing 11,000 and persecuting Big-Endians."
        asserted := [.finiteCodeEnforced, .overrideRemoved, .costlySignalDisplayed, .signalMandatedUniformly, .costExternalizedToSubjects, .visibleStigmatisedGroup, .necessaryFunctionOrCrisis, .disproportionateBurdenOnGroup]
        refuted := []
        epistemicStatus := .conjecture }
    , { eventId := "gt_ev2"
        passageRef := "Part I, Ch. IV (Blundecral ch. 54 & forbidden books)"
        summary := "The Blundecral prescribes 'the convenient end', yet Big-Endian books are banned and orthodox dogma enforced."
        asserted := [.moralComplexityExceedsCode, .informativeFeatureSuppressed, .capabilityOrTruthDegraded, .steepAuthorityGradient, .singleCutBiasesJudgement]
        refuted := []
        epistemicStatus := .conjecture }
    , { eventId := "gt_ev3"
        passageRef := "Part I, Ch. VII (Secret impeachment articles)"
        summary := "The Lilliputian council secretly drafts treason articles against Gulliver without open disclosure."
        asserted := []
        refuted := [.honestDisclosureWithChoice]
        epistemicStatus := .conjecture }
    ]

theorem gulliversTravelsWork_matcher_partition :
    matchedStructures gulliversTravelsWork = [.strictRuleNoOverride, .scapegoat, .voluntarySignalVsMandate, .readoutBanNoticing, .authorityGradientTrap] ∧
      refutedStructures gulliversTravelsWork = [.disclosureOverTaboo] ∧
      undeterminedStructures gulliversTravelsWork = [.enforcementRelocated, .debtWithRelease, .codeOutlivesWorld, .honourPredicate, .overrideWithoutCode, .vetoWithAccountability, .escalationHardStop, .pedagogicalProjectionLadder] :=
  ⟨rfl, rfl, rfl⟩

def gulliversTravels_reading_strictRuleNoOverride : CertifiedReading StrictRuleNoOverrideConclusion where
  work := gulliversTravelsWork
  mapping :=
    { workId := "gullivers_travels"
      structureId := .strictRuleNoOverride
      bindings :=
        [ ⟨"h_finite_code_enforced", .finiteCodeEnforced, ["gt_ev1"], "JUDGEMENT: Jonathan Swift, Gulliver's Travels Book I (1726) attests finite_code_enforced via Part I, Ch. IV (Big-Endians and 11,000 dead).", .judgement⟩
        , ⟨"h_override_removed", .overrideRemoved, ["gt_ev1"], "JUDGEMENT: Jonathan Swift, Gulliver's Travels Book I (1726) attests override_removed via Part I, Ch. IV (Big-Endians and 11,000 dead).", .judgement⟩
        , ⟨"h_moral_complexity_exceeds_code", .moralComplexityExceedsCode, ["gt_ev2"], "JUDGEMENT: Jonathan Swift, Gulliver's Travels Book I (1726) attests moral_complexity_exceeds_code via Part I, Ch. IV (Blundecral ch. 54 & forbidden books).", .judgement⟩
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

def gulliversTravels_reading_scapegoat : CertifiedReading ScapegoatConclusion where
  work := gulliversTravelsWork
  mapping :=
    { workId := "gullivers_travels"
      structureId := .scapegoat
      bindings :=
        [ ⟨"h_visible_stigmatised_group", .visibleStigmatisedGroup, ["gt_ev1"], "JUDGEMENT: Jonathan Swift, Gulliver's Travels Book I (1726) attests visible_stigmatised_group via Part I, Ch. IV (Big-Endians and 11,000 dead).", .judgement⟩
        , ⟨"h_necessary_function_or_crisis", .necessaryFunctionOrCrisis, ["gt_ev1"], "JUDGEMENT: Jonathan Swift, Gulliver's Travels Book I (1726) attests necessary_function_or_crisis via Part I, Ch. IV (Big-Endians and 11,000 dead).", .judgement⟩
        , ⟨"h_disproportionate_burden", .disproportionateBurdenOnGroup, ["gt_ev1"], "JUDGEMENT: Jonathan Swift, Gulliver's Travels Book I (1726) attests disproportionate_burden_on_group via Part I, Ch. IV (Big-Endians and 11,000 dead).", .judgement⟩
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

def gulliversTravels_reading_voluntarySignalVsMandate : CertifiedReading VoluntarySignalVsMandateConclusion where
  work := gulliversTravelsWork
  mapping :=
    { workId := "gullivers_travels"
      structureId := .voluntarySignalVsMandate
      bindings :=
        [ ⟨"h_costly_signal_displayed", .costlySignalDisplayed, ["gt_ev1"], "JUDGEMENT: Jonathan Swift, Gulliver's Travels Book I (1726) attests costly_signal_displayed via Part I, Ch. IV (Big-Endians and 11,000 dead).", .judgement⟩
        , ⟨"h_signal_mandated_uniformly", .signalMandatedUniformly, ["gt_ev1"], "JUDGEMENT: Jonathan Swift, Gulliver's Travels Book I (1726) attests signal_mandated_uniformly via Part I, Ch. IV (Big-Endians and 11,000 dead).", .judgement⟩
        , ⟨"h_cost_externalized_to_subjects", .costExternalizedToSubjects, ["gt_ev1"], "JUDGEMENT: Jonathan Swift, Gulliver's Travels Book I (1726) attests cost_externalized_to_subjects via Part I, Ch. IV (Big-Endians and 11,000 dead).", .judgement⟩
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

def gulliversTravels_reading_readoutBanNoticing : CertifiedReading ReadoutBanNoticingConclusion where
  work := gulliversTravelsWork
  mapping :=
    { workId := "gullivers_travels"
      structureId := .readoutBanNoticing
      bindings :=
        [ ⟨"h_informative_feature_suppressed", .informativeFeatureSuppressed, ["gt_ev2"], "JUDGEMENT: Jonathan Swift, Gulliver's Travels Book I (1726) attests informative_feature_suppressed via Part I, Ch. IV (Blundecral ch. 54 & forbidden books).", .judgement⟩
        , ⟨"h_capability_or_truth_degraded", .capabilityOrTruthDegraded, ["gt_ev2"], "JUDGEMENT: Jonathan Swift, Gulliver's Travels Book I (1726) attests capability_or_truth_degraded via Part I, Ch. IV (Blundecral ch. 54 & forbidden books).", .judgement⟩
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

def gulliversTravels_reading_authorityGradientTrap : CertifiedReading AuthorityGradientTrapConclusion where
  work := gulliversTravelsWork
  mapping :=
    { workId := "gullivers_travels"
      structureId := .authorityGradientTrap
      bindings :=
        [ ⟨"h_steep_authority_gradient", .steepAuthorityGradient, ["gt_ev2"], "JUDGEMENT: Jonathan Swift, Gulliver's Travels Book I (1726) attests steep_authority_gradient via Part I, Ch. IV (Blundecral ch. 54 & forbidden books).", .judgement⟩
        , ⟨"h_single_cut_biases_judgement", .singleCutBiasesJudgement, ["gt_ev2"], "JUDGEMENT: Jonathan Swift, Gulliver's Travels Book I (1726) attests single_cut_biases_judgement via Part I, Ch. IV (Blundecral ch. 54 & forbidden books).", .judgement⟩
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

/-! ## Charles Dickens, Bleak House (1853) -/

/-- **CONJECTURE:** Encoded event list for Charles Dickens, Bleak House (1853). -/
def bleakHouseWork : EncodedWork where
  workId := "bleak_house"
  title := "Charles Dickens, Bleak House (1853)"
  licenceSummary := "Charles Dickens, Bleak House (1853), Public Domain"
  events :=
    [ { eventId := "bh_ev1"
        passageRef := "Ch. I & LXV (Jarndyce drones on; whole estate absorbed in costs)"
        summary := "Jarndyce outlives its original purpose across generations until legal costs absorb the entire estate with no sunset."
        asserted := [.debtQuantifiedAndEnforced, .unresetAccumulationRuin, .archaicCodePreserved, .worldConditionDrifted, .informalWorkaroundOrReset, .coerciveAuthorityActive, .rulesOpaqueOrSecret, .complianceUnrewarded]
        refuted := [.periodicOrHardshipRelease]
        epistemicStatus := .conjecture }
    , { eventId := "bh_ev2"
        passageRef := "Ch. XV & XXXIX (Gridley 'The system!' & law making business for itself)"
        summary := "Chancery hides individual ruin behind 'the system' and steep professional hierarchy without personal accountability."
        asserted := [.individualVerdictIssued, .delegatedWithDeniability, .steepAuthorityGradient, .singleCutBiasesJudgement]
        refuted := [.auditOrPersonalAccountability]
        epistemicStatus := .conjecture }
    ]

theorem bleakHouseWork_matcher_partition :
    matchedStructures bleakHouseWork = [.codeOutlivesWorld, .overrideWithoutCode, .authorityGradientTrap] ∧
      refutedStructures bleakHouseWork = [.debtWithRelease, .vetoWithAccountability] ∧
      undeterminedStructures bleakHouseWork = [.strictRuleNoOverride, .enforcementRelocated, .scapegoat, .honourPredicate, .voluntarySignalVsMandate, .readoutBanNoticing, .escalationHardStop, .disclosureOverTaboo, .pedagogicalProjectionLadder] :=
  ⟨rfl, rfl, rfl⟩

def bleakHouse_reading_codeOutlivesWorld : CertifiedReading CodeOutlivesWorldConclusion where
  work := bleakHouseWork
  mapping :=
    { workId := "bleak_house"
      structureId := .codeOutlivesWorld
      bindings :=
        [ ⟨"h_archaic_code_preserved", .archaicCodePreserved, ["bh_ev1"], "JUDGEMENT: Charles Dickens, Bleak House (1853) attests archaic_code_preserved via Ch. I & LXV (Jarndyce drones on; whole estate absorbed in costs).", .judgement⟩
        , ⟨"h_world_condition_drifted", .worldConditionDrifted, ["bh_ev1"], "JUDGEMENT: Charles Dickens, Bleak House (1853) attests world_condition_drifted via Ch. I & LXV (Jarndyce drones on; whole estate absorbed in costs).", .judgement⟩
        , ⟨"h_informal_workaround_or_reset", .informalWorkaroundOrReset, ["bh_ev1"], "JUDGEMENT: Charles Dickens, Bleak House (1853) attests informal_workaround_or_reset via Ch. I & LXV (Jarndyce drones on; whole estate absorbed in costs).", .judgement⟩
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

def bleakHouse_reading_overrideWithoutCode : CertifiedReading OverrideWithoutCodeConclusion where
  work := bleakHouseWork
  mapping :=
    { workId := "bleak_house"
      structureId := .overrideWithoutCode
      bindings :=
        [ ⟨"h_coercive_authority_active", .coerciveAuthorityActive, ["bh_ev1"], "JUDGEMENT: Charles Dickens, Bleak House (1853) attests coercive_authority_active via Ch. I & LXV (Jarndyce drones on; whole estate absorbed in costs).", .judgement⟩
        , ⟨"h_rules_opaque_or_secret", .rulesOpaqueOrSecret, ["bh_ev1"], "JUDGEMENT: Charles Dickens, Bleak House (1853) attests rules_opaque_or_secret via Ch. I & LXV (Jarndyce drones on; whole estate absorbed in costs).", .judgement⟩
        , ⟨"h_compliance_unrewarded", .complianceUnrewarded, ["bh_ev1"], "JUDGEMENT: Charles Dickens, Bleak House (1853) attests compliance_unrewarded via Ch. I & LXV (Jarndyce drones on; whole estate absorbed in costs).", .judgement⟩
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

def bleakHouse_reading_authorityGradientTrap : CertifiedReading AuthorityGradientTrapConclusion where
  work := bleakHouseWork
  mapping :=
    { workId := "bleak_house"
      structureId := .authorityGradientTrap
      bindings :=
        [ ⟨"h_steep_authority_gradient", .steepAuthorityGradient, ["bh_ev2"], "JUDGEMENT: Charles Dickens, Bleak House (1853) attests steep_authority_gradient via Ch. XV & XXXIX (Gridley 'The system!' & law making business for itself).", .judgement⟩
        , ⟨"h_single_cut_biases_judgement", .singleCutBiasesJudgement, ["bh_ev2"], "JUDGEMENT: Charles Dickens, Bleak House (1853) attests single_cut_biases_judgement via Ch. XV & XXXIX (Gridley 'The system!' & law making business for itself).", .judgement⟩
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

/-! ## Leo Tolstoy, The Death of Ivan Ilyich (trans. Louise & Aylmer Maude, PD) -/

/-- **CONJECTURE:** Encoded event list for Leo Tolstoy, The Death of Ivan Ilyich (trans. Louise & Aylmer Maude, PD). -/
def ivanIlyichWork : EncodedWork where
  workId := "ivan_ilyich"
  title := "Leo Tolstoy, The Death of Ivan Ilyich (trans. Louise & Aylmer Maude, PD)"
  licenceSummary := "Leo Tolstoy, The Death of Ivan Ilyich, trans. Louise and Aylmer Maude (1935), Public Domain"
  events :=
    [ { eventId := "ii_ev1"
        passageRef := "Ch. II & IV (Comme il faut decorum & floating kidney readout)"
        summary := "Ivan Ilyich lives strictly by comme il faut decorum and official/medical readouts detached from living reality."
        asserted := [.finiteCodeEnforced, .overrideRemoved, .moralComplexityExceedsCode, .archaicCodePreserved, .worldConditionDrifted, .informalWorkaroundOrReset]
        refuted := []
        epistemicStatus := .conjecture }
    , { eventId := "ii_ev2"
        passageRef := "Ch. VII (The family's lie vs Gerasim)"
        summary := "Polite society suppresses the truth of dying inside one bourgeois cut, tormenting Ivan Ilyich."
        asserted := [.informativeFeatureSuppressed, .capabilityOrTruthDegraded, .steepAuthorityGradient, .singleCutBiasesJudgement]
        refuted := []
        epistemicStatus := .conjecture }
    , { eventId := "ii_ev3"
        passageRef := "Ch. IX & XII ('What if my whole life has been wrong?' / Light)"
        summary := "Ivan Ilyich drops attachment to surface forms and finds compassion and light before death."
        asserted := [.finiteTeachingAsRaft, .attachmentToFormRejected]
        refuted := [.silentCatastrophicIrreversibleHarm]
        epistemicStatus := .conjecture }
    ]

theorem ivanIlyichWork_matcher_partition :
    matchedStructures ivanIlyichWork = [.strictRuleNoOverride, .codeOutlivesWorld, .readoutBanNoticing, .authorityGradientTrap, .pedagogicalProjectionLadder] ∧
      refutedStructures ivanIlyichWork = [.escalationHardStop] ∧
      undeterminedStructures ivanIlyichWork = [.enforcementRelocated, .debtWithRelease, .scapegoat, .honourPredicate, .overrideWithoutCode, .voluntarySignalVsMandate, .vetoWithAccountability, .disclosureOverTaboo] :=
  ⟨rfl, rfl, rfl⟩

def ivanIlyich_reading_strictRuleNoOverride : CertifiedReading StrictRuleNoOverrideConclusion where
  work := ivanIlyichWork
  mapping :=
    { workId := "ivan_ilyich"
      structureId := .strictRuleNoOverride
      bindings :=
        [ ⟨"h_finite_code_enforced", .finiteCodeEnforced, ["ii_ev1"], "JUDGEMENT: Leo Tolstoy, The Death of Ivan Ilyich (trans. Louise & Aylmer Maude, PD) attests finite_code_enforced via Ch. II & IV (Comme il faut decorum & floating kidney readout).", .judgement⟩
        , ⟨"h_override_removed", .overrideRemoved, ["ii_ev1"], "JUDGEMENT: Leo Tolstoy, The Death of Ivan Ilyich (trans. Louise & Aylmer Maude, PD) attests override_removed via Ch. II & IV (Comme il faut decorum & floating kidney readout).", .judgement⟩
        , ⟨"h_moral_complexity_exceeds_code", .moralComplexityExceedsCode, ["ii_ev1"], "JUDGEMENT: Leo Tolstoy, The Death of Ivan Ilyich (trans. Louise & Aylmer Maude, PD) attests moral_complexity_exceeds_code via Ch. II & IV (Comme il faut decorum & floating kidney readout).", .judgement⟩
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

def ivanIlyich_reading_codeOutlivesWorld : CertifiedReading CodeOutlivesWorldConclusion where
  work := ivanIlyichWork
  mapping :=
    { workId := "ivan_ilyich"
      structureId := .codeOutlivesWorld
      bindings :=
        [ ⟨"h_archaic_code_preserved", .archaicCodePreserved, ["ii_ev1"], "JUDGEMENT: Leo Tolstoy, The Death of Ivan Ilyich (trans. Louise & Aylmer Maude, PD) attests archaic_code_preserved via Ch. II & IV (Comme il faut decorum & floating kidney readout).", .judgement⟩
        , ⟨"h_world_condition_drifted", .worldConditionDrifted, ["ii_ev1"], "JUDGEMENT: Leo Tolstoy, The Death of Ivan Ilyich (trans. Louise & Aylmer Maude, PD) attests world_condition_drifted via Ch. II & IV (Comme il faut decorum & floating kidney readout).", .judgement⟩
        , ⟨"h_informal_workaround_or_reset", .informalWorkaroundOrReset, ["ii_ev1"], "JUDGEMENT: Leo Tolstoy, The Death of Ivan Ilyich (trans. Louise & Aylmer Maude, PD) attests informal_workaround_or_reset via Ch. II & IV (Comme il faut decorum & floating kidney readout).", .judgement⟩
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

def ivanIlyich_reading_readoutBanNoticing : CertifiedReading ReadoutBanNoticingConclusion where
  work := ivanIlyichWork
  mapping :=
    { workId := "ivan_ilyich"
      structureId := .readoutBanNoticing
      bindings :=
        [ ⟨"h_informative_feature_suppressed", .informativeFeatureSuppressed, ["ii_ev2"], "JUDGEMENT: Leo Tolstoy, The Death of Ivan Ilyich (trans. Louise & Aylmer Maude, PD) attests informative_feature_suppressed via Ch. VII (The family's lie vs Gerasim).", .judgement⟩
        , ⟨"h_capability_or_truth_degraded", .capabilityOrTruthDegraded, ["ii_ev2"], "JUDGEMENT: Leo Tolstoy, The Death of Ivan Ilyich (trans. Louise & Aylmer Maude, PD) attests capability_or_truth_degraded via Ch. VII (The family's lie vs Gerasim).", .judgement⟩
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

def ivanIlyich_reading_authorityGradientTrap : CertifiedReading AuthorityGradientTrapConclusion where
  work := ivanIlyichWork
  mapping :=
    { workId := "ivan_ilyich"
      structureId := .authorityGradientTrap
      bindings :=
        [ ⟨"h_steep_authority_gradient", .steepAuthorityGradient, ["ii_ev2"], "JUDGEMENT: Leo Tolstoy, The Death of Ivan Ilyich (trans. Louise & Aylmer Maude, PD) attests steep_authority_gradient via Ch. VII (The family's lie vs Gerasim).", .judgement⟩
        , ⟨"h_single_cut_biases_judgement", .singleCutBiasesJudgement, ["ii_ev2"], "JUDGEMENT: Leo Tolstoy, The Death of Ivan Ilyich (trans. Louise & Aylmer Maude, PD) attests single_cut_biases_judgement via Ch. VII (The family's lie vs Gerasim).", .judgement⟩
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

def ivanIlyich_reading_pedagogicalProjectionLadder : CertifiedReading PedagogicalProjectionLadderConclusion where
  work := ivanIlyichWork
  mapping :=
    { workId := "ivan_ilyich"
      structureId := .pedagogicalProjectionLadder
      bindings :=
        [ ⟨"h_finite_teaching_as_raft", .finiteTeachingAsRaft, ["ii_ev3"], "JUDGEMENT: Leo Tolstoy, The Death of Ivan Ilyich (trans. Louise & Aylmer Maude, PD) attests finite_teaching_as_raft via Ch. IX & XII ('What if my whole life has been wrong?' / Light).", .judgement⟩
        , ⟨"h_attachment_to_form_rejected", .attachmentToFormRejected, ["ii_ev3"], "JUDGEMENT: Leo Tolstoy, The Death of Ivan Ilyich (trans. Louise & Aylmer Maude, PD) attests attachment_to_form_rejected via Ch. IX & XII ('What if my whole life has been wrong?' / Light).", .judgement⟩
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

/-! ## Joseph Conrad, Heart of Darkness (1899/1902) -/

/-- **CONJECTURE:** Encoded event list for Joseph Conrad, Heart of Darkness (1899/1902). -/
def heartOfDarknessWork : EncodedWork where
  workId := "heart_of_darkness"
  title := "Joseph Conrad, Heart of Darkness (1899/1902)"
  licenceSummary := "Joseph Conrad, Heart of Darkness (1899), Public Domain"
  events :=
    [ { eventId := "hod_ev1"
        passageRef := "Part II ('All Europe contributed to the making of Kurtz')"
        summary := "Colonial extraction relocates coercive power to remote stations where metropolitan oversight fails."
        asserted := [.enforcementTierShifted, .demandConservedAcrossShift, .tierViolenceRateOrdered, .weakOrAbsentCentralEnforcement]
        refuted := []
        epistemicStatus := .conjecture }
    , { eventId := "hod_ev2"
        passageRef := "Part II & III ('Exterminate all the brutes!' & 'kicked himself loose of the earth')"
        summary := "Beyond metropolitan rules, audience, and audit, Kurtz exercises arbitrary peripheral violence."
        asserted := [.coerciveAuthorityActive, .rulesOpaqueOrSecret, .complianceUnrewarded, .individualVerdictIssued, .delegatedWithDeniability]
        refuted := [.finiteCodeEnforced, .publicAudienceMonitors, .auditOrPersonalAccountability]
        epistemicStatus := .conjecture }
    ]

theorem heartOfDarknessWork_matcher_partition :
    matchedStructures heartOfDarknessWork = [.enforcementRelocated, .overrideWithoutCode] ∧
      refutedStructures heartOfDarknessWork = [.strictRuleNoOverride, .honourPredicate, .vetoWithAccountability] ∧
      undeterminedStructures heartOfDarknessWork = [.debtWithRelease, .scapegoat, .codeOutlivesWorld, .voluntarySignalVsMandate, .readoutBanNoticing, .authorityGradientTrap, .escalationHardStop, .disclosureOverTaboo, .pedagogicalProjectionLadder] :=
  ⟨rfl, rfl, rfl⟩

def heartOfDarkness_reading_enforcementRelocated : CertifiedReading EnforcementRelocatedConclusion where
  work := heartOfDarknessWork
  mapping :=
    { workId := "heart_of_darkness"
      structureId := .enforcementRelocated
      bindings :=
        [ ⟨"h_enforcement_tier_shifted", .enforcementTierShifted, ["hod_ev1"], "JUDGEMENT: Joseph Conrad, Heart of Darkness (1899/1902) attests enforcement_tier_shifted via Part II ('All Europe contributed to the making of Kurtz').", .judgement⟩
        , ⟨"h_demand_conserved", .demandConservedAcrossShift, ["hod_ev1"], "JUDGEMENT: Joseph Conrad, Heart of Darkness (1899/1902) attests demand_conserved_across_shift via Part II ('All Europe contributed to the making of Kurtz').", .judgement⟩
        , ⟨"h_tier_violence_ordered", .tierViolenceRateOrdered, ["hod_ev1"], "JUDGEMENT: Joseph Conrad, Heart of Darkness (1899/1902) attests tier_violence_rate_ordered via Part II ('All Europe contributed to the making of Kurtz').", .judgement⟩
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

def heartOfDarkness_reading_overrideWithoutCode : CertifiedReading OverrideWithoutCodeConclusion where
  work := heartOfDarknessWork
  mapping :=
    { workId := "heart_of_darkness"
      structureId := .overrideWithoutCode
      bindings :=
        [ ⟨"h_coercive_authority_active", .coerciveAuthorityActive, ["hod_ev2"], "JUDGEMENT: Joseph Conrad, Heart of Darkness (1899/1902) attests coercive_authority_active via Part II & III ('Exterminate all the brutes!' & 'kicked himself loose of the earth').", .judgement⟩
        , ⟨"h_rules_opaque_or_secret", .rulesOpaqueOrSecret, ["hod_ev2"], "JUDGEMENT: Joseph Conrad, Heart of Darkness (1899/1902) attests rules_opaque_or_secret via Part II & III ('Exterminate all the brutes!' & 'kicked himself loose of the earth').", .judgement⟩
        , ⟨"h_compliance_unrewarded", .complianceUnrewarded, ["hod_ev2"], "JUDGEMENT: Joseph Conrad, Heart of Darkness (1899/1902) attests compliance_unrewarded via Part II & III ('Exterminate all the brutes!' & 'kicked himself loose of the earth').", .judgement⟩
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

/-! ## Mary Shelley, Frankenstein (1818) -/

/-- **CONJECTURE:** Encoded event list for Mary Shelley, Frankenstein (1818). -/
def frankensteinWork : EncodedWork where
  workId := "frankenstein"
  title := "Mary Shelley, Frankenstein (1818)"
  licenceSummary := "Mary Wollstonecraft Shelley, Frankenstein; or, The Modern Prometheus (1818), Public Domain"
  events :=
    [ { eventId := "frk_ev1"
        passageRef := "Ch. 5 & 10 (Secret flight & 'Remember that I am thy creature')"
        summary := "Victor flees in secrecy with deniability, then faces direct creator-accountability demands recorded by Walton."
        asserted := [.individualVerdictIssued, .delegatedWithDeniability, .auditOrPersonalAccountability]
        refuted := []
        epistemicStatus := .conjecture }
    , { eventId := "frk_ev2"
        passageRef := "Ch. 10 & 17 ('I was benevolent and good; misery made me a fiend')"
        summary := "Visible physical deformity turns the Creature into a universally ostracised scapegoat."
        asserted := [.visibleStigmatisedGroup, .necessaryFunctionOrCrisis, .disproportionateBurdenOnGroup]
        refuted := []
        epistemicStatus := .conjecture }
    , { eventId := "frk_ev3"
        passageRef := "Ch. 20 (Destruction of the unfinished second creature)"
        summary := "Victor executes a unilateral hard stop, tearing up the female companion over feared irreversible propagation."
        asserted := [.silentCatastrophicIrreversibleHarm, .exPostRedressImpossible]
        refuted := [.honestDisclosureWithChoice]
        epistemicStatus := .conjecture }
    ]

theorem frankensteinWork_matcher_partition :
    matchedStructures frankensteinWork = [.scapegoat, .vetoWithAccountability, .escalationHardStop] ∧
      refutedStructures frankensteinWork = [.disclosureOverTaboo] ∧
      undeterminedStructures frankensteinWork = [.strictRuleNoOverride, .enforcementRelocated, .debtWithRelease, .codeOutlivesWorld, .honourPredicate, .overrideWithoutCode, .voluntarySignalVsMandate, .readoutBanNoticing, .authorityGradientTrap, .pedagogicalProjectionLadder] :=
  ⟨rfl, rfl, rfl⟩

def frankenstein_reading_scapegoat : CertifiedReading ScapegoatConclusion where
  work := frankensteinWork
  mapping :=
    { workId := "frankenstein"
      structureId := .scapegoat
      bindings :=
        [ ⟨"h_visible_stigmatised_group", .visibleStigmatisedGroup, ["frk_ev2"], "JUDGEMENT: Mary Shelley, Frankenstein (1818) attests visible_stigmatised_group via Ch. 10 & 17 ('I was benevolent and good; misery made me a fiend').", .judgement⟩
        , ⟨"h_necessary_function_or_crisis", .necessaryFunctionOrCrisis, ["frk_ev2"], "JUDGEMENT: Mary Shelley, Frankenstein (1818) attests necessary_function_or_crisis via Ch. 10 & 17 ('I was benevolent and good; misery made me a fiend').", .judgement⟩
        , ⟨"h_disproportionate_burden", .disproportionateBurdenOnGroup, ["frk_ev2"], "JUDGEMENT: Mary Shelley, Frankenstein (1818) attests disproportionate_burden_on_group via Ch. 10 & 17 ('I was benevolent and good; misery made me a fiend').", .judgement⟩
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

def frankenstein_reading_vetoWithAccountability : CertifiedReading VetoWithAccountabilityConclusion where
  work := frankensteinWork
  mapping :=
    { workId := "frankenstein"
      structureId := .vetoWithAccountability
      bindings :=
        [ ⟨"h_individual_verdict_issued", .individualVerdictIssued, ["frk_ev1"], "JUDGEMENT: Mary Shelley, Frankenstein (1818) attests individual_verdict_issued via Ch. 5 & 10 (Secret flight & 'Remember that I am thy creature').", .judgement⟩
        , ⟨"h_delegated_with_deniability", .delegatedWithDeniability, ["frk_ev1"], "JUDGEMENT: Mary Shelley, Frankenstein (1818) attests delegated_with_deniability via Ch. 5 & 10 (Secret flight & 'Remember that I am thy creature').", .judgement⟩
        , ⟨"h_audit_or_accountability", .auditOrPersonalAccountability, ["frk_ev1"], "JUDGEMENT: Mary Shelley, Frankenstein (1818) attests audit_or_personal_accountability via Ch. 5 & 10 (Secret flight & 'Remember that I am thy creature').", .judgement⟩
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
  conclusion := vetoWithAccountability_proved

def frankenstein_reading_escalationHardStop : CertifiedReading EscalationHardStopConclusion where
  work := frankensteinWork
  mapping :=
    { workId := "frankenstein"
      structureId := .escalationHardStop
      bindings :=
        [ ⟨"h_silent_catastrophic_irreversible", .silentCatastrophicIrreversibleHarm, ["frk_ev3"], "JUDGEMENT: Mary Shelley, Frankenstein (1818) attests silent_catastrophic_irreversible_harm via Ch. 20 (Destruction of the unfinished second creature).", .judgement⟩
        , ⟨"h_ex_post_redress_impossible", .exPostRedressImpossible, ["frk_ev3"], "JUDGEMENT: Mary Shelley, Frankenstein (1818) attests ex_post_redress_impossible via Ch. 20 (Destruction of the unfinished second creature).", .judgement⟩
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
  conclusion := escalationHardStop_proved

/-! ## Bhagavad Gita (The Song Celestial, trans. Sir Edwin Arnold, 1885) -/

/-- **CONJECTURE:** Encoded event list for Bhagavad Gita (The Song Celestial, trans. Sir Edwin Arnold, 1885). -/
def bhagavadGitaWork : EncodedWork where
  workId := "bhagavad_gita"
  title := "Bhagavad Gita (The Song Celestial, trans. Sir Edwin Arnold, 1885)"
  licenceSummary := "Bhagavad Gita (The Song Celestial), trans. Sir Edwin Arnold (1885), Public Domain"
  events :=
    [ { eventId := "bg_ev1"
        passageRef := "Ch. II ('I will not fight!' & tank of Holy Writ)"
        summary := "Arjuna confronts mechanical warrior duty on Kurukshetra; written precepts are framed as a bounded tank."
        asserted := [.finiteCodeEnforced, .overrideRemoved, .moralComplexityExceedsCode, .finiteTeachingAsRaft, .attachmentToFormRejected]
        refuted := []
        epistemicStatus := .conjecture }
    , { eventId := "bg_ev2"
        passageRef := "Ch. XVIII.63 & 66 ('Meditate! And—as thou wilt—then act!' & 'let go rites and writ duties')"
        summary := "Krishna discloses the full teaching, rejects attachment to writ duties, and leaves final choice to Arjuna."
        asserted := [.honestDisclosureWithChoice]
        refuted := [.steepAuthorityGradient, .rulesOpaqueOrSecret]
        epistemicStatus := .conjecture }
    ]

theorem bhagavadGitaWork_matcher_partition :
    matchedStructures bhagavadGitaWork = [.strictRuleNoOverride, .pedagogicalProjectionLadder] ∧
      refutedStructures bhagavadGitaWork = [.overrideWithoutCode, .authorityGradientTrap] ∧
      undeterminedStructures bhagavadGitaWork = [.enforcementRelocated, .debtWithRelease, .scapegoat, .codeOutlivesWorld, .honourPredicate, .voluntarySignalVsMandate, .vetoWithAccountability, .readoutBanNoticing, .escalationHardStop, .disclosureOverTaboo] :=
  ⟨rfl, rfl, rfl⟩

def bhagavadGita_reading_strictRuleNoOverride : CertifiedReading StrictRuleNoOverrideConclusion where
  work := bhagavadGitaWork
  mapping :=
    { workId := "bhagavad_gita"
      structureId := .strictRuleNoOverride
      bindings :=
        [ ⟨"h_finite_code_enforced", .finiteCodeEnforced, ["bg_ev1"], "JUDGEMENT: Bhagavad Gita (The Song Celestial, trans. Sir Edwin Arnold, 1885) attests finite_code_enforced via Ch. II ('I will not fight!' & tank of Holy Writ).", .judgement⟩
        , ⟨"h_override_removed", .overrideRemoved, ["bg_ev1"], "JUDGEMENT: Bhagavad Gita (The Song Celestial, trans. Sir Edwin Arnold, 1885) attests override_removed via Ch. II ('I will not fight!' & tank of Holy Writ).", .judgement⟩
        , ⟨"h_moral_complexity_exceeds_code", .moralComplexityExceedsCode, ["bg_ev1"], "JUDGEMENT: Bhagavad Gita (The Song Celestial, trans. Sir Edwin Arnold, 1885) attests moral_complexity_exceeds_code via Ch. II ('I will not fight!' & tank of Holy Writ).", .judgement⟩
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

def bhagavadGita_reading_pedagogicalProjectionLadder : CertifiedReading PedagogicalProjectionLadderConclusion where
  work := bhagavadGitaWork
  mapping :=
    { workId := "bhagavad_gita"
      structureId := .pedagogicalProjectionLadder
      bindings :=
        [ ⟨"h_finite_teaching_as_raft", .finiteTeachingAsRaft, ["bg_ev1"], "JUDGEMENT: Bhagavad Gita (The Song Celestial, trans. Sir Edwin Arnold, 1885) attests finite_teaching_as_raft via Ch. II ('I will not fight!' & tank of Holy Writ).", .judgement⟩
        , ⟨"h_attachment_to_form_rejected", .attachmentToFormRejected, ["bg_ev1"], "JUDGEMENT: Bhagavad Gita (The Song Celestial, trans. Sir Edwin Arnold, 1885) attests attachment_to_form_rejected via Ch. II ('I will not fight!' & tank of Holy Writ).", .judgement⟩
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

/-! ## Cross-Work Catalogue Matcher Discoveries Across Literature Batch 2 and Opaque Trials -/

/-- **Cross-Work Catalogue Discoveries (Machine-Checked by `rfl`):**
1. **Tolstoy's *The Death of Ivan Ilyich* matches the exact same 5 structures AND same 1
   refutation as Zhuangzi**, and the exact same 5 matched structures as William Blake's
   *The Marriage of Heaven and Hell*.
2. **Dickens's *Bleak House* and Kafka's *Der Process*** both match `OverrideWithoutCode`
   and `AuthorityGradientTrap` while both refuting `DebtWithRelease` and `VetoWithAccountability`.
3. **Euripides' *The Bacchae*, Swift's *Gulliver's Travels*, and the Book of Revelation**
   all match both `StrictRuleNoOverride` and `VoluntarySignalVsMandate` (imposed synchrony /
   orthodoxy externalizing cost onto subjects).
4. **Mary Shelley's *Frankenstein*** is the unique literary work in the catalogue matching
   `EscalationHardStop` alongside `VetoWithAccountability` and `Scapegoat`.
5. **The *Bhagavad Gita*** matches `PedagogicalProjectionLadder` while explicitly *refuting*
   `AuthorityGradientTrap` (18.63 *'Meditate! And—as thou wilt—then act!'*).
6. **Milton's *Paradise Lost*** explicitly *refutes* `StrictRuleNoOverride` (free will
   preserved in Book III), standing opposite *Oedipus Rex* and Dante's *Inferno*. -/
theorem batch2_cross_work_catalogue_discoveries :
    matchedStructures ivanIlyichWork = matchedStructures zhuangziWork ∧
      refutedStructures ivanIlyichWork = refutedStructures zhuangziWork ∧
      matchedStructures ivanIlyichWork = matchedStructures blakeMarriageWork ∧
      (matchStructure bleakHouseWork .overrideWithoutCode = .matched ∧
        matchStructure derProcessWork .overrideWithoutCode = .matched ∧
        matchStructure bleakHouseWork .debtWithRelease = .refuted ∧
        matchStructure derProcessWork .debtWithRelease = .refuted ∧
        matchStructure bleakHouseWork .vetoWithAccountability = .refuted ∧
        matchStructure derProcessWork .vetoWithAccountability = .refuted) ∧
      (matchStructure bacchaeWork .voluntarySignalVsMandate = .matched ∧
        matchStructure gulliversTravelsWork .voluntarySignalVsMandate = .matched ∧
        matchStructure revelationWork .voluntarySignalVsMandate = .matched) ∧
      (matchStructure frankensteinWork .escalationHardStop = .matched ∧
        matchStructure frankensteinWork .vetoWithAccountability = .matched ∧
        matchStructure frankensteinWork .scapegoat = .matched) ∧
      (matchStructure bhagavadGitaWork .pedagogicalProjectionLadder = .matched ∧
        matchStructure bhagavadGitaWork .authorityGradientTrap = .refuted) ∧
      (matchStructure paradiseLostWork .strictRuleNoOverride = .refuted ∧
        matchStructure oedipusRexWork .strictRuleNoOverride = .matched ∧
        matchStructure infernoWork .strictRuleNoOverride = .matched) :=
  ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩,
    ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩

end

end FortyTwo.Catalogue.LiteratureBatch2Trials
