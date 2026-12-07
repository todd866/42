/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import FortyTwo.Catalogue.Matcher
import FortyTwo.Catalogue.OpaqueTrials
import FortyTwo.Catalogue.LiteratureBatch2Trials

/-!
# Deterministic Catalogue Matcher Trials on Traditions Batch 2 (7 Religious & Legal Traditions)

Runs all 7 Traditions Batch 2 traditions (Confucian, Daoist/Daodejing, Stoic, Hindu Law/Manu,
Norse/Hávamál, Roman Law/Twelve Tables, and Christian Monastic Rule/Rule of St. Benedict)
through the 14-structure deterministic matcher (`FortyTwo.Catalogue.Matcher`), certifying
every matched `CertifiedReading`, exact matched/refuted/undetermined partitions, and
cross-tradition matcher discoveries.
-/

namespace FortyTwo.Catalogue.TraditionsBatch2Trials

noncomputable section

open FortyTwo.Primitives
open FortyTwo.Guardrails
open FortyTwo.DebtOverride
open FortyTwo.PoliticalEconomy
open FortyTwo.Catalogue
open FortyTwo.Catalogue.OpaqueTrials
open FortyTwo.Catalogue.LiteratureBatch2Trials

def HonourPredicateConclusion : Prop :=
  ∀ (Sit : Type) (H : HonourPredicate Sit),
    bestStrategy H.params = .honour ∧
      (∀ σ : Sit, ¬ IsHonourable (canonicalBeliefs Sit) (⟨σ, .yield, true⟩ :: H.history)) ∧
      (∀ σ : Sit, ∀ r : Response,
        IsHonourable (canonicalBeliefs Sit) (⟨σ, r, false⟩ :: H.history))

theorem honourPredicate_proved : HonourPredicateConclusion :=
  fun _ H => H.conclusions

/-! ## Confucian Tradition (Analects, Mencius, Han Feizi contrast — Legge PD / Classical Chinese) -/

/-- **CONJECTURE:** Encoded event list for Confucian Tradition (Analects, Mencius, Han Feizi contrast — Legge PD / Classical Chinese). -/
def confucianTraditionWork : EncodedWork where
  workId := "confucian_tradition"
  title := "Confucian Tradition (Analects, Mencius, Han Feizi contrast — Legge PD / Classical Chinese)"
  licenceSummary := "Project Gutenberg eBook #3330: Confucius, The Analects (Lunyu), translated by James Legge (1861/1893, d. 1897, Public Domain)."
  events :=
    [ { eventId := "cf_ev1"
        passageRef := "Analects II.3, III.3, IV.10 (Ritual as projection toward ren)"
        summary := "Ritual propriety (li) and music cultivate humane virtue (ren) as provisional pedagogy; stripped of ren, form is empty and punitive statute breeds mere evasion."
        asserted := [.finiteCodeEnforced, .moralComplexityExceedsCode, .finiteTeachingAsRaft, .attachmentToFormRejected]
        refuted := []
        epistemicStatus := .conjecture }
    , { eventId := "cf_ev2"
        passageRef := "Analects IX.3 & Mencius IV.A.17 (Silk cap & drowning sister-in-law quan)"
        summary := "Ceremonial form adapts to harmless material drift (silk cap) and yields outright to discretionary weighing (quan) when saving a drowning sister-in-law."
        asserted := [.archaicCodePreserved, .worldConditionDrifted, .informalWorkaroundOrReset]
        refuted := [.overrideRemoved]
        epistemicStatus := .conjecture }
    , { eventId := "cf_ev3"
        passageRef := "Analects XIII.3, Mencius I.B.8 & VII.B.14 (Rectification of names & sovereign accountability)"
        summary := "Uncorrected names sever language from reality and misallocate punishments; rulers bear direct accountability to the people (contrasted with Legalist uniform statute)."
        asserted := [.informativeFeatureSuppressed, .capabilityOrTruthDegraded, .individualVerdictIssued, .auditOrPersonalAccountability]
        refuted := [.rulesOpaqueOrSecret, .delegatedWithDeniability]
        epistemicStatus := .conjecture }
    ]

theorem confucianTraditionWork_matcher_partition :
    matchedStructures confucianTraditionWork = [.codeOutlivesWorld, .readoutBanNoticing, .pedagogicalProjectionLadder] ∧
      refutedStructures confucianTraditionWork = [.strictRuleNoOverride, .overrideWithoutCode, .vetoWithAccountability] ∧
      undeterminedStructures confucianTraditionWork = [.enforcementRelocated, .debtWithRelease, .scapegoat, .honourPredicate, .voluntarySignalVsMandate, .authorityGradientTrap, .escalationHardStop, .disclosureOverTaboo] :=
  ⟨rfl, rfl, rfl⟩

def confucianTradition_reading_codeOutlivesWorld : CertifiedReading CodeOutlivesWorldConclusion where
  work := confucianTraditionWork
  mapping :=
    { workId := "confucian_tradition"
      structureId := .codeOutlivesWorld
      bindings :=
        [ ⟨"h_archaic_code_preserved", .archaicCodePreserved, ["cf_ev2"], "JUDGEMENT: Confucian Tradition (Analects, Mencius, Han Feizi contrast — Legge PD / Classical Chinese) attests archaic_code_preserved via Analects IX.3 & Mencius IV.A.17 (Silk cap & drowning sister-in-law quan).", .judgement⟩
        , ⟨"h_world_condition_drifted", .worldConditionDrifted, ["cf_ev2"], "JUDGEMENT: Confucian Tradition (Analects, Mencius, Han Feizi contrast — Legge PD / Classical Chinese) attests world_condition_drifted via Analects IX.3 & Mencius IV.A.17 (Silk cap & drowning sister-in-law quan).", .judgement⟩
        , ⟨"h_informal_workaround_or_reset", .informalWorkaroundOrReset, ["cf_ev2"], "JUDGEMENT: Confucian Tradition (Analects, Mencius, Han Feizi contrast — Legge PD / Classical Chinese) attests informal_workaround_or_reset via Analects IX.3 & Mencius IV.A.17 (Silk cap & drowning sister-in-law quan).", .judgement⟩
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

def confucianTradition_reading_readoutBanNoticing : CertifiedReading ReadoutBanNoticingConclusion where
  work := confucianTraditionWork
  mapping :=
    { workId := "confucian_tradition"
      structureId := .readoutBanNoticing
      bindings :=
        [ ⟨"h_informative_feature_suppressed", .informativeFeatureSuppressed, ["cf_ev3"], "JUDGEMENT: Confucian Tradition (Analects, Mencius, Han Feizi contrast — Legge PD / Classical Chinese) attests informative_feature_suppressed via Analects XIII.3, Mencius I.B.8 & VII.B.14 (Rectification of names & sovereign accountability).", .judgement⟩
        , ⟨"h_capability_or_truth_degraded", .capabilityOrTruthDegraded, ["cf_ev3"], "JUDGEMENT: Confucian Tradition (Analects, Mencius, Han Feizi contrast — Legge PD / Classical Chinese) attests capability_or_truth_degraded via Analects XIII.3, Mencius I.B.8 & VII.B.14 (Rectification of names & sovereign accountability).", .judgement⟩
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

def confucianTradition_reading_pedagogicalProjectionLadder : CertifiedReading PedagogicalProjectionLadderConclusion where
  work := confucianTraditionWork
  mapping :=
    { workId := "confucian_tradition"
      structureId := .pedagogicalProjectionLadder
      bindings :=
        [ ⟨"h_finite_teaching_as_raft", .finiteTeachingAsRaft, ["cf_ev1"], "JUDGEMENT: Confucian Tradition (Analects, Mencius, Han Feizi contrast — Legge PD / Classical Chinese) attests finite_teaching_as_raft via Analects II.3, III.3, IV.10 (Ritual as projection toward ren).", .judgement⟩
        , ⟨"h_attachment_to_form_rejected", .attachmentToFormRejected, ["cf_ev1"], "JUDGEMENT: Confucian Tradition (Analects, Mencius, Han Feizi contrast — Legge PD / Classical Chinese) attests attachment_to_form_rejected via Analects II.3, III.3, IV.10 (Ritual as projection toward ren).", .judgement⟩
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

/-! ## Laozi, Daodejing (Tao Teh King, trans. James Legge, 1891) -/

/-- **CONJECTURE:** Encoded event list for Laozi, Daodejing (Tao Teh King, trans. James Legge, 1891). -/
def daoistDaodejingWork : EncodedWork where
  workId := "daoist_daodejing"
  title := "Laozi, Daodejing (Tao Teh King, trans. James Legge, 1891)"
  licenceSummary := "Project Gutenberg eBook #216: Laozi, The Tao Teh King (Daodejing), translated by James Legge (1891, SBE Vol. 39, d. 1897, Public Domain)."
  events :=
    [ { eventId := "ddj_ev1"
        passageRef := "Daodejing Ch. 1, 18, 38 (Unnameable Dao vs coercive propriety)"
        summary := "Named rules cannot capture the enduring Dao; rigid moral codes and bared-arm propriety emerge only after spontaneous harmony fades."
        asserted := [.finiteCodeEnforced, .overrideRemoved, .moralComplexityExceedsCode, .finiteTeachingAsRaft, .attachmentToFormRejected]
        refuted := []
        epistemicStatus := .conjecture }
    , { eventId := "ddj_ev2"
        passageRef := "Daodejing Ch. 17, 57, 58 (Multiplying prohibitions & authority decay)"
        summary := "Multiplying prohibitions impoverishes subjects and breeds thieves; intrusive correction distorts truth and steepening coercive authority destroys trust."
        asserted := [.archaicCodePreserved, .worldConditionDrifted, .informalWorkaroundOrReset, .informativeFeatureSuppressed, .capabilityOrTruthDegraded, .steepAuthorityGradient, .singleCutBiasesJudgement]
        refuted := []
        epistemicStatus := .conjecture }
    , { eventId := "ddj_ev3"
        passageRef := "Daodejing Ch. 31, 75, 79 (Left-hand debt tally & restraint of force)"
        summary := "Extractive taxation causes famine; the sage holds the debtor's left-hand tally without enforcing exaction, and restricts arms strictly to reluctant necessity."
        asserted := [.debtQuantifiedAndEnforced, .periodicOrHardshipRelease, .unresetAccumulationRuin]
        refuted := [.silentCatastrophicIrreversibleHarm]
        epistemicStatus := .conjecture }
    ]

theorem daoistDaodejingWork_matcher_partition :
    matchedStructures daoistDaodejingWork = [.strictRuleNoOverride, .debtWithRelease, .codeOutlivesWorld, .readoutBanNoticing, .authorityGradientTrap, .pedagogicalProjectionLadder] ∧
      refutedStructures daoistDaodejingWork = [.escalationHardStop] ∧
      undeterminedStructures daoistDaodejingWork = [.enforcementRelocated, .scapegoat, .honourPredicate, .overrideWithoutCode, .voluntarySignalVsMandate, .vetoWithAccountability, .disclosureOverTaboo] :=
  ⟨rfl, rfl, rfl⟩

def daoistDaodejing_reading_strictRuleNoOverride : CertifiedReading StrictRuleNoOverrideConclusion where
  work := daoistDaodejingWork
  mapping :=
    { workId := "daoist_daodejing"
      structureId := .strictRuleNoOverride
      bindings :=
        [ ⟨"h_finite_code_enforced", .finiteCodeEnforced, ["ddj_ev1"], "JUDGEMENT: Laozi, Daodejing (Tao Teh King, trans. James Legge, 1891) attests finite_code_enforced via Daodejing Ch. 1, 18, 38 (Unnameable Dao vs coercive propriety).", .judgement⟩
        , ⟨"h_override_removed", .overrideRemoved, ["ddj_ev1"], "JUDGEMENT: Laozi, Daodejing (Tao Teh King, trans. James Legge, 1891) attests override_removed via Daodejing Ch. 1, 18, 38 (Unnameable Dao vs coercive propriety).", .judgement⟩
        , ⟨"h_moral_complexity_exceeds_code", .moralComplexityExceedsCode, ["ddj_ev1"], "JUDGEMENT: Laozi, Daodejing (Tao Teh King, trans. James Legge, 1891) attests moral_complexity_exceeds_code via Daodejing Ch. 1, 18, 38 (Unnameable Dao vs coercive propriety).", .judgement⟩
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

def daoistDaodejing_reading_debtWithRelease : CertifiedReading DebtWithReleaseConclusion where
  work := daoistDaodejingWork
  mapping :=
    { workId := "daoist_daodejing"
      structureId := .debtWithRelease
      bindings :=
        [ ⟨"h_debt_quantified", .debtQuantifiedAndEnforced, ["ddj_ev3"], "JUDGEMENT: Laozi, Daodejing (Tao Teh King, trans. James Legge, 1891) attests debt_quantified_and_enforced via Daodejing Ch. 31, 75, 79 (Left-hand debt tally & restraint of force).", .judgement⟩
        , ⟨"h_periodic_or_hardship_release", .periodicOrHardshipRelease, ["ddj_ev3"], "JUDGEMENT: Laozi, Daodejing (Tao Teh King, trans. James Legge, 1891) attests periodic_or_hardship_release via Daodejing Ch. 31, 75, 79 (Left-hand debt tally & restraint of force).", .judgement⟩
        , ⟨"h_unreset_accumulation_ruin", .unresetAccumulationRuin, ["ddj_ev3"], "JUDGEMENT: Laozi, Daodejing (Tao Teh King, trans. James Legge, 1891) attests unreset_accumulation_ruin via Daodejing Ch. 31, 75, 79 (Left-hand debt tally & restraint of force).", .judgement⟩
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

def daoistDaodejing_reading_codeOutlivesWorld : CertifiedReading CodeOutlivesWorldConclusion where
  work := daoistDaodejingWork
  mapping :=
    { workId := "daoist_daodejing"
      structureId := .codeOutlivesWorld
      bindings :=
        [ ⟨"h_archaic_code_preserved", .archaicCodePreserved, ["ddj_ev2"], "JUDGEMENT: Laozi, Daodejing (Tao Teh King, trans. James Legge, 1891) attests archaic_code_preserved via Daodejing Ch. 17, 57, 58 (Multiplying prohibitions & authority decay).", .judgement⟩
        , ⟨"h_world_condition_drifted", .worldConditionDrifted, ["ddj_ev2"], "JUDGEMENT: Laozi, Daodejing (Tao Teh King, trans. James Legge, 1891) attests world_condition_drifted via Daodejing Ch. 17, 57, 58 (Multiplying prohibitions & authority decay).", .judgement⟩
        , ⟨"h_informal_workaround_or_reset", .informalWorkaroundOrReset, ["ddj_ev2"], "JUDGEMENT: Laozi, Daodejing (Tao Teh King, trans. James Legge, 1891) attests informal_workaround_or_reset via Daodejing Ch. 17, 57, 58 (Multiplying prohibitions & authority decay).", .judgement⟩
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

def daoistDaodejing_reading_readoutBanNoticing : CertifiedReading ReadoutBanNoticingConclusion where
  work := daoistDaodejingWork
  mapping :=
    { workId := "daoist_daodejing"
      structureId := .readoutBanNoticing
      bindings :=
        [ ⟨"h_informative_feature_suppressed", .informativeFeatureSuppressed, ["ddj_ev2"], "JUDGEMENT: Laozi, Daodejing (Tao Teh King, trans. James Legge, 1891) attests informative_feature_suppressed via Daodejing Ch. 17, 57, 58 (Multiplying prohibitions & authority decay).", .judgement⟩
        , ⟨"h_capability_or_truth_degraded", .capabilityOrTruthDegraded, ["ddj_ev2"], "JUDGEMENT: Laozi, Daodejing (Tao Teh King, trans. James Legge, 1891) attests capability_or_truth_degraded via Daodejing Ch. 17, 57, 58 (Multiplying prohibitions & authority decay).", .judgement⟩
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

def daoistDaodejing_reading_authorityGradientTrap : CertifiedReading AuthorityGradientTrapConclusion where
  work := daoistDaodejingWork
  mapping :=
    { workId := "daoist_daodejing"
      structureId := .authorityGradientTrap
      bindings :=
        [ ⟨"h_steep_authority_gradient", .steepAuthorityGradient, ["ddj_ev2"], "JUDGEMENT: Laozi, Daodejing (Tao Teh King, trans. James Legge, 1891) attests steep_authority_gradient via Daodejing Ch. 17, 57, 58 (Multiplying prohibitions & authority decay).", .judgement⟩
        , ⟨"h_single_cut_biases_judgement", .singleCutBiasesJudgement, ["ddj_ev2"], "JUDGEMENT: Laozi, Daodejing (Tao Teh King, trans. James Legge, 1891) attests single_cut_biases_judgement via Daodejing Ch. 17, 57, 58 (Multiplying prohibitions & authority decay).", .judgement⟩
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

def daoistDaodejing_reading_pedagogicalProjectionLadder : CertifiedReading PedagogicalProjectionLadderConclusion where
  work := daoistDaodejingWork
  mapping :=
    { workId := "daoist_daodejing"
      structureId := .pedagogicalProjectionLadder
      bindings :=
        [ ⟨"h_finite_teaching_as_raft", .finiteTeachingAsRaft, ["ddj_ev1"], "JUDGEMENT: Laozi, Daodejing (Tao Teh King, trans. James Legge, 1891) attests finite_teaching_as_raft via Daodejing Ch. 1, 18, 38 (Unnameable Dao vs coercive propriety).", .judgement⟩
        , ⟨"h_attachment_to_form_rejected", .attachmentToFormRejected, ["ddj_ev1"], "JUDGEMENT: Laozi, Daodejing (Tao Teh King, trans. James Legge, 1891) attests attachment_to_form_rejected via Daodejing Ch. 1, 18, 38 (Unnameable Dao vs coercive propriety).", .judgement⟩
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

/-! ## Stoic Tradition (Epictetus & Marcus Aurelius, trans. George Long, 1862/1877) -/

/-- **CONJECTURE:** Encoded event list for Stoic Tradition (Epictetus & Marcus Aurelius, trans. George Long, 1862/1877). -/
def stoicTraditionWork : EncodedWork where
  workId := "stoic_tradition"
  title := "Stoic Tradition (Epictetus & Marcus Aurelius, trans. George Long, 1862/1877)"
  licenceSummary := "Project Gutenberg eBook #10661: Epictetus, A Selection from the Discourses of Epictetus with the Encheiridion, translated by George Long (1877, d. 1879, Public Domain)."
  events :=
    [ { eventId := "sto_ev1"
        passageRef := "Epictetus Ench. I, V, XLIX & Marcus Med. VIII.47 (Dichotomy of control as readout)"
        summary := "Separates controllable internal judgement (prohairesis) from externals; distorted impressions degrade truth until audited, and doctrinal treatises are mere tools for living."
        asserted := [.informativeFeatureSuppressed, .capabilityOrTruthDegraded, .finiteTeachingAsRaft, .attachmentToFormRejected]
        refuted := []
        epistemicStatus := .conjecture }
    , { eventId := "sto_ev2"
        passageRef := "Epictetus Disc. I.1, Ench. XX & Marcus Med. I.14, VI.6 (Sovereign will & non-mimetic honour)"
        summary := "External chains cannot override internal volition; equal law and freedom of speech anchor polity; refusal to treat insult as injury dissolves honour-yield vulnerability."
        asserted := [.honestDisclosureWithChoice, .auditOrPersonalAccountability]
        refuted := [.overrideRemoved, .delegatedWithDeniability, .yieldDestroysStanding]
        epistemicStatus := .conjecture }
    ]

theorem stoicTraditionWork_matcher_partition :
    matchedStructures stoicTraditionWork = [.readoutBanNoticing, .pedagogicalProjectionLadder] ∧
      refutedStructures stoicTraditionWork = [.strictRuleNoOverride, .honourPredicate, .vetoWithAccountability] ∧
      undeterminedStructures stoicTraditionWork = [.enforcementRelocated, .debtWithRelease, .scapegoat, .codeOutlivesWorld, .overrideWithoutCode, .voluntarySignalVsMandate, .authorityGradientTrap, .escalationHardStop, .disclosureOverTaboo] :=
  ⟨rfl, rfl, rfl⟩

def stoicTradition_reading_readoutBanNoticing : CertifiedReading ReadoutBanNoticingConclusion where
  work := stoicTraditionWork
  mapping :=
    { workId := "stoic_tradition"
      structureId := .readoutBanNoticing
      bindings :=
        [ ⟨"h_informative_feature_suppressed", .informativeFeatureSuppressed, ["sto_ev1"], "JUDGEMENT: Stoic Tradition (Epictetus & Marcus Aurelius, trans. George Long, 1862/1877) attests informative_feature_suppressed via Epictetus Ench. I, V, XLIX & Marcus Med. VIII.47 (Dichotomy of control as readout).", .judgement⟩
        , ⟨"h_capability_or_truth_degraded", .capabilityOrTruthDegraded, ["sto_ev1"], "JUDGEMENT: Stoic Tradition (Epictetus & Marcus Aurelius, trans. George Long, 1862/1877) attests capability_or_truth_degraded via Epictetus Ench. I, V, XLIX & Marcus Med. VIII.47 (Dichotomy of control as readout).", .judgement⟩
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

def stoicTradition_reading_pedagogicalProjectionLadder : CertifiedReading PedagogicalProjectionLadderConclusion where
  work := stoicTraditionWork
  mapping :=
    { workId := "stoic_tradition"
      structureId := .pedagogicalProjectionLadder
      bindings :=
        [ ⟨"h_finite_teaching_as_raft", .finiteTeachingAsRaft, ["sto_ev1"], "JUDGEMENT: Stoic Tradition (Epictetus & Marcus Aurelius, trans. George Long, 1862/1877) attests finite_teaching_as_raft via Epictetus Ench. I, V, XLIX & Marcus Med. VIII.47 (Dichotomy of control as readout).", .judgement⟩
        , ⟨"h_attachment_to_form_rejected", .attachmentToFormRejected, ["sto_ev1"], "JUDGEMENT: Stoic Tradition (Epictetus & Marcus Aurelius, trans. George Long, 1862/1877) attests attachment_to_form_rejected via Epictetus Ench. I, V, XLIX & Marcus Med. VIII.47 (Dichotomy of control as readout).", .judgement⟩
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

/-! ## Laws of Manu / Manusmṛti (trans. Georg Bühler, 1886, SBE Vol. 25) -/

/-- **CONJECTURE:** Encoded event list for Laws of Manu / Manusmṛti (trans. Georg Bühler, 1886, SBE Vol. 25). -/
def hinduLawManuWork : EncodedWork where
  workId := "hindu_law_manu"
  title := "Laws of Manu / Manusmṛti (trans. Georg Bühler, 1886, SBE Vol. 25)"
  licenceSummary := "The Laws of Manu (Manusmṛti), translated by Georg Bühler (1886, The Sacred Books of the East Vol. 25, Clarendon Press, Oxford; d. 1898, Public Domain), hosted by Internet Sacred Text Archive."
  events :=
    [ { eventId := "mnu_ev1"
        passageRef := "Laws of Manu VIII.143, 151, 153 (Damdupat interest cap & pledge shields)"
        summary := "Quantifies loans while capping cumulative interest at double principal (damdupat), banning compound/corporal interest, and shielding productive pledges."
        asserted := [.debtQuantifiedAndEnforced, .periodicOrHardshipRelease, .unresetAccumulationRuin]
        refuted := []
        epistemicStatus := .conjecture }
    , { eventId := "mnu_ev2"
        passageRef := "Laws of Manu X.81, 104, 108 & VIII.104 (Āpad-dharma distress override)"
        summary := "Codifies āpad-dharma explicitly: under famine or mortal danger, preserving life suspends ordinary occupational, dietary, and testimonial rules without taint."
        asserted := [.finiteCodeEnforced, .moralComplexityExceedsCode, .archaicCodePreserved, .worldConditionDrifted, .informalWorkaroundOrReset]
        refuted := [.overrideRemoved]
        epistemicStatus := .conjecture }
    , { eventId := "mnu_ev3"
        passageRef := "Laws of Manu VIII.15, VIII.126, X.118 (Reflexive judicial accountability)"
        summary := "Justice violated destroys the adjudicator; sentencing requires multi-factor calibration and emergency taxation is bound to maximal protection of subjects."
        asserted := [.individualVerdictIssued, .auditOrPersonalAccountability]
        refuted := [.delegatedWithDeniability, .rulesOpaqueOrSecret]
        epistemicStatus := .conjecture }
    ]

theorem hinduLawManuWork_matcher_partition :
    matchedStructures hinduLawManuWork = [.debtWithRelease, .codeOutlivesWorld] ∧
      refutedStructures hinduLawManuWork = [.strictRuleNoOverride, .overrideWithoutCode, .vetoWithAccountability] ∧
      undeterminedStructures hinduLawManuWork = [.enforcementRelocated, .scapegoat, .honourPredicate, .voluntarySignalVsMandate, .readoutBanNoticing, .authorityGradientTrap, .escalationHardStop, .disclosureOverTaboo, .pedagogicalProjectionLadder] :=
  ⟨rfl, rfl, rfl⟩

def hinduLawManu_reading_debtWithRelease : CertifiedReading DebtWithReleaseConclusion where
  work := hinduLawManuWork
  mapping :=
    { workId := "hindu_law_manu"
      structureId := .debtWithRelease
      bindings :=
        [ ⟨"h_debt_quantified", .debtQuantifiedAndEnforced, ["mnu_ev1"], "JUDGEMENT: Laws of Manu / Manusmṛti (trans. Georg Bühler, 1886, SBE Vol. 25) attests debt_quantified_and_enforced via Laws of Manu VIII.143, 151, 153 (Damdupat interest cap & pledge shields).", .judgement⟩
        , ⟨"h_periodic_or_hardship_release", .periodicOrHardshipRelease, ["mnu_ev1"], "JUDGEMENT: Laws of Manu / Manusmṛti (trans. Georg Bühler, 1886, SBE Vol. 25) attests periodic_or_hardship_release via Laws of Manu VIII.143, 151, 153 (Damdupat interest cap & pledge shields).", .judgement⟩
        , ⟨"h_unreset_accumulation_ruin", .unresetAccumulationRuin, ["mnu_ev1"], "JUDGEMENT: Laws of Manu / Manusmṛti (trans. Georg Bühler, 1886, SBE Vol. 25) attests unreset_accumulation_ruin via Laws of Manu VIII.143, 151, 153 (Damdupat interest cap & pledge shields).", .judgement⟩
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

def hinduLawManu_reading_codeOutlivesWorld : CertifiedReading CodeOutlivesWorldConclusion where
  work := hinduLawManuWork
  mapping :=
    { workId := "hindu_law_manu"
      structureId := .codeOutlivesWorld
      bindings :=
        [ ⟨"h_archaic_code_preserved", .archaicCodePreserved, ["mnu_ev2"], "JUDGEMENT: Laws of Manu / Manusmṛti (trans. Georg Bühler, 1886, SBE Vol. 25) attests archaic_code_preserved via Laws of Manu X.81, 104, 108 & VIII.104 (Āpad-dharma distress override).", .judgement⟩
        , ⟨"h_world_condition_drifted", .worldConditionDrifted, ["mnu_ev2"], "JUDGEMENT: Laws of Manu / Manusmṛti (trans. Georg Bühler, 1886, SBE Vol. 25) attests world_condition_drifted via Laws of Manu X.81, 104, 108 & VIII.104 (Āpad-dharma distress override).", .judgement⟩
        , ⟨"h_informal_workaround_or_reset", .informalWorkaroundOrReset, ["mnu_ev2"], "JUDGEMENT: Laws of Manu / Manusmṛti (trans. Georg Bühler, 1886, SBE Vol. 25) attests informal_workaround_or_reset via Laws of Manu X.81, 104, 108 & VIII.104 (Āpad-dharma distress override).", .judgement⟩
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

/-! ## Hávamál (The Elder Edda, trans. Benjamin Thorpe 1866 + Codex Regius Old Norse) -/

/-- **CONJECTURE:** Encoded event list for Hávamál (The Elder Edda, trans. Benjamin Thorpe 1866 + Codex Regius Old Norse). -/
def norseHavamalWork : EncodedWork where
  workId := "norse_havamal"
  title := "Hávamál (The Elder Edda, trans. Benjamin Thorpe 1866 + Codex Regius Old Norse)"
  licenceSummary := "Project Gutenberg eBook #14726: The Elder Eddas of Saemund Sigfusson (Hávamál), translated by Benjamin Thorpe (1866, d. 1870, Public Domain); Old Norse text from Codex Regius via Icelandic Wikisource (Public Domain)."
  events :=
    [ { eventId := "hav_ev1"
        passageRef := "Hávamál st. 1, 38, 77, 129 (Stateless deterrence & enduring public dómr)"
        summary := "Without central policing, men stay armed on the road and live under an indelible public-audience judgement (dómr) that outlives cattle, kin, and self."
        asserted := [.weakOrAbsentCentralEnforcement, .publicAudienceMonitors, .yieldDestroysStanding]
        refuted := []
        epistemicStatus := .conjecture }
    , { eventId := "hav_ev2"
        passageRef := "Hávamál st. 25, 61, 64, 126 (The Thing assembly, hóf restraint & anti-sycophancy)"
        summary := "Poor and rich ride on equal standing to the Thing assembly; power is tempered by discretion (hóf); sycophantic echoing is rejected as false friendship."
        asserted := [.auditOrPersonalAccountability]
        refuted := [.steepAuthorityGradient, .delegatedWithDeniability]
        epistemicStatus := .conjecture }
    ]

theorem norseHavamalWork_matcher_partition :
    matchedStructures norseHavamalWork = [.honourPredicate] ∧
      refutedStructures norseHavamalWork = [.vetoWithAccountability, .authorityGradientTrap] ∧
      undeterminedStructures norseHavamalWork = [.strictRuleNoOverride, .enforcementRelocated, .debtWithRelease, .scapegoat, .codeOutlivesWorld, .overrideWithoutCode, .voluntarySignalVsMandate, .readoutBanNoticing, .escalationHardStop, .disclosureOverTaboo, .pedagogicalProjectionLadder] :=
  ⟨rfl, rfl, rfl⟩

def norseHavamal_reading_honourPredicate : CertifiedReading HonourPredicateConclusion where
  work := norseHavamalWork
  mapping :=
    { workId := "norse_havamal"
      structureId := .honourPredicate
      bindings :=
        [ ⟨"h_weak_central_enforcement", .weakOrAbsentCentralEnforcement, ["hav_ev1"], "JUDGEMENT: Hávamál (The Elder Edda, trans. Benjamin Thorpe 1866 + Codex Regius Old Norse) attests weak_or_absent_central_enforcement via Hávamál st. 1, 38, 77, 129 (Stateless deterrence & enduring public dómr).", .judgement⟩
        , ⟨"h_public_audience_monitors", .publicAudienceMonitors, ["hav_ev1"], "JUDGEMENT: Hávamál (The Elder Edda, trans. Benjamin Thorpe 1866 + Codex Regius Old Norse) attests public_audience_monitors via Hávamál st. 1, 38, 77, 129 (Stateless deterrence & enduring public dómr).", .judgement⟩
        , ⟨"h_yield_destroys_standing", .yieldDestroysStanding, ["hav_ev1"], "JUDGEMENT: Hávamál (The Elder Edda, trans. Benjamin Thorpe 1866 + Codex Regius Old Norse) attests yield_destroys_standing via Hávamál st. 1, 38, 77, 129 (Stateless deterrence & enduring public dómr).", .judgement⟩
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
  conclusion := honourPredicate_proved

/-! ## The Laws of the Twelve Tables (trans. Samuel Parsons Scott 1932 + Bruns Latin) -/

/-- **CONJECTURE:** Encoded event list for The Laws of the Twelve Tables (trans. Samuel Parsons Scott 1932 + Bruns Latin). -/
def romanTwelveTablesWork : EncodedWork where
  workId := "roman_twelve_tables"
  title := "The Laws of the Twelve Tables (trans. Samuel Parsons Scott 1932 + Bruns Latin)"
  licenceSummary := "The Laws of the Twelve Tables (Leges Duodecim Tabularum, c. 450 BCE), translated by Samuel Parsons Scott in The Civil Law, Vol. I (1932; author died 1929, Public Domain worldwide); Latin text from Bruns/Schoell reconstruction via The Latin Library (Public Domain)."
  events :=
    [ { eventId := "tt_ev1"
        passageRef := "Twelve Tables III.2, III.4, III.6-10 (Uncial interest cap, grace periods & partis secanto)"
        summary := "Caps interest, inserts 30-day grace and 60-day public market-day ransom windows, while recording the extreme archaic ruin boundary of creditor division (partis secanto)."
        asserted := [.debtQuantifiedAndEnforced, .periodicOrHardshipRelease, .unresetAccumulationRuin]
        refuted := []
        epistemicStatus := .conjecture }
    , { eventId := "tt_ev2"
        passageRef := "Twelve Tables I.7, VII.9, VII.13, XI.1 (Public court relocation & statutory reset)"
        summary := "Channels private feud into Forum adjudication with talio ceilings and accidental-homicide ram substitution, and embeds formal statutory reset so later popular votes supersede obsolete law."
        asserted := [.enforcementTierShifted, .demandConservedAcrossShift, .tierViolenceRateOrdered, .archaicCodePreserved, .worldConditionDrifted, .informalWorkaroundOrReset]
        refuted := [.overrideRemoved, .rulesOpaqueOrSecret]
        epistemicStatus := .conjecture }
    , { eventId := "tt_ev3"
        passageRef := "Twelve Tables VII.17, IX.1, IX.3 (No privilegia & capital judicial accountability)"
        summary := "Bans private-favour statutes (privilegia), makes patron fraud against clients accursed (sacer esto), and punishes bribed judges with death."
        asserted := [.individualVerdictIssued, .auditOrPersonalAccountability]
        refuted := [.delegatedWithDeniability]
        epistemicStatus := .conjecture }
    ]

theorem romanTwelveTablesWork_matcher_partition :
    matchedStructures romanTwelveTablesWork = [.enforcementRelocated, .debtWithRelease, .codeOutlivesWorld] ∧
      refutedStructures romanTwelveTablesWork = [.strictRuleNoOverride, .overrideWithoutCode, .vetoWithAccountability] ∧
      undeterminedStructures romanTwelveTablesWork = [.scapegoat, .honourPredicate, .voluntarySignalVsMandate, .readoutBanNoticing, .authorityGradientTrap, .escalationHardStop, .disclosureOverTaboo, .pedagogicalProjectionLadder] :=
  ⟨rfl, rfl, rfl⟩

def romanTwelveTables_reading_enforcementRelocated : CertifiedReading EnforcementRelocatedConclusion where
  work := romanTwelveTablesWork
  mapping :=
    { workId := "roman_twelve_tables"
      structureId := .enforcementRelocated
      bindings :=
        [ ⟨"h_enforcement_tier_shifted", .enforcementTierShifted, ["tt_ev2"], "JUDGEMENT: The Laws of the Twelve Tables (trans. Samuel Parsons Scott 1932 + Bruns Latin) attests enforcement_tier_shifted via Twelve Tables I.7, VII.9, VII.13, XI.1 (Public court relocation & statutory reset).", .judgement⟩
        , ⟨"h_demand_conserved", .demandConservedAcrossShift, ["tt_ev2"], "JUDGEMENT: The Laws of the Twelve Tables (trans. Samuel Parsons Scott 1932 + Bruns Latin) attests demand_conserved_across_shift via Twelve Tables I.7, VII.9, VII.13, XI.1 (Public court relocation & statutory reset).", .judgement⟩
        , ⟨"h_tier_violence_ordered", .tierViolenceRateOrdered, ["tt_ev2"], "JUDGEMENT: The Laws of the Twelve Tables (trans. Samuel Parsons Scott 1932 + Bruns Latin) attests tier_violence_rate_ordered via Twelve Tables I.7, VII.9, VII.13, XI.1 (Public court relocation & statutory reset).", .judgement⟩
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

def romanTwelveTables_reading_debtWithRelease : CertifiedReading DebtWithReleaseConclusion where
  work := romanTwelveTablesWork
  mapping :=
    { workId := "roman_twelve_tables"
      structureId := .debtWithRelease
      bindings :=
        [ ⟨"h_debt_quantified", .debtQuantifiedAndEnforced, ["tt_ev1"], "JUDGEMENT: The Laws of the Twelve Tables (trans. Samuel Parsons Scott 1932 + Bruns Latin) attests debt_quantified_and_enforced via Twelve Tables III.2, III.4, III.6-10 (Uncial interest cap, grace periods & partis secanto).", .judgement⟩
        , ⟨"h_periodic_or_hardship_release", .periodicOrHardshipRelease, ["tt_ev1"], "JUDGEMENT: The Laws of the Twelve Tables (trans. Samuel Parsons Scott 1932 + Bruns Latin) attests periodic_or_hardship_release via Twelve Tables III.2, III.4, III.6-10 (Uncial interest cap, grace periods & partis secanto).", .judgement⟩
        , ⟨"h_unreset_accumulation_ruin", .unresetAccumulationRuin, ["tt_ev1"], "JUDGEMENT: The Laws of the Twelve Tables (trans. Samuel Parsons Scott 1932 + Bruns Latin) attests unreset_accumulation_ruin via Twelve Tables III.2, III.4, III.6-10 (Uncial interest cap, grace periods & partis secanto).", .judgement⟩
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

def romanTwelveTables_reading_codeOutlivesWorld : CertifiedReading CodeOutlivesWorldConclusion where
  work := romanTwelveTablesWork
  mapping :=
    { workId := "roman_twelve_tables"
      structureId := .codeOutlivesWorld
      bindings :=
        [ ⟨"h_archaic_code_preserved", .archaicCodePreserved, ["tt_ev2"], "JUDGEMENT: The Laws of the Twelve Tables (trans. Samuel Parsons Scott 1932 + Bruns Latin) attests archaic_code_preserved via Twelve Tables I.7, VII.9, VII.13, XI.1 (Public court relocation & statutory reset).", .judgement⟩
        , ⟨"h_world_condition_drifted", .worldConditionDrifted, ["tt_ev2"], "JUDGEMENT: The Laws of the Twelve Tables (trans. Samuel Parsons Scott 1932 + Bruns Latin) attests world_condition_drifted via Twelve Tables I.7, VII.9, VII.13, XI.1 (Public court relocation & statutory reset).", .judgement⟩
        , ⟨"h_informal_workaround_or_reset", .informalWorkaroundOrReset, ["tt_ev2"], "JUDGEMENT: The Laws of the Twelve Tables (trans. Samuel Parsons Scott 1932 + Bruns Latin) attests informal_workaround_or_reset via Twelve Tables I.7, VII.9, VII.13, XI.1 (Public court relocation & statutory reset).", .judgement⟩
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

/-! ## Benedict of Nursia, The Rule of St. Benedict (trans. Ernest F. Henderson, 1892) -/

/-- **CONJECTURE:** Encoded event list for Benedict of Nursia, The Rule of St. Benedict (trans. Ernest F. Henderson, 1892). -/
def benedictRuleWork : EncodedWork where
  workId := "benedict_rule"
  title := "Benedict of Nursia, The Rule of St. Benedict (trans. Ernest F. Henderson, 1892)"
  licenceSummary := "Benedict of Nursia, The Rule of St. Benedict (c. 516 CE), translated by Ernest Flagg Henderson in Select Historical Documents of the Middle Ages (London: George Bell and Sons, 1892; d. 1928, Public Domain worldwide), via English Wikisource."
  events :=
    [ { eventId := "ben_ev1"
        passageRef := "Rule of St. Benedict Ch. 3, 58, 68 (Universal counsel & free disclosed choice)"
        summary := "Reads the entire Rule aloud three times and hands choice back freely; summons the whole congregation including the youngest to counsel; gives brothers a calm channel to report impossible burdens."
        asserted := [.finiteCodeEnforced, .moralComplexityExceedsCode, .honestDisclosureWithChoice, .auditOrPersonalAccountability]
        refuted := [.overrideRemoved, .steepAuthorityGradient, .rulesOpaqueOrSecret, .delegatedWithDeniability]
        epistemicStatus := .conjecture }
    , { eventId := "ben_ev2"
        passageRef := "Rule of St. Benedict Ch. 36, 37, 39, 55, 64 (Abbot's discretion built into the Rule)"
        summary := "Discretion ('mother of virtues') continuously adapts dietary, clothing, fasting, and labour rules to illness, age, climate, and workload so the strong strive and the weak do not flee."
        asserted := [.archaicCodePreserved, .worldConditionDrifted, .informalWorkaroundOrReset]
        refuted := []
        epistemicStatus := .conjecture }
    , { eventId := "ben_ev3"
        passageRef := "Rule of St. Benedict Prologue & Ch. 73 ('Least of beginnings')"
        summary := "Explicitly closes by declaring that not every just observance is decreed in this Rule, framing the text as a provisional beginner's raft."
        asserted := [.finiteTeachingAsRaft, .attachmentToFormRejected]
        refuted := []
        epistemicStatus := .conjecture }
    ]

theorem benedictRuleWork_matcher_partition :
    matchedStructures benedictRuleWork = [.codeOutlivesWorld, .pedagogicalProjectionLadder] ∧
      refutedStructures benedictRuleWork = [.strictRuleNoOverride, .overrideWithoutCode, .vetoWithAccountability, .authorityGradientTrap] ∧
      undeterminedStructures benedictRuleWork = [.enforcementRelocated, .debtWithRelease, .scapegoat, .honourPredicate, .voluntarySignalVsMandate, .readoutBanNoticing, .escalationHardStop, .disclosureOverTaboo] :=
  ⟨rfl, rfl, rfl⟩

def benedictRule_reading_codeOutlivesWorld : CertifiedReading CodeOutlivesWorldConclusion where
  work := benedictRuleWork
  mapping :=
    { workId := "benedict_rule"
      structureId := .codeOutlivesWorld
      bindings :=
        [ ⟨"h_archaic_code_preserved", .archaicCodePreserved, ["ben_ev2"], "JUDGEMENT: Benedict of Nursia, The Rule of St. Benedict (trans. Ernest F. Henderson, 1892) attests archaic_code_preserved via Rule of St. Benedict Ch. 36, 37, 39, 55, 64 (Abbot's discretion built into the Rule).", .judgement⟩
        , ⟨"h_world_condition_drifted", .worldConditionDrifted, ["ben_ev2"], "JUDGEMENT: Benedict of Nursia, The Rule of St. Benedict (trans. Ernest F. Henderson, 1892) attests world_condition_drifted via Rule of St. Benedict Ch. 36, 37, 39, 55, 64 (Abbot's discretion built into the Rule).", .judgement⟩
        , ⟨"h_informal_workaround_or_reset", .informalWorkaroundOrReset, ["ben_ev2"], "JUDGEMENT: Benedict of Nursia, The Rule of St. Benedict (trans. Ernest F. Henderson, 1892) attests informal_workaround_or_reset via Rule of St. Benedict Ch. 36, 37, 39, 55, 64 (Abbot's discretion built into the Rule).", .judgement⟩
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

def benedictRule_reading_pedagogicalProjectionLadder : CertifiedReading PedagogicalProjectionLadderConclusion where
  work := benedictRuleWork
  mapping :=
    { workId := "benedict_rule"
      structureId := .pedagogicalProjectionLadder
      bindings :=
        [ ⟨"h_finite_teaching_as_raft", .finiteTeachingAsRaft, ["ben_ev3"], "JUDGEMENT: Benedict of Nursia, The Rule of St. Benedict (trans. Ernest F. Henderson, 1892) attests finite_teaching_as_raft via Rule of St. Benedict Prologue & Ch. 73 ('Least of beginnings').", .judgement⟩
        , ⟨"h_attachment_to_form_rejected", .attachmentToFormRejected, ["ben_ev3"], "JUDGEMENT: Benedict of Nursia, The Rule of St. Benedict (trans. Ernest F. Henderson, 1892) attests attachment_to_form_rejected via Rule of St. Benedict Prologue & Ch. 73 ('Least of beginnings').", .judgement⟩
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

/-! ## Cross-Tradition Matcher Discoveries -/

/-- **Cross-Tradition Matcher Discovery 1 (Override-Bearing Traditions Refute StrictRuleNoOverride):**
Confucianism (Mencius IV.A.17 *quan*), Stoicism (*prohairesis*), Hindu Law (Manu *āpad-dharma*),
Roman Twelve Tables (Table XI.1 statutory reset), and the Rule of St. Benedict (abbot's discretion)
all deterministically **refute** `StrictRuleNoOverride` under the 14-structure matcher — contrasting
sharply with Daoist *Daodejing*, which matches all 5 structures of *Zhuangzi* and Blake plus `DebtWithRelease`. -/
theorem traditions_batch2_override_vs_strict_rule_discovery :
    (.strictRuleNoOverride ∈ refutedStructures confucianTraditionWork) ∧
      (.strictRuleNoOverride ∈ refutedStructures stoicTraditionWork) ∧
      (.strictRuleNoOverride ∈ refutedStructures hinduLawManuWork) ∧
      (.strictRuleNoOverride ∈ refutedStructures romanTwelveTablesWork) ∧
      (.strictRuleNoOverride ∈ refutedStructures benedictRuleWork) ∧
      (∀ s ∈ matchedStructures zhuangziWork, s ∈ matchedStructures daoistDaodejingWork) ∧
      (.debtWithRelease ∈ matchedStructures daoistDaodejingWork) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_, by decide⟩
  intro s hs
  revert s hs
  decide

/-- **Cross-Tradition Matcher Discovery 2 (Benedict & Bhagavad Gita Share Shallow-Gradient Choice):**
Both the *Rule of St. Benedict* (Ch. 3, Ch. 58, Ch. 73) and the *Bhagavad Gita* (18.63, 18.66)
match `PedagogicalProjectionLadder` while deterministically refuting `AuthorityGradientTrap`
and `OverrideWithoutCode`. -/
theorem benedict_and_gita_matcher_convergence :
    (.pedagogicalProjectionLadder ∈ matchedStructures benedictRuleWork) ∧
      (.pedagogicalProjectionLadder ∈ matchedStructures bhagavadGitaWork) ∧
      (.authorityGradientTrap ∈ refutedStructures benedictRuleWork) ∧
      (.authorityGradientTrap ∈ refutedStructures bhagavadGitaWork) ∧
      (.overrideWithoutCode ∈ refutedStructures benedictRuleWork) ∧
      (.overrideWithoutCode ∈ refutedStructures bhagavadGitaWork) :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- **Cross-Tradition Matcher Discovery 3 (Hávamál Matches HonourPredicate; Stoicism Refutes It):**
*Hávamál* matches `HonourPredicate` identically to stateless honour culture, whereas Stoicism
(Epictetus Ench. XX; Marcus Aurelius Med. VI.6) deterministically refutes `HonourPredicate`
by severing public insult from personal standing. -/
theorem havamal_vs_stoic_honour_predicate_polarity :
    (.honourPredicate ∈ matchedStructures norseHavamalWork) ∧
      (.honourPredicate ∈ refutedStructures stoicTraditionWork) :=
  ⟨by decide, by decide⟩

end

end FortyTwo.Catalogue.TraditionsBatch2Trials
