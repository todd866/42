/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import FortyTwo.Primitives
import FortyTwo.DebtOverride

/-!
# Pilot Religious and Legal Corpus Encoded as Projections

Encodes all 125 pilot passages across five traditions (`jewish`, `buddhist`, `christian`,
`islamic`, `ancientNearEasternLaw`) and five parallel themes as formal projections toward
the undefined good (`FortyTwo.Primitives.UndefinedGood`), never as closed definitions.

Every textual identification carries `ClaimStatus.conjecture` (verified by
`all_corpus_identifications_conjecture`). Cross-tradition theorems prove that:
* Leviticus 25:8-13 (Jubilee), Deuteronomy 15:1-3 (*shmita*), and Code of Hammurabi §117
  share the exact same canonical formal projection (`periodicDebtReset` + `periodicReset`)
  and instantiate `FortyTwo.DebtOverride.PeriodicDebtOverride`.
* Deuteronomy 24:6 (millstone pledge prohibition) and Code of Hammurabi §241 (ploughing ox
  distraint prohibition) share the exact same canonical livelihood-pledge-shield projection.
* No finite subset of corpus objective projections can equal an `UndefinedGood` on a
  sufficiently rich state space (`corpus_projections_cannot_define_good`).
-/

namespace FortyTwo.Corpus

open FortyTwo.Primitives
open FortyTwo.DebtOverride

/-- Source tradition represented in the 42 corpus. -/
inductive Tradition : Type
  | jewish
  | buddhist
  | christian
  | islamic
  | ancientNearEasternLaw
  | literature
  | confucian
  | daoist
  | stoic
  | hinduLaw
  | norseGermanicLaw
  | romanLaw
  | christianMonasticRule
  deriving DecidableEq, Repr

/-- Parallel thematic axis across traditions. -/
inductive Theme : Type
  | careForTheWeak
  | debtAndRelease
  | honourAndVengeance
  | theStranger
  | rulesVsPurpose
  | overrideInDistress
  deriving DecidableEq, Repr

/-- Objective projection tags pointing toward the undefined good (not definitions). -/
inductive ObjectiveProjection : Type
  | preserveLife
  | protectVulnerable
  | preserveLivelihood
  | restoreLivelihood
  | preventPermanentBondage
  | preserveJustice
  | boundRetaliation
  | exitRetaliationCycle
  | preserveCommunity
  | universalHospitality
  | subordinateRuleToPurpose
  deriving DecidableEq, Repr

/-- Circumstance presupposed by a formal passage reading. -/
inductive Circumstance : Type
  | widowOrOrphanVulnerability
  | harvestSurplusAndPoverty
  | householdAndLabourDependency
  | periodicDebtAccumulation
  | debtorHardship
  | debtCollateralEnforcement
  | cropFailureOrHardship
  | bodilyInjuryDispute
  | interpersonalOffence
  | unintentionalHarmDispute
  | statusAndHonourContest
  | strangerInPolity
  | acuteDangerToLife
  | acuteIllnessOrTravel
  | ritualVsMercyTension
  | pedagogicalCompression
  | agencyVsCoordinationTension
  | authorityGradientTrap
  deriving DecidableEq, Repr

/-- Canonical structural ruling pattern. -/
inductive RulingKind : Type
  | periodicDebtReset
  | hardshipDebtRelief
  | livelihoodPledgeShield
  | vulnerableSupportDuty
  | proportionalityCeiling
  | retaliationExit
  | strangerEqualStanding
  | strangerHospitalityDuty
  | necessityRuleOverride
  | pedagogicalNonAttachment
  | adjudicatorAccountability
  deriving DecidableEq, Repr

/-- High-dimensional override structure encoded by a passage. -/
inductive OverrideKind : Type
  | periodicReset
  | circumstanceOverride
  | proportionalityBound
  | universalInclusion
  | pedagogicalLadder
  | accountabilityCheck
  deriving DecidableEq, Repr

/-- Canonical deduplicable formal representation shared across traditions. -/
structure CanonicalProjection where
  theme : Theme
  objectives : List ObjectiveProjection
  circumstances : List Circumstance
  rulingKind : RulingKind
  overrideKind : OverrideKind
  deriving DecidableEq, Repr

/-- A single corpus passage encoded as a projection toward the undefined good. -/
structure PassageProjection where
  tradition : Tradition
  sourceId : String
  citation : String
  projection : CanonicalProjection
  contentHash : String
  status : ClaimStatus := .conjecture
  deriving DecidableEq, Repr

/-! ## Pilot Passage Declarations (125 passages; all tagged `ClaimStatus.conjecture`) -/

/-- CONJECTURE: Formal projection reading of Exodus 22:21-23 (sefaria:Exodus.22.21-23). -/
def exodus_22_21_23 : PassageProjection where
  tradition := .jewish
  sourceId := "sefaria:Exodus.22.21-23"
  citation := "Exodus 22:21-23"
  projection := {
    theme := .careForTheWeak
    objectives := [.preserveJustice, .protectVulnerable]
    circumstances := [.widowOrOrphanVulnerability]
    rulingKind := .vulnerableSupportDuty
    overrideKind := .universalInclusion
  }
  contentHash := "26a3b278fdb7e4786c7cce130ec53f9cdd630e7466f4ff7aa91bbc6c6c33b4f8"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Leviticus 19:9-10 (sefaria:Leviticus.19.9-10). -/
def leviticus_19_9_10 : PassageProjection where
  tradition := .jewish
  sourceId := "sefaria:Leviticus.19.9-10"
  citation := "Leviticus 19:9-10"
  projection := {
    theme := .careForTheWeak
    objectives := [.preserveLivelihood, .protectVulnerable]
    circumstances := [.harvestSurplusAndPoverty]
    rulingKind := .vulnerableSupportDuty
    overrideKind := .universalInclusion
  }
  contentHash := "98b1cc7c42d1914ac761743380efb98b56f1d1235d63f06d1a12129936bbad7a"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Deuteronomy 24:17-18 (sefaria:Deuteronomy.24.17-18). -/
def deuteronomy_24_17_18 : PassageProjection where
  tradition := .jewish
  sourceId := "sefaria:Deuteronomy.24.17-18"
  citation := "Deuteronomy 24:17-18"
  projection := {
    theme := .careForTheWeak
    objectives := [.preserveJustice, .protectVulnerable]
    circumstances := [.widowOrOrphanVulnerability]
    rulingKind := .vulnerableSupportDuty
    overrideKind := .universalInclusion
  }
  contentHash := "26a3b278fdb7e4786c7cce130ec53f9cdd630e7466f4ff7aa91bbc6c6c33b4f8"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Deuteronomy 14:28-29 (sefaria:Deuteronomy.14.28-29). -/
def deuteronomy_14_28_29 : PassageProjection where
  tradition := .jewish
  sourceId := "sefaria:Deuteronomy.14.28-29"
  citation := "Deuteronomy 14:28-29"
  projection := {
    theme := .careForTheWeak
    objectives := [.preserveLivelihood, .protectVulnerable]
    circumstances := [.harvestSurplusAndPoverty]
    rulingKind := .vulnerableSupportDuty
    overrideKind := .periodicReset
  }
  contentHash := "359e00db13010c8faf16a36f34401880d9c1cf14e88259d68342697b0e3b3540"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Isaiah 1:17 (sefaria:Isaiah.1.17). -/
def isaiah_1_17 : PassageProjection where
  tradition := .jewish
  sourceId := "sefaria:Isaiah.1.17"
  citation := "Isaiah 1:17"
  projection := {
    theme := .careForTheWeak
    objectives := [.preserveJustice, .protectVulnerable]
    circumstances := [.widowOrOrphanVulnerability]
    rulingKind := .vulnerableSupportDuty
    overrideKind := .universalInclusion
  }
  contentHash := "26a3b278fdb7e4786c7cce130ec53f9cdd630e7466f4ff7aa91bbc6c6c33b4f8"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Leviticus 25:8-13 (sefaria:Leviticus.25.8-13). -/
def leviticus_25_8_13 : PassageProjection where
  tradition := .jewish
  sourceId := "sefaria:Leviticus.25.8-13"
  citation := "Leviticus 25:8-13"
  projection := {
    theme := .debtAndRelease
    objectives := [.preventPermanentBondage, .restoreLivelihood]
    circumstances := [.periodicDebtAccumulation]
    rulingKind := .periodicDebtReset
    overrideKind := .periodicReset
  }
  contentHash := "d1b015efd5ca71f100ecd3f0a41db51ee014179f434405792712e306f0a48abe"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Leviticus 25:35-37 (sefaria:Leviticus.25.35-37). -/
def leviticus_25_35_37 : PassageProjection where
  tradition := .jewish
  sourceId := "sefaria:Leviticus.25.35-37"
  citation := "Leviticus 25:35-37"
  projection := {
    theme := .debtAndRelease
    objectives := [.protectVulnerable, .restoreLivelihood]
    circumstances := [.debtorHardship]
    rulingKind := .hardshipDebtRelief
    overrideKind := .circumstanceOverride
  }
  contentHash := "d70d98eb193347c0cb39d3b16f88efe03ad68bf8d553848ad024b076612f90f1"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Deuteronomy 15:1-3 (sefaria:Deuteronomy.15.1-3). -/
def deuteronomy_15_1_3 : PassageProjection where
  tradition := .jewish
  sourceId := "sefaria:Deuteronomy.15.1-3"
  citation := "Deuteronomy 15:1-3"
  projection := {
    theme := .debtAndRelease
    objectives := [.preventPermanentBondage, .restoreLivelihood]
    circumstances := [.periodicDebtAccumulation]
    rulingKind := .periodicDebtReset
    overrideKind := .periodicReset
  }
  contentHash := "d1b015efd5ca71f100ecd3f0a41db51ee014179f434405792712e306f0a48abe"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Deuteronomy 15:7-11 (sefaria:Deuteronomy.15.7-11). -/
def deuteronomy_15_7_11 : PassageProjection where
  tradition := .jewish
  sourceId := "sefaria:Deuteronomy.15.7-11"
  citation := "Deuteronomy 15:7-11"
  projection := {
    theme := .debtAndRelease
    objectives := [.protectVulnerable, .restoreLivelihood]
    circumstances := [.debtorHardship]
    rulingKind := .hardshipDebtRelief
    overrideKind := .circumstanceOverride
  }
  contentHash := "d70d98eb193347c0cb39d3b16f88efe03ad68bf8d553848ad024b076612f90f1"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Deuteronomy 24:6 (sefaria:Deuteronomy.24.6). -/
def deuteronomy_24_6 : PassageProjection where
  tradition := .jewish
  sourceId := "sefaria:Deuteronomy.24.6"
  citation := "Deuteronomy 24:6"
  projection := {
    theme := .debtAndRelease
    objectives := [.preserveLivelihood, .protectVulnerable]
    circumstances := [.debtCollateralEnforcement]
    rulingKind := .livelihoodPledgeShield
    overrideKind := .circumstanceOverride
  }
  contentHash := "751af4852e3a29552f0f22ed941cab51f8b9fed5fe5546237328d950d533a5f4"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Exodus 21:23-25 (sefaria:Exodus.21.23-25). -/
def exodus_21_23_25 : PassageProjection where
  tradition := .jewish
  sourceId := "sefaria:Exodus.21.23-25"
  citation := "Exodus 21:23-25"
  projection := {
    theme := .honourAndVengeance
    objectives := [.boundRetaliation, .preserveJustice]
    circumstances := [.bodilyInjuryDispute]
    rulingKind := .proportionalityCeiling
    overrideKind := .proportionalityBound
  }
  contentHash := "681b9d6a9ceedbd286cb8eb205d6c21c348a2db068f26b510ebaa6a73206eba7"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Leviticus 19:18 (sefaria:Leviticus.19.18). -/
def leviticus_19_18 : PassageProjection where
  tradition := .jewish
  sourceId := "sefaria:Leviticus.19.18"
  citation := "Leviticus 19:18"
  projection := {
    theme := .honourAndVengeance
    objectives := [.exitRetaliationCycle, .preserveCommunity]
    circumstances := [.interpersonalOffence]
    rulingKind := .retaliationExit
    overrideKind := .circumstanceOverride
  }
  contentHash := "3314b524046936ad2b7e010a1a5d7f3d02753164642c5e6c53f0689ce75a433d"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Numbers 35:11-12 (sefaria:Numbers.35.11-12). -/
def numbers_35_11_12 : PassageProjection where
  tradition := .jewish
  sourceId := "sefaria:Numbers.35.11-12"
  citation := "Numbers 35:11-12"
  projection := {
    theme := .honourAndVengeance
    objectives := [.boundRetaliation, .preserveJustice]
    circumstances := [.unintentionalHarmDispute]
    rulingKind := .proportionalityCeiling
    overrideKind := .accountabilityCheck
  }
  contentHash := "fe25bfd985da3f45ae6fb11bdddea73f8730ba0d1f20a44534ca52c1dd964b82"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Proverbs 25:21-22 (sefaria:Proverbs.25.21-22). -/
def proverbs_25_21_22 : PassageProjection where
  tradition := .jewish
  sourceId := "sefaria:Proverbs.25.21-22"
  citation := "Proverbs 25:21-22"
  projection := {
    theme := .honourAndVengeance
    objectives := [.exitRetaliationCycle, .preserveCommunity]
    circumstances := [.interpersonalOffence]
    rulingKind := .retaliationExit
    overrideKind := .circumstanceOverride
  }
  contentHash := "3314b524046936ad2b7e010a1a5d7f3d02753164642c5e6c53f0689ce75a433d"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Pirkei Avot 4:1 (sefaria:Pirkei_Avot.4.1). -/
def pirkei_avot_4_1 : PassageProjection where
  tradition := .jewish
  sourceId := "sefaria:Pirkei_Avot.4.1"
  citation := "Pirkei Avot 4:1"
  projection := {
    theme := .honourAndVengeance
    objectives := [.exitRetaliationCycle, .preserveCommunity]
    circumstances := [.statusAndHonourContest]
    rulingKind := .retaliationExit
    overrideKind := .pedagogicalLadder
  }
  contentHash := "428185d9e93b32df7f2d6e89a1805874385f593efb4afee7750928a84ebb4e87"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Exodus 22:20 (sefaria:Exodus.22.20). -/
def exodus_22_20 : PassageProjection where
  tradition := .jewish
  sourceId := "sefaria:Exodus.22.20"
  citation := "Exodus 22:20"
  projection := {
    theme := .theStranger
    objectives := [.preserveJustice, .universalHospitality]
    circumstances := [.strangerInPolity]
    rulingKind := .strangerHospitalityDuty
    overrideKind := .universalInclusion
  }
  contentHash := "ecdd09274c5603b99fcfd6351e77f2af82538044e1dd970a9839ab2cc4b04825"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Exodus 23:9 (sefaria:Exodus.23.9). -/
def exodus_23_9 : PassageProjection where
  tradition := .jewish
  sourceId := "sefaria:Exodus.23.9"
  citation := "Exodus 23:9"
  projection := {
    theme := .theStranger
    objectives := [.preserveJustice, .universalHospitality]
    circumstances := [.strangerInPolity]
    rulingKind := .strangerHospitalityDuty
    overrideKind := .universalInclusion
  }
  contentHash := "ecdd09274c5603b99fcfd6351e77f2af82538044e1dd970a9839ab2cc4b04825"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Leviticus 19:33-34 (sefaria:Leviticus.19.33-34). -/
def leviticus_19_33_34 : PassageProjection where
  tradition := .jewish
  sourceId := "sefaria:Leviticus.19.33-34"
  citation := "Leviticus 19:33-34"
  projection := {
    theme := .theStranger
    objectives := [.preserveJustice, .universalHospitality]
    circumstances := [.strangerInPolity]
    rulingKind := .strangerEqualStanding
    overrideKind := .universalInclusion
  }
  contentHash := "5776f1e2178c1bb9fa3afb457c59eaf2af11e6459897248b1c2679aacc34d243"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Deuteronomy 10:18-19 (sefaria:Deuteronomy.10.18-19). -/
def deuteronomy_10_18_19 : PassageProjection where
  tradition := .jewish
  sourceId := "sefaria:Deuteronomy.10.18-19"
  citation := "Deuteronomy 10:18-19"
  projection := {
    theme := .theStranger
    objectives := [.protectVulnerable, .universalHospitality]
    circumstances := [.strangerInPolity]
    rulingKind := .strangerHospitalityDuty
    overrideKind := .universalInclusion
  }
  contentHash := "e09e42b539290f17daddfecf0582705d4c91d95142d7f187dbb6733f937d15f2"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Numbers 15:15-16 (sefaria:Numbers.15.15-16). -/
def numbers_15_15_16 : PassageProjection where
  tradition := .jewish
  sourceId := "sefaria:Numbers.15.15-16"
  citation := "Numbers 15:15-16"
  projection := {
    theme := .theStranger
    objectives := [.preserveJustice, .universalHospitality]
    circumstances := [.strangerInPolity]
    rulingKind := .strangerEqualStanding
    overrideKind := .universalInclusion
  }
  contentHash := "5776f1e2178c1bb9fa3afb457c59eaf2af11e6459897248b1c2679aacc34d243"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Leviticus 18:5 (sefaria:Leviticus.18.5). -/
def leviticus_18_5 : PassageProjection where
  tradition := .jewish
  sourceId := "sefaria:Leviticus.18.5"
  citation := "Leviticus 18:5"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveLife, .subordinateRuleToPurpose]
    circumstances := [.acuteDangerToLife]
    rulingKind := .necessityRuleOverride
    overrideKind := .circumstanceOverride
  }
  contentHash := "befdd39077ca956debef4c8008558699fee90925edef7649d91f5285466d9c91"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Hosea 6:6 (sefaria:Hosea.6.6). -/
def hosea_6_6 : PassageProjection where
  tradition := .jewish
  sourceId := "sefaria:Hosea.6.6"
  citation := "Hosea 6:6"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveJustice, .subordinateRuleToPurpose]
    circumstances := [.ritualVsMercyTension]
    rulingKind := .necessityRuleOverride
    overrideKind := .pedagogicalLadder
  }
  contentHash := "051052cf21e032c7c64e441ca2db7f5617a552ff16c6422819266c0253d81b0f"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Micah 6:8 (sefaria:Micah.6.8). -/
def micah_6_8 : PassageProjection where
  tradition := .jewish
  sourceId := "sefaria:Micah.6.8"
  citation := "Micah 6:8"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveJustice, .subordinateRuleToPurpose]
    circumstances := [.pedagogicalCompression]
    rulingKind := .pedagogicalNonAttachment
    overrideKind := .pedagogicalLadder
  }
  contentHash := "040c7137aed0dada8ae19e0c58be5e69f493750c89778c41c1eb66888da5e721"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Pirkei Avot 1:14 (sefaria:Pirkei_Avot.1.14). -/
def pirkei_avot_1_14 : PassageProjection where
  tradition := .jewish
  sourceId := "sefaria:Pirkei_Avot.1.14"
  citation := "Pirkei Avot 1:14"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveCommunity, .subordinateRuleToPurpose]
    circumstances := [.agencyVsCoordinationTension]
    rulingKind := .pedagogicalNonAttachment
    overrideKind := .pedagogicalLadder
  }
  contentHash := "39893ce85c735e2520daaa8e3a2a88c5dc395529f3e5f0b2dd1dead2ac5f1eb3"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Pirkei Avot 2:16 (sefaria:Pirkei_Avot.2.16). -/
def pirkei_avot_2_16 : PassageProjection where
  tradition := .jewish
  sourceId := "sefaria:Pirkei_Avot.2.16"
  citation := "Pirkei Avot 2:16"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.subordinateRuleToPurpose]
    circumstances := [.pedagogicalCompression]
    rulingKind := .pedagogicalNonAttachment
    overrideKind := .pedagogicalLadder
  }
  contentHash := "20599aeec0fa8416d738ecef6a2164f4f3804374c41df2108c67f5e54debb0fe"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of DN 31 (Siṅgālovāda Sutta) (suttacentral:dn31). -/
def dn31_sigalovada : PassageProjection where
  tradition := .buddhist
  sourceId := "suttacentral:dn31"
  citation := "DN 31 (Siṅgālovāda Sutta)"
  projection := {
    theme := .careForTheWeak
    objectives := [.preserveLivelihood, .protectVulnerable]
    circumstances := [.householdAndLabourDependency]
    rulingKind := .vulnerableSupportDuty
    overrideKind := .universalInclusion
  }
  contentHash := "51e3888aaa045c9eea5a430e210028a41e4853da50c8b95348aa6be7acbdb5bb"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of DN 26 (Cakkavattisīhanāda Sutta) (suttacentral:dn26). -/
def dn26_cakkavatti : PassageProjection where
  tradition := .buddhist
  sourceId := "suttacentral:dn26"
  citation := "DN 26 (Cakkavattisīhanāda Sutta)"
  projection := {
    theme := .careForTheWeak
    objectives := [.preserveLivelihood, .protectVulnerable]
    circumstances := [.harvestSurplusAndPoverty]
    rulingKind := .vulnerableSupportDuty
    overrideKind := .circumstanceOverride
  }
  contentHash := "8d2fdebee2bcb9ccd02e041ddec928fd7426369cd44c8759d09c2f3bd81b7881"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of AN 4.61 (Pattakamma Sutta) (suttacentral:an4.61). -/
def an4_61_pattakamma : PassageProjection where
  tradition := .buddhist
  sourceId := "suttacentral:an4.61"
  citation := "AN 4.61 (Pattakamma Sutta)"
  projection := {
    theme := .careForTheWeak
    objectives := [.preserveLivelihood, .protectVulnerable]
    circumstances := [.householdAndLabourDependency]
    rulingKind := .vulnerableSupportDuty
    overrideKind := .universalInclusion
  }
  contentHash := "51e3888aaa045c9eea5a430e210028a41e4853da50c8b95348aa6be7acbdb5bb"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Snp 1.8 (Karaṇīyametta Sutta) (suttacentral:snp1.8). -/
def snp1_8_metta : PassageProjection where
  tradition := .buddhist
  sourceId := "suttacentral:snp1.8"
  citation := "Snp 1.8 (Karaṇīyametta Sutta)"
  projection := {
    theme := .careForTheWeak
    objectives := [.preserveLife, .protectVulnerable]
    circumstances := [.widowOrOrphanVulnerability]
    rulingKind := .vulnerableSupportDuty
    overrideKind := .universalInclusion
  }
  contentHash := "699e5529de33736c7064acea6358a87a3d79dc2ce85ea5bd345e72b2367b91af"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of SN 3.19 (Aputtaka Sutta) (suttacentral:sn3.19). -/
def sn3_19_aputtaka : PassageProjection where
  tradition := .buddhist
  sourceId := "suttacentral:sn3.19"
  citation := "SN 3.19 (Aputtaka Sutta)"
  projection := {
    theme := .careForTheWeak
    objectives := [.preserveLivelihood, .protectVulnerable]
    circumstances := [.harvestSurplusAndPoverty]
    rulingKind := .vulnerableSupportDuty
    overrideKind := .universalInclusion
  }
  contentHash := "98b1cc7c42d1914ac761743380efb98b56f1d1235d63f06d1a12129936bbad7a"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of AN 6.45 (Iṇa Sutta) (suttacentral:an6.45). -/
def an6_45_ina : PassageProjection where
  tradition := .buddhist
  sourceId := "suttacentral:an6.45"
  citation := "AN 6.45 (Iṇa Sutta)"
  projection := {
    theme := .debtAndRelease
    objectives := [.preventPermanentBondage, .restoreLivelihood]
    circumstances := [.debtorHardship]
    rulingKind := .hardshipDebtRelief
    overrideKind := .circumstanceOverride
  }
  contentHash := "cd6c422e30b5005083e4f1912f6e0e4cec3e3b1f92561804a3911364e16c26fa"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of DN 2 (Sāmaññaphala Sutta) (suttacentral:dn2). -/
def dn2_samannaphala : PassageProjection where
  tradition := .buddhist
  sourceId := "suttacentral:dn2"
  citation := "DN 2 (Sāmaññaphala Sutta)"
  projection := {
    theme := .debtAndRelease
    objectives := [.preventPermanentBondage, .restoreLivelihood]
    circumstances := [.periodicDebtAccumulation]
    rulingKind := .periodicDebtReset
    overrideKind := .periodicReset
  }
  contentHash := "d1b015efd5ca71f100ecd3f0a41db51ee014179f434405792712e306f0a48abe"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of AN 4.62 (Anaṇa Sutta) (suttacentral:an4.62). -/
def an4_62_anana : PassageProjection where
  tradition := .buddhist
  sourceId := "suttacentral:an4.62"
  citation := "AN 4.62 (Anaṇa Sutta)"
  projection := {
    theme := .debtAndRelease
    objectives := [.preserveLivelihood, .restoreLivelihood]
    circumstances := [.debtorHardship]
    rulingKind := .hardshipDebtRelief
    overrideKind := .circumstanceOverride
  }
  contentHash := "5af69e398397a849d99a34b3c67ada6fb0f261a7bbccf213ece5fa2160ed6672"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of DN 5 (Kūṭadanta Sutta) (suttacentral:dn5). -/
def dn5_kutadanta : PassageProjection where
  tradition := .buddhist
  sourceId := "suttacentral:dn5"
  citation := "DN 5 (Kūṭadanta Sutta)"
  projection := {
    theme := .debtAndRelease
    objectives := [.protectVulnerable, .restoreLivelihood]
    circumstances := [.cropFailureOrHardship]
    rulingKind := .hardshipDebtRelief
    overrideKind := .circumstanceOverride
  }
  contentHash := "91c4aed5a6f29cf475e9cfdb5e3c917d7640d06207cae28a5ef97d42d9b7713b"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of AN 5.41 (Ādiya Sutta) (suttacentral:an5.41). -/
def an5_41_adiya : PassageProjection where
  tradition := .buddhist
  sourceId := "suttacentral:an5.41"
  citation := "AN 5.41 (Ādiya Sutta)"
  projection := {
    theme := .debtAndRelease
    objectives := [.preserveLivelihood, .protectVulnerable]
    circumstances := [.cropFailureOrHardship]
    rulingKind := .livelihoodPledgeShield
    overrideKind := .circumstanceOverride
  }
  contentHash := "715bfa9763a3d8e468f9c5185dcdca1dcf4e58627118e55030b0f5e6323256ee"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Dhammapada 5 (Yamakavagga) (suttacentral:dhp1-20). -/
def dhp5_hatred : PassageProjection where
  tradition := .buddhist
  sourceId := "suttacentral:dhp1-20"
  citation := "Dhammapada 5 (Yamakavagga)"
  projection := {
    theme := .honourAndVengeance
    objectives := [.exitRetaliationCycle, .preserveCommunity]
    circumstances := [.interpersonalOffence]
    rulingKind := .retaliationExit
    overrideKind := .circumstanceOverride
  }
  contentHash := "3314b524046936ad2b7e010a1a5d7f3d02753164642c5e6c53f0689ce75a433d"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of MN 21 (Kakacūpama Sutta) (suttacentral:mn21). -/
def mn21_kakacupama : PassageProjection where
  tradition := .buddhist
  sourceId := "suttacentral:mn21"
  citation := "MN 21 (Kakacūpama Sutta)"
  projection := {
    theme := .honourAndVengeance
    objectives := [.exitRetaliationCycle, .preserveCommunity]
    circumstances := [.interpersonalOffence]
    rulingKind := .retaliationExit
    overrideKind := .circumstanceOverride
  }
  contentHash := "3314b524046936ad2b7e010a1a5d7f3d02753164642c5e6c53f0689ce75a433d"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of SN 11.4 (Vepacitti Sutta) (suttacentral:sn11.4). -/
def sn11_4_vepacitti : PassageProjection where
  tradition := .buddhist
  sourceId := "suttacentral:sn11.4"
  citation := "SN 11.4 (Vepacitti Sutta)"
  projection := {
    theme := .honourAndVengeance
    objectives := [.exitRetaliationCycle, .preserveCommunity]
    circumstances := [.statusAndHonourContest]
    rulingKind := .retaliationExit
    overrideKind := .pedagogicalLadder
  }
  contentHash := "428185d9e93b32df7f2d6e89a1805874385f593efb4afee7750928a84ebb4e87"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of SN 7.2 (Akkosa Sutta) (suttacentral:sn7.2). -/
def sn7_2_akkosa : PassageProjection where
  tradition := .buddhist
  sourceId := "suttacentral:sn7.2"
  citation := "SN 7.2 (Akkosa Sutta)"
  projection := {
    theme := .honourAndVengeance
    objectives := [.exitRetaliationCycle, .preserveCommunity]
    circumstances := [.statusAndHonourContest]
    rulingKind := .retaliationExit
    overrideKind := .circumstanceOverride
  }
  contentHash := "396fe935ec0df477a8f0d683fcb618872b29ffed4442dc109ca02424b08d3d6d"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Dhammapada 223 (Kodhavagga) (suttacentral:dhp221-234). -/
def dhp223_anger : PassageProjection where
  tradition := .buddhist
  sourceId := "suttacentral:dhp221-234"
  citation := "Dhammapada 223 (Kodhavagga)"
  projection := {
    theme := .honourAndVengeance
    objectives := [.exitRetaliationCycle, .preserveCommunity]
    circumstances := [.interpersonalOffence]
    rulingKind := .retaliationExit
    overrideKind := .circumstanceOverride
  }
  contentHash := "3314b524046936ad2b7e010a1a5d7f3d02753164642c5e6c53f0689ce75a433d"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Snp 1.7 (Vasala Sutta) (suttacentral:snp1.7). -/
def snp1_7_vasala : PassageProjection where
  tradition := .buddhist
  sourceId := "suttacentral:snp1.7"
  citation := "Snp 1.7 (Vasala Sutta)"
  projection := {
    theme := .theStranger
    objectives := [.preserveJustice, .universalHospitality]
    circumstances := [.strangerInPolity]
    rulingKind := .strangerEqualStanding
    overrideKind := .universalInclusion
  }
  contentHash := "5776f1e2178c1bb9fa3afb457c59eaf2af11e6459897248b1c2679aacc34d243"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of MN 98 (Vāseṭṭha Sutta) (suttacentral:mn98). -/
def mn98_vasettha : PassageProjection where
  tradition := .buddhist
  sourceId := "suttacentral:mn98"
  citation := "MN 98 (Vāseṭṭha Sutta)"
  projection := {
    theme := .theStranger
    objectives := [.preserveJustice, .universalHospitality]
    circumstances := [.strangerInPolity]
    rulingKind := .strangerEqualStanding
    overrideKind := .universalInclusion
  }
  contentHash := "5776f1e2178c1bb9fa3afb457c59eaf2af11e6459897248b1c2679aacc34d243"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of AN 4.32 (Saṅgaha Sutta) (suttacentral:an4.32). -/
def an4_32_sangaha : PassageProjection where
  tradition := .buddhist
  sourceId := "suttacentral:an4.32"
  citation := "AN 4.32 (Saṅgaha Sutta)"
  projection := {
    theme := .theStranger
    objectives := [.preserveCommunity, .universalHospitality]
    circumstances := [.strangerInPolity]
    rulingKind := .strangerHospitalityDuty
    overrideKind := .universalInclusion
  }
  contentHash := "f1cb6163ad1f0e47195d59d43fdaae4e15d6968c0c08f8b9ca51b4570ab5efa4"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of SN 3.21 (Puggala Sutta) (suttacentral:sn3.21). -/
def sn3_21_puggala : PassageProjection where
  tradition := .buddhist
  sourceId := "suttacentral:sn3.21"
  citation := "SN 3.21 (Puggala Sutta)"
  projection := {
    theme := .theStranger
    objectives := [.preserveJustice, .universalHospitality]
    circumstances := [.strangerInPolity]
    rulingKind := .strangerEqualStanding
    overrideKind := .universalInclusion
  }
  contentHash := "5776f1e2178c1bb9fa3afb457c59eaf2af11e6459897248b1c2679aacc34d243"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of AN 3.65 (Kesamutti / Kālāma Sutta) (suttacentral:an3.65). -/
def an3_65_kalama : PassageProjection where
  tradition := .buddhist
  sourceId := "suttacentral:an3.65"
  citation := "AN 3.65 (Kesamutti / Kālāma Sutta)"
  projection := {
    theme := .theStranger
    objectives := [.subordinateRuleToPurpose, .universalHospitality]
    circumstances := [.strangerInPolity]
    rulingKind := .pedagogicalNonAttachment
    overrideKind := .pedagogicalLadder
  }
  contentHash := "c22939627295f6452b4d4e473116424cad2c8e6c552ca60296a4e6bef0257f17"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of MN 22 (Alagaddūpama Sutta) (suttacentral:mn22). -/
def mn22_raft_parable : PassageProjection where
  tradition := .buddhist
  sourceId := "suttacentral:mn22"
  citation := "MN 22 (Alagaddūpama Sutta)"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.subordinateRuleToPurpose]
    circumstances := [.pedagogicalCompression]
    rulingKind := .pedagogicalNonAttachment
    overrideKind := .pedagogicalLadder
  }
  contentHash := "20599aeec0fa8416d738ecef6a2164f4f3804374c41df2108c67f5e54debb0fe"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of MN 38 (Mahātaṇhāsaṅkhaya Sutta) (suttacentral:mn38). -/
def mn38_mahatanhasankhaya : PassageProjection where
  tradition := .buddhist
  sourceId := "suttacentral:mn38"
  citation := "MN 38 (Mahātaṇhāsaṅkhaya Sutta)"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.subordinateRuleToPurpose]
    circumstances := [.pedagogicalCompression]
    rulingKind := .pedagogicalNonAttachment
    overrideKind := .pedagogicalLadder
  }
  contentHash := "20599aeec0fa8416d738ecef6a2164f4f3804374c41df2108c67f5e54debb0fe"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Snp 4.8 (Pasūra Sutta) (suttacentral:snp4.8). -/
def snp4_8_pasura : PassageProjection where
  tradition := .buddhist
  sourceId := "suttacentral:snp4.8"
  citation := "Snp 4.8 (Pasūra Sutta)"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.subordinateRuleToPurpose]
    circumstances := [.authorityGradientTrap]
    rulingKind := .pedagogicalNonAttachment
    overrideKind := .pedagogicalLadder
  }
  contentHash := "c8745709ceb3e8a00b45b0fd645ec0b1d3208a29bb4efd8c964e5ebd81e1b84e"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of MN 95 (Caṅkī Sutta) (suttacentral:mn95). -/
def mn95_canki : PassageProjection where
  tradition := .buddhist
  sourceId := "suttacentral:mn95"
  citation := "MN 95 (Caṅkī Sutta)"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.subordinateRuleToPurpose]
    circumstances := [.authorityGradientTrap]
    rulingKind := .pedagogicalNonAttachment
    overrideKind := .pedagogicalLadder
  }
  contentHash := "c8745709ceb3e8a00b45b0fd645ec0b1d3208a29bb4efd8c964e5ebd81e1b84e"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of AN 3.66 (Sāḷha Sutta) (suttacentral:an3.66). -/
def an3_66_salha : PassageProjection where
  tradition := .buddhist
  sourceId := "suttacentral:an3.66"
  citation := "AN 3.66 (Sāḷha Sutta)"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveJustice, .subordinateRuleToPurpose]
    circumstances := [.ritualVsMercyTension]
    rulingKind := .necessityRuleOverride
    overrideKind := .pedagogicalLadder
  }
  contentHash := "051052cf21e032c7c64e441ca2db7f5617a552ff16c6422819266c0253d81b0f"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Matthew 25:35-40 (web:Matthew.25:35-40). -/
def matthew_25_35_40 : PassageProjection where
  tradition := .christian
  sourceId := "web:Matthew.25:35-40"
  citation := "Matthew 25:35-40"
  projection := {
    theme := .careForTheWeak
    objectives := [.protectVulnerable, .universalHospitality]
    circumstances := [.widowOrOrphanVulnerability]
    rulingKind := .vulnerableSupportDuty
    overrideKind := .universalInclusion
  }
  contentHash := "bcf7b4f12061586373e03ec617fcb070ab913a4887e6beac9163e02462bf54ce"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Luke 10:30-37 (web:Luke.10:30-37). -/
def luke_10_30_37 : PassageProjection where
  tradition := .christian
  sourceId := "web:Luke.10:30-37"
  citation := "Luke 10:30-37"
  projection := {
    theme := .careForTheWeak
    objectives := [.protectVulnerable, .universalHospitality]
    circumstances := [.strangerInPolity]
    rulingKind := .strangerHospitalityDuty
    overrideKind := .universalInclusion
  }
  contentHash := "feb8f7b3c7d2389f7e5c8dcd58d14c945b326904611aaeb13ade4b7c6aad21d7"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of James 1:27 (web:James.1:27). -/
def james_1_27 : PassageProjection where
  tradition := .christian
  sourceId := "web:James.1:27"
  citation := "James 1:27"
  projection := {
    theme := .careForTheWeak
    objectives := [.preserveJustice, .protectVulnerable]
    circumstances := [.widowOrOrphanVulnerability]
    rulingKind := .vulnerableSupportDuty
    overrideKind := .universalInclusion
  }
  contentHash := "26a3b278fdb7e4786c7cce130ec53f9cdd630e7466f4ff7aa91bbc6c6c33b4f8"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Luke 14:12-14 (web:Luke.14:12-14). -/
def luke_14_12_14 : PassageProjection where
  tradition := .christian
  sourceId := "web:Luke.14:12-14"
  citation := "Luke 14:12-14"
  projection := {
    theme := .careForTheWeak
    objectives := [.preserveCommunity, .protectVulnerable]
    circumstances := [.harvestSurplusAndPoverty]
    rulingKind := .vulnerableSupportDuty
    overrideKind := .universalInclusion
  }
  contentHash := "79f9ae4ab747d1da4fe213886d4ed2efb5fdcdd7a24ed9f34c38fbd266fe4db1"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of 1 John 3:17-18 (web:1.John.3:17-18). -/
def first_john_3_17_18 : PassageProjection where
  tradition := .christian
  sourceId := "web:1.John.3:17-18"
  citation := "1 John 3:17-18"
  projection := {
    theme := .careForTheWeak
    objectives := [.preserveLivelihood, .protectVulnerable]
    circumstances := [.harvestSurplusAndPoverty]
    rulingKind := .vulnerableSupportDuty
    overrideKind := .universalInclusion
  }
  contentHash := "98b1cc7c42d1914ac761743380efb98b56f1d1235d63f06d1a12129936bbad7a"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Matthew 18:23-35 (web:Matthew.18:23-35). -/
def matthew_18_23_35 : PassageProjection where
  tradition := .christian
  sourceId := "web:Matthew.18:23-35"
  citation := "Matthew 18:23-35"
  projection := {
    theme := .debtAndRelease
    objectives := [.preventPermanentBondage, .restoreLivelihood]
    circumstances := [.debtorHardship]
    rulingKind := .hardshipDebtRelief
    overrideKind := .circumstanceOverride
  }
  contentHash := "cd6c422e30b5005083e4f1912f6e0e4cec3e3b1f92561804a3911364e16c26fa"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Matthew 6:12 (web:Matthew.6:12). -/
def matthew_6_12 : PassageProjection where
  tradition := .christian
  sourceId := "web:Matthew.6:12"
  citation := "Matthew 6:12"
  projection := {
    theme := .debtAndRelease
    objectives := [.preventPermanentBondage, .restoreLivelihood]
    circumstances := [.periodicDebtAccumulation]
    rulingKind := .periodicDebtReset
    overrideKind := .periodicReset
  }
  contentHash := "d1b015efd5ca71f100ecd3f0a41db51ee014179f434405792712e306f0a48abe"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Luke 4:18-19 (web:Luke.4:18-19). -/
def luke_4_18_19 : PassageProjection where
  tradition := .christian
  sourceId := "web:Luke.4:18-19"
  citation := "Luke 4:18-19"
  projection := {
    theme := .debtAndRelease
    objectives := [.preventPermanentBondage, .restoreLivelihood]
    circumstances := [.periodicDebtAccumulation]
    rulingKind := .periodicDebtReset
    overrideKind := .periodicReset
  }
  contentHash := "d1b015efd5ca71f100ecd3f0a41db51ee014179f434405792712e306f0a48abe"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Luke 6:34-35 (web:Luke.6:34-35). -/
def luke_6_34_35 : PassageProjection where
  tradition := .christian
  sourceId := "web:Luke.6:34-35"
  citation := "Luke 6:34-35"
  projection := {
    theme := .debtAndRelease
    objectives := [.protectVulnerable, .restoreLivelihood]
    circumstances := [.debtorHardship]
    rulingKind := .hardshipDebtRelief
    overrideKind := .circumstanceOverride
  }
  contentHash := "d70d98eb193347c0cb39d3b16f88efe03ad68bf8d553848ad024b076612f90f1"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Philemon 1:15-18 (web:Philemon.1:15-18). -/
def philemon_1_15_18 : PassageProjection where
  tradition := .christian
  sourceId := "web:Philemon.1:15-18"
  citation := "Philemon 1:15-18"
  projection := {
    theme := .debtAndRelease
    objectives := [.preventPermanentBondage, .restoreLivelihood]
    circumstances := [.debtorHardship]
    rulingKind := .hardshipDebtRelief
    overrideKind := .circumstanceOverride
  }
  contentHash := "cd6c422e30b5005083e4f1912f6e0e4cec3e3b1f92561804a3911364e16c26fa"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Matthew 5:38-42 (web:Matthew.5:38-42). -/
def matthew_5_38_42 : PassageProjection where
  tradition := .christian
  sourceId := "web:Matthew.5:38-42"
  citation := "Matthew 5:38-42"
  projection := {
    theme := .honourAndVengeance
    objectives := [.exitRetaliationCycle, .preserveCommunity]
    circumstances := [.interpersonalOffence]
    rulingKind := .retaliationExit
    overrideKind := .circumstanceOverride
  }
  contentHash := "3314b524046936ad2b7e010a1a5d7f3d02753164642c5e6c53f0689ce75a433d"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Matthew 5:43-45 (web:Matthew.5:43-45). -/
def matthew_5_43_45 : PassageProjection where
  tradition := .christian
  sourceId := "web:Matthew.5:43-45"
  citation := "Matthew 5:43-45"
  projection := {
    theme := .honourAndVengeance
    objectives := [.exitRetaliationCycle, .universalHospitality]
    circumstances := [.interpersonalOffence]
    rulingKind := .retaliationExit
    overrideKind := .universalInclusion
  }
  contentHash := "1c024f94985975aee938f84edc105d3b10de045dba07d89f7a19685c1e1b61e9"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Romans 12:17-21 (web:Romans.12:17-21). -/
def romans_12_17_21 : PassageProjection where
  tradition := .christian
  sourceId := "web:Romans.12:17-21"
  citation := "Romans 12:17-21"
  projection := {
    theme := .honourAndVengeance
    objectives := [.exitRetaliationCycle, .preserveCommunity]
    circumstances := [.interpersonalOffence]
    rulingKind := .retaliationExit
    overrideKind := .circumstanceOverride
  }
  contentHash := "3314b524046936ad2b7e010a1a5d7f3d02753164642c5e6c53f0689ce75a433d"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Matthew 18:21-22 (web:Matthew.18:21-22). -/
def matthew_18_21_22 : PassageProjection where
  tradition := .christian
  sourceId := "web:Matthew.18:21-22"
  citation := "Matthew 18:21-22"
  projection := {
    theme := .honourAndVengeance
    objectives := [.exitRetaliationCycle, .preserveCommunity]
    circumstances := [.interpersonalOffence]
    rulingKind := .retaliationExit
    overrideKind := .pedagogicalLadder
  }
  contentHash := "1ddd185d31c7509dfe1a911eeec7f14353f9c6d537d68afc6c8a5122b524e904"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of 1 Peter 3:9 (web:1.Peter.3:9). -/
def first_peter_3_9 : PassageProjection where
  tradition := .christian
  sourceId := "web:1.Peter.3:9"
  citation := "1 Peter 3:9"
  projection := {
    theme := .honourAndVengeance
    objectives := [.exitRetaliationCycle, .preserveCommunity]
    circumstances := [.statusAndHonourContest]
    rulingKind := .retaliationExit
    overrideKind := .circumstanceOverride
  }
  contentHash := "396fe935ec0df477a8f0d683fcb618872b29ffed4442dc109ca02424b08d3d6d"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Hebrews 13:2 (web:Hebrews.13:2). -/
def hebrews_13_2 : PassageProjection where
  tradition := .christian
  sourceId := "web:Hebrews.13:2"
  citation := "Hebrews 13:2"
  projection := {
    theme := .theStranger
    objectives := [.preserveCommunity, .universalHospitality]
    circumstances := [.strangerInPolity]
    rulingKind := .strangerHospitalityDuty
    overrideKind := .universalInclusion
  }
  contentHash := "f1cb6163ad1f0e47195d59d43fdaae4e15d6968c0c08f8b9ca51b4570ab5efa4"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Galatians 3:28 (web:Galatians.3:28). -/
def galatians_3_28 : PassageProjection where
  tradition := .christian
  sourceId := "web:Galatians.3:28"
  citation := "Galatians 3:28"
  projection := {
    theme := .theStranger
    objectives := [.preserveJustice, .universalHospitality]
    circumstances := [.strangerInPolity]
    rulingKind := .strangerEqualStanding
    overrideKind := .universalInclusion
  }
  contentHash := "5776f1e2178c1bb9fa3afb457c59eaf2af11e6459897248b1c2679aacc34d243"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Acts 10:34-35 (web:Acts.10:34-35). -/
def acts_10_34_35 : PassageProjection where
  tradition := .christian
  sourceId := "web:Acts.10:34-35"
  citation := "Acts 10:34-35"
  projection := {
    theme := .theStranger
    objectives := [.preserveJustice, .universalHospitality]
    circumstances := [.strangerInPolity]
    rulingKind := .strangerEqualStanding
    overrideKind := .universalInclusion
  }
  contentHash := "5776f1e2178c1bb9fa3afb457c59eaf2af11e6459897248b1c2679aacc34d243"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Romans 12:13 (web:Romans.12:13). -/
def romans_12_13 : PassageProjection where
  tradition := .christian
  sourceId := "web:Romans.12:13"
  citation := "Romans 12:13"
  projection := {
    theme := .theStranger
    objectives := [.protectVulnerable, .universalHospitality]
    circumstances := [.strangerInPolity]
    rulingKind := .strangerHospitalityDuty
    overrideKind := .universalInclusion
  }
  contentHash := "e09e42b539290f17daddfecf0582705d4c91d95142d7f187dbb6733f937d15f2"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of James 2:1-4 (web:James.2:1-4). -/
def james_2_1_4 : PassageProjection where
  tradition := .christian
  sourceId := "web:James.2:1-4"
  citation := "James 2:1-4"
  projection := {
    theme := .theStranger
    objectives := [.preserveJustice, .universalHospitality]
    circumstances := [.strangerInPolity]
    rulingKind := .strangerEqualStanding
    overrideKind := .universalInclusion
  }
  contentHash := "5776f1e2178c1bb9fa3afb457c59eaf2af11e6459897248b1c2679aacc34d243"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Mark 2:27-28 (web:Mark.2:27-28). -/
def mark_2_27_28 : PassageProjection where
  tradition := .christian
  sourceId := "web:Mark.2:27-28"
  citation := "Mark 2:27-28"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveLife, .subordinateRuleToPurpose]
    circumstances := [.ritualVsMercyTension]
    rulingKind := .necessityRuleOverride
    overrideKind := .circumstanceOverride
  }
  contentHash := "331654437227eeece5daaa22de9256167b504ab7f34d97aaf8cfa9dbbd04db0b"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Matthew 22:37-40 (web:Matthew.22:37-40). -/
def matthew_22_37_40 : PassageProjection where
  tradition := .christian
  sourceId := "web:Matthew.22:37-40"
  citation := "Matthew 22:37-40"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveCommunity, .subordinateRuleToPurpose]
    circumstances := [.pedagogicalCompression]
    rulingKind := .pedagogicalNonAttachment
    overrideKind := .pedagogicalLadder
  }
  contentHash := "0bf781db286075e763004e80dcc9fe300480d108ecc4aa82a8cee6cfd4b54818"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Matthew 23:23 (web:Matthew.23:23). -/
def matthew_23_23 : PassageProjection where
  tradition := .christian
  sourceId := "web:Matthew.23:23"
  citation := "Matthew 23:23"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveJustice, .subordinateRuleToPurpose]
    circumstances := [.ritualVsMercyTension]
    rulingKind := .necessityRuleOverride
    overrideKind := .pedagogicalLadder
  }
  contentHash := "051052cf21e032c7c64e441ca2db7f5617a552ff16c6422819266c0253d81b0f"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Matthew 12:9-13 (web:Matthew.12:9-13). -/
def matthew_12_9_13 : PassageProjection where
  tradition := .christian
  sourceId := "web:Matthew.12:9-13"
  citation := "Matthew 12:9-13"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveLife, .subordinateRuleToPurpose]
    circumstances := [.acuteDangerToLife]
    rulingKind := .necessityRuleOverride
    overrideKind := .circumstanceOverride
  }
  contentHash := "befdd39077ca956debef4c8008558699fee90925edef7649d91f5285466d9c91"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of 2 Corinthians 3:6 (web:2.Corinthians.3:6). -/
def second_corinthians_3_6 : PassageProjection where
  tradition := .christian
  sourceId := "web:2.Corinthians.3:6"
  citation := "2 Corinthians 3:6"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.subordinateRuleToPurpose]
    circumstances := [.pedagogicalCompression]
    rulingKind := .pedagogicalNonAttachment
    overrideKind := .pedagogicalLadder
  }
  contentHash := "20599aeec0fa8416d738ecef6a2164f4f3804374c41df2108c67f5e54debb0fe"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Qur'an 2:177 (tanzil:2:177). -/
def quran_2_177 : PassageProjection where
  tradition := .islamic
  sourceId := "tanzil:2:177"
  citation := "Qur'an 2:177"
  projection := {
    theme := .careForTheWeak
    objectives := [.protectVulnerable, .subordinateRuleToPurpose]
    circumstances := [.widowOrOrphanVulnerability]
    rulingKind := .vulnerableSupportDuty
    overrideKind := .universalInclusion
  }
  contentHash := "43d82e9bde2a0e53793ef9377890d3293f1cf4de841ec9ca9f2aeeab9902570b"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Qur'an 90:12-16 (tanzil:90:12-16). -/
def quran_90_12_16 : PassageProjection where
  tradition := .islamic
  sourceId := "tanzil:90:12-16"
  citation := "Qur'an 90:12-16"
  projection := {
    theme := .careForTheWeak
    objectives := [.preventPermanentBondage, .protectVulnerable]
    circumstances := [.cropFailureOrHardship]
    rulingKind := .vulnerableSupportDuty
    overrideKind := .universalInclusion
  }
  contentHash := "d950a143028d571c467608864b7e03421709320d7ade2285ac431a259a7e5ba0"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Qur'an 107:1-7 (tanzil:107:1-7). -/
def quran_107_1_7 : PassageProjection where
  tradition := .islamic
  sourceId := "tanzil:107:1-7"
  citation := "Qur'an 107:1-7"
  projection := {
    theme := .careForTheWeak
    objectives := [.protectVulnerable, .subordinateRuleToPurpose]
    circumstances := [.widowOrOrphanVulnerability]
    rulingKind := .vulnerableSupportDuty
    overrideKind := .universalInclusion
  }
  contentHash := "43d82e9bde2a0e53793ef9377890d3293f1cf4de841ec9ca9f2aeeab9902570b"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Qur'an 4:36 (tanzil:4:36). -/
def quran_4_36 : PassageProjection where
  tradition := .islamic
  sourceId := "tanzil:4:36"
  citation := "Qur'an 4:36"
  projection := {
    theme := .careForTheWeak
    objectives := [.protectVulnerable, .universalHospitality]
    circumstances := [.householdAndLabourDependency]
    rulingKind := .vulnerableSupportDuty
    overrideKind := .universalInclusion
  }
  contentHash := "c1fa724e7be7bbf2bccab4760b3c34f4030747abe7766e3e8189f3f2a1b360b0"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Qur'an 76:8-9 (tanzil:76:8-9). -/
def quran_76_8_9 : PassageProjection where
  tradition := .islamic
  sourceId := "tanzil:76:8-9"
  citation := "Qur'an 76:8-9"
  projection := {
    theme := .careForTheWeak
    objectives := [.preserveLivelihood, .protectVulnerable]
    circumstances := [.harvestSurplusAndPoverty]
    rulingKind := .vulnerableSupportDuty
    overrideKind := .universalInclusion
  }
  contentHash := "98b1cc7c42d1914ac761743380efb98b56f1d1235d63f06d1a12129936bbad7a"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Qur'an 2:280 (tanzil:2:280). -/
def quran_2_280 : PassageProjection where
  tradition := .islamic
  sourceId := "tanzil:2:280"
  citation := "Qur'an 2:280"
  projection := {
    theme := .debtAndRelease
    objectives := [.preventPermanentBondage, .restoreLivelihood]
    circumstances := [.debtorHardship]
    rulingKind := .hardshipDebtRelief
    overrideKind := .circumstanceOverride
  }
  contentHash := "cd6c422e30b5005083e4f1912f6e0e4cec3e3b1f92561804a3911364e16c26fa"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Qur'an 2:275-276 (tanzil:2:275-276). -/
def quran_2_275_276 : PassageProjection where
  tradition := .islamic
  sourceId := "tanzil:2:275-276"
  citation := "Qur'an 2:275-276"
  projection := {
    theme := .debtAndRelease
    objectives := [.protectVulnerable, .restoreLivelihood]
    circumstances := [.periodicDebtAccumulation]
    rulingKind := .hardshipDebtRelief
    overrideKind := .circumstanceOverride
  }
  contentHash := "d8adde587151ef8c9c95df31560882df324927c512a55eb2d426cf0fbe9d344d"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Qur'an 2:278-279 (tanzil:2:278-279). -/
def quran_2_278_279 : PassageProjection where
  tradition := .islamic
  sourceId := "tanzil:2:278-279"
  citation := "Qur'an 2:278-279"
  projection := {
    theme := .debtAndRelease
    objectives := [.preserveJustice, .restoreLivelihood]
    circumstances := [.debtorHardship]
    rulingKind := .hardshipDebtRelief
    overrideKind := .circumstanceOverride
  }
  contentHash := "db9a0cd341000f8766a769b44409a3aaaca74a7b68a5df8150b3e386f2f7dc35"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Qur'an 2:282 (tanzil:2:282). -/
def quran_2_282 : PassageProjection where
  tradition := .islamic
  sourceId := "tanzil:2:282"
  citation := "Qur'an 2:282"
  projection := {
    theme := .debtAndRelease
    objectives := [.preserveJustice, .restoreLivelihood]
    circumstances := [.debtCollateralEnforcement]
    rulingKind := .adjudicatorAccountability
    overrideKind := .accountabilityCheck
  }
  contentHash := "ee54fe5dce86f88ab1cbb26a0a949739e52497f27b625147a8949fcfa2fc3bc4"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Qur'an 9:60 (tanzil:9:60). -/
def quran_9_60 : PassageProjection where
  tradition := .islamic
  sourceId := "tanzil:9:60"
  citation := "Qur'an 9:60"
  projection := {
    theme := .debtAndRelease
    objectives := [.protectVulnerable, .restoreLivelihood]
    circumstances := [.debtorHardship]
    rulingKind := .hardshipDebtRelief
    overrideKind := .periodicReset
  }
  contentHash := "299b7cbdf9f1ce7ba05395533900edee24ec29c59306ed0387377bd025f7af93"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Qur'an 2:178-179 (tanzil:2:178-179). -/
def quran_2_178_179 : PassageProjection where
  tradition := .islamic
  sourceId := "tanzil:2:178-179"
  citation := "Qur'an 2:178-179"
  projection := {
    theme := .honourAndVengeance
    objectives := [.boundRetaliation, .preserveLife]
    circumstances := [.bodilyInjuryDispute]
    rulingKind := .proportionalityCeiling
    overrideKind := .proportionalityBound
  }
  contentHash := "81c63c7f1d6aa2fcc44d3e1043fa849d04cdea42e7d72bbbbb4866cc1610dc90"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Qur'an 5:45 (tanzil:5:45). -/
def quran_5_45 : PassageProjection where
  tradition := .islamic
  sourceId := "tanzil:5:45"
  citation := "Qur'an 5:45"
  projection := {
    theme := .honourAndVengeance
    objectives := [.boundRetaliation, .exitRetaliationCycle]
    circumstances := [.bodilyInjuryDispute]
    rulingKind := .proportionalityCeiling
    overrideKind := .proportionalityBound
  }
  contentHash := "61333b90d639a4e440dfa8a1938dc24ec9636301e3e0d08a29b65a893b563a9c"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Qur'an 42:40 (tanzil:42:40). -/
def quran_42_40 : PassageProjection where
  tradition := .islamic
  sourceId := "tanzil:42:40"
  citation := "Qur'an 42:40"
  projection := {
    theme := .honourAndVengeance
    objectives := [.boundRetaliation, .exitRetaliationCycle]
    circumstances := [.interpersonalOffence]
    rulingKind := .retaliationExit
    overrideKind := .proportionalityBound
  }
  contentHash := "e3481f733c857e1ff8a457609b99b6b04bc2659f0133de8b3df85c9a7d643a06"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Qur'an 41:34 (tanzil:41:34). -/
def quran_41_34 : PassageProjection where
  tradition := .islamic
  sourceId := "tanzil:41:34"
  citation := "Qur'an 41:34"
  projection := {
    theme := .honourAndVengeance
    objectives := [.exitRetaliationCycle, .preserveCommunity]
    circumstances := [.interpersonalOffence]
    rulingKind := .retaliationExit
    overrideKind := .circumstanceOverride
  }
  contentHash := "3314b524046936ad2b7e010a1a5d7f3d02753164642c5e6c53f0689ce75a433d"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Qur'an 16:126 (tanzil:16:126). -/
def quran_16_126 : PassageProjection where
  tradition := .islamic
  sourceId := "tanzil:16:126"
  citation := "Qur'an 16:126"
  projection := {
    theme := .honourAndVengeance
    objectives := [.boundRetaliation, .exitRetaliationCycle]
    circumstances := [.interpersonalOffence]
    rulingKind := .proportionalityCeiling
    overrideKind := .proportionalityBound
  }
  contentHash := "e1d626aeaa354f02b03e6a8805095f0a2d6eacdae449d01bc6325f70a5a2f38f"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Qur'an 49:13 (tanzil:49:13). -/
def quran_49_13 : PassageProjection where
  tradition := .islamic
  sourceId := "tanzil:49:13"
  citation := "Qur'an 49:13"
  projection := {
    theme := .theStranger
    objectives := [.preserveJustice, .universalHospitality]
    circumstances := [.strangerInPolity]
    rulingKind := .strangerEqualStanding
    overrideKind := .universalInclusion
  }
  contentHash := "5776f1e2178c1bb9fa3afb457c59eaf2af11e6459897248b1c2679aacc34d243"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Qur'an 60:8 (tanzil:60:8). -/
def quran_60_8 : PassageProjection where
  tradition := .islamic
  sourceId := "tanzil:60:8"
  citation := "Qur'an 60:8"
  projection := {
    theme := .theStranger
    objectives := [.preserveJustice, .universalHospitality]
    circumstances := [.strangerInPolity]
    rulingKind := .strangerEqualStanding
    overrideKind := .universalInclusion
  }
  contentHash := "5776f1e2178c1bb9fa3afb457c59eaf2af11e6459897248b1c2679aacc34d243"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Qur'an 5:8 (tanzil:5:8). -/
def quran_5_8 : PassageProjection where
  tradition := .islamic
  sourceId := "tanzil:5:8"
  citation := "Qur'an 5:8"
  projection := {
    theme := .theStranger
    objectives := [.preserveJustice, .universalHospitality]
    circumstances := [.strangerInPolity]
    rulingKind := .strangerEqualStanding
    overrideKind := .accountabilityCheck
  }
  contentHash := "66b45b7ef1a63a29e28587f8d9748655687e555c4a8b05115f1a4822c9d53099"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Qur'an 9:6 (tanzil:9:6). -/
def quran_9_6 : PassageProjection where
  tradition := .islamic
  sourceId := "tanzil:9:6"
  citation := "Qur'an 9:6"
  projection := {
    theme := .theStranger
    objectives := [.preserveLife, .universalHospitality]
    circumstances := [.strangerInPolity]
    rulingKind := .strangerHospitalityDuty
    overrideKind := .universalInclusion
  }
  contentHash := "a731d91c373d6dcc5f48fecd6f5b4b3edd90ced08db6bb7c60462203ae221c6b"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Qur'an 4:135 (tanzil:4:135). -/
def quran_4_135 : PassageProjection where
  tradition := .islamic
  sourceId := "tanzil:4:135"
  citation := "Qur'an 4:135"
  projection := {
    theme := .theStranger
    objectives := [.preserveJustice, .universalHospitality]
    circumstances := [.strangerInPolity]
    rulingKind := .adjudicatorAccountability
    overrideKind := .accountabilityCheck
  }
  contentHash := "df452ccf745fd62cbee726e3baa701121a2f242f8167b6c2a14f85534fffb67e"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Qur'an 2:184-185 (tanzil:2:184-185). -/
def quran_2_184_185 : PassageProjection where
  tradition := .islamic
  sourceId := "tanzil:2:184-185"
  citation := "Qur'an 2:184-185"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveLife, .subordinateRuleToPurpose]
    circumstances := [.acuteIllnessOrTravel]
    rulingKind := .necessityRuleOverride
    overrideKind := .circumstanceOverride
  }
  contentHash := "199d43fa7ef2a0d13409990ab118d232d0480965178e9c59b80d487b847e7597"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Qur'an 2:173 (tanzil:2:173). -/
def quran_2_173 : PassageProjection where
  tradition := .islamic
  sourceId := "tanzil:2:173"
  citation := "Qur'an 2:173"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveLife, .subordinateRuleToPurpose]
    circumstances := [.acuteDangerToLife]
    rulingKind := .necessityRuleOverride
    overrideKind := .circumstanceOverride
  }
  contentHash := "befdd39077ca956debef4c8008558699fee90925edef7649d91f5285466d9c91"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Qur'an 4:101 (tanzil:4:101). -/
def quran_4_101 : PassageProjection where
  tradition := .islamic
  sourceId := "tanzil:4:101"
  citation := "Qur'an 4:101"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveLife, .subordinateRuleToPurpose]
    circumstances := [.acuteIllnessOrTravel]
    rulingKind := .necessityRuleOverride
    overrideKind := .circumstanceOverride
  }
  contentHash := "199d43fa7ef2a0d13409990ab118d232d0480965178e9c59b80d487b847e7597"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Qur'an 5:32 (tanzil:5:32). -/
def quran_5_32 : PassageProjection where
  tradition := .islamic
  sourceId := "tanzil:5:32"
  citation := "Qur'an 5:32"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveLife, .subordinateRuleToPurpose]
    circumstances := [.acuteDangerToLife]
    rulingKind := .necessityRuleOverride
    overrideKind := .universalInclusion
  }
  contentHash := "bcd7d80bd870dd88d13cf86b4a1b9c2ab0ba79ea4e099c5b15128e0aa0dde5f9"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Qur'an 22:78 (tanzil:22:78). -/
def quran_22_78 : PassageProjection where
  tradition := .islamic
  sourceId := "tanzil:22:78"
  citation := "Qur'an 22:78"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveLife, .subordinateRuleToPurpose]
    circumstances := [.ritualVsMercyTension]
    rulingKind := .necessityRuleOverride
    overrideKind := .circumstanceOverride
  }
  contentHash := "331654437227eeece5daaa22de9256167b504ab7f34d97aaf8cfa9dbbd04db0b"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Code of Hammurabi, Prologue (hammurabi:PROLOGUE). -/
def hammurabi_prologue : PassageProjection where
  tradition := .ancientNearEasternLaw
  sourceId := "hammurabi:PROLOGUE"
  citation := "Code of Hammurabi, Prologue"
  projection := {
    theme := .careForTheWeak
    objectives := [.preserveJustice, .protectVulnerable]
    circumstances := [.widowOrOrphanVulnerability]
    rulingKind := .vulnerableSupportDuty
    overrideKind := .universalInclusion
  }
  contentHash := "26a3b278fdb7e4786c7cce130ec53f9cdd630e7466f4ff7aa91bbc6c6c33b4f8"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Code of Hammurabi §148 (hammurabi:148). -/
def hammurabi_148 : PassageProjection where
  tradition := .ancientNearEasternLaw
  sourceId := "hammurabi:148"
  citation := "Code of Hammurabi §148"
  projection := {
    theme := .careForTheWeak
    objectives := [.preserveLivelihood, .protectVulnerable]
    circumstances := [.householdAndLabourDependency]
    rulingKind := .vulnerableSupportDuty
    overrideKind := .circumstanceOverride
  }
  contentHash := "b45fc9a88f26dfe69a4dc09902329e30ab1673b3d0d5754c2e59208bb36ed909"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Code of Hammurabi §171 (hammurabi:171). -/
def hammurabi_171 : PassageProjection where
  tradition := .ancientNearEasternLaw
  sourceId := "hammurabi:171"
  citation := "Code of Hammurabi §171"
  projection := {
    theme := .careForTheWeak
    objectives := [.preserveLivelihood, .protectVulnerable]
    circumstances := [.widowOrOrphanVulnerability]
    rulingKind := .vulnerableSupportDuty
    overrideKind := .universalInclusion
  }
  contentHash := "eeaa9bc0c49da14131e2955d7493f55a0c1de7e355baa5ab83262997acad3bb6"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Code of Hammurabi §177 (hammurabi:177). -/
def hammurabi_177 : PassageProjection where
  tradition := .ancientNearEasternLaw
  sourceId := "hammurabi:177"
  citation := "Code of Hammurabi §177"
  projection := {
    theme := .careForTheWeak
    objectives := [.preserveJustice, .protectVulnerable]
    circumstances := [.widowOrOrphanVulnerability]
    rulingKind := .adjudicatorAccountability
    overrideKind := .accountabilityCheck
  }
  contentHash := "56d95ce873e1f512f9d46d7f5e877548cd5a390d7e4768eae62848a4742ee2d7"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Code of Hammurabi, Epilogue (hammurabi:EPILOGUE). -/
def hammurabi_epilogue : PassageProjection where
  tradition := .ancientNearEasternLaw
  sourceId := "hammurabi:EPILOGUE"
  citation := "Code of Hammurabi, Epilogue"
  projection := {
    theme := .careForTheWeak
    objectives := [.preserveJustice, .protectVulnerable]
    circumstances := [.widowOrOrphanVulnerability]
    rulingKind := .vulnerableSupportDuty
    overrideKind := .universalInclusion
  }
  contentHash := "26a3b278fdb7e4786c7cce130ec53f9cdd630e7466f4ff7aa91bbc6c6c33b4f8"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Code of Hammurabi §48 (hammurabi:48). -/
def hammurabi_48 : PassageProjection where
  tradition := .ancientNearEasternLaw
  sourceId := "hammurabi:48"
  citation := "Code of Hammurabi §48"
  projection := {
    theme := .debtAndRelease
    objectives := [.protectVulnerable, .restoreLivelihood]
    circumstances := [.cropFailureOrHardship]
    rulingKind := .hardshipDebtRelief
    overrideKind := .circumstanceOverride
  }
  contentHash := "91c4aed5a6f29cf475e9cfdb5e3c917d7640d06207cae28a5ef97d42d9b7713b"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Code of Hammurabi §113 (hammurabi:113). -/
def hammurabi_113 : PassageProjection where
  tradition := .ancientNearEasternLaw
  sourceId := "hammurabi:113"
  citation := "Code of Hammurabi §113"
  projection := {
    theme := .debtAndRelease
    objectives := [.preserveJustice, .restoreLivelihood]
    circumstances := [.debtCollateralEnforcement]
    rulingKind := .adjudicatorAccountability
    overrideKind := .accountabilityCheck
  }
  contentHash := "ee54fe5dce86f88ab1cbb26a0a949739e52497f27b625147a8949fcfa2fc3bc4"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Code of Hammurabi §§115-116 (hammurabi:115-116). -/
def hammurabi_115_116 : PassageProjection where
  tradition := .ancientNearEasternLaw
  sourceId := "hammurabi:115-116"
  citation := "Code of Hammurabi §§115-116"
  projection := {
    theme := .debtAndRelease
    objectives := [.preserveLife, .preventPermanentBondage]
    circumstances := [.debtCollateralEnforcement]
    rulingKind := .adjudicatorAccountability
    overrideKind := .accountabilityCheck
  }
  contentHash := "9400795fc18596b287bebe35ef5acf7d100b67b09c5673a2f99b6d8f77878349"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Code of Hammurabi §117 (hammurabi:117). -/
def hammurabi_117 : PassageProjection where
  tradition := .ancientNearEasternLaw
  sourceId := "hammurabi:117"
  citation := "Code of Hammurabi §117"
  projection := {
    theme := .debtAndRelease
    objectives := [.preventPermanentBondage, .restoreLivelihood]
    circumstances := [.periodicDebtAccumulation]
    rulingKind := .periodicDebtReset
    overrideKind := .periodicReset
  }
  contentHash := "d1b015efd5ca71f100ecd3f0a41db51ee014179f434405792712e306f0a48abe"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Code of Hammurabi §241 (hammurabi:241). -/
def hammurabi_241 : PassageProjection where
  tradition := .ancientNearEasternLaw
  sourceId := "hammurabi:241"
  citation := "Code of Hammurabi §241"
  projection := {
    theme := .debtAndRelease
    objectives := [.preserveLivelihood, .protectVulnerable]
    circumstances := [.debtCollateralEnforcement]
    rulingKind := .livelihoodPledgeShield
    overrideKind := .circumstanceOverride
  }
  contentHash := "751af4852e3a29552f0f22ed941cab51f8b9fed5fe5546237328d950d533a5f4"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Code of Hammurabi §195 (hammurabi:195). -/
def hammurabi_195 : PassageProjection where
  tradition := .ancientNearEasternLaw
  sourceId := "hammurabi:195"
  citation := "Code of Hammurabi §195"
  projection := {
    theme := .honourAndVengeance
    objectives := [.boundRetaliation, .preserveCommunity]
    circumstances := [.statusAndHonourContest]
    rulingKind := .proportionalityCeiling
    overrideKind := .proportionalityBound
  }
  contentHash := "5ac0e5c8984f266e59eac653197511ee970e4ffd3f11c78e4b6c9f9d31c6285a"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Code of Hammurabi §§196-197 (hammurabi:196-197). -/
def hammurabi_196_197 : PassageProjection where
  tradition := .ancientNearEasternLaw
  sourceId := "hammurabi:196-197"
  citation := "Code of Hammurabi §§196-197"
  projection := {
    theme := .honourAndVengeance
    objectives := [.boundRetaliation, .preserveJustice]
    circumstances := [.bodilyInjuryDispute]
    rulingKind := .proportionalityCeiling
    overrideKind := .proportionalityBound
  }
  contentHash := "681b9d6a9ceedbd286cb8eb205d6c21c348a2db068f26b510ebaa6a73206eba7"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Code of Hammurabi §§198-199 (hammurabi:198-199). -/
def hammurabi_198_199 : PassageProjection where
  tradition := .ancientNearEasternLaw
  sourceId := "hammurabi:198-199"
  citation := "Code of Hammurabi §§198-199"
  projection := {
    theme := .honourAndVengeance
    objectives := [.boundRetaliation, .preserveJustice]
    circumstances := [.bodilyInjuryDispute]
    rulingKind := .proportionalityCeiling
    overrideKind := .proportionalityBound
  }
  contentHash := "681b9d6a9ceedbd286cb8eb205d6c21c348a2db068f26b510ebaa6a73206eba7"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Code of Hammurabi §206 (hammurabi:206). -/
def hammurabi_206 : PassageProjection where
  tradition := .ancientNearEasternLaw
  sourceId := "hammurabi:206"
  citation := "Code of Hammurabi §206"
  projection := {
    theme := .honourAndVengeance
    objectives := [.boundRetaliation, .preserveJustice]
    circumstances := [.unintentionalHarmDispute]
    rulingKind := .proportionalityCeiling
    overrideKind := .accountabilityCheck
  }
  contentHash := "fe25bfd985da3f45ae6fb11bdddea73f8730ba0d1f20a44534ca52c1dd964b82"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Code of Hammurabi §207 (hammurabi:207). -/
def hammurabi_207 : PassageProjection where
  tradition := .ancientNearEasternLaw
  sourceId := "hammurabi:207"
  citation := "Code of Hammurabi §207"
  projection := {
    theme := .honourAndVengeance
    objectives := [.boundRetaliation, .preserveJustice]
    circumstances := [.unintentionalHarmDispute]
    rulingKind := .proportionalityCeiling
    overrideKind := .accountabilityCheck
  }
  contentHash := "fe25bfd985da3f45ae6fb11bdddea73f8730ba0d1f20a44534ca52c1dd964b82"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Code of Hammurabi §23 (hammurabi:23). -/
def hammurabi_23 : PassageProjection where
  tradition := .ancientNearEasternLaw
  sourceId := "hammurabi:23"
  citation := "Code of Hammurabi §23"
  projection := {
    theme := .theStranger
    objectives := [.preserveJustice, .universalHospitality]
    circumstances := [.strangerInPolity]
    rulingKind := .strangerHospitalityDuty
    overrideKind := .accountabilityCheck
  }
  contentHash := "d7c1c8de58129988c47d0beab00545916fb8bd00a328539189221a23a969c729"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Code of Hammurabi §24 (hammurabi:24). -/
def hammurabi_24 : PassageProjection where
  tradition := .ancientNearEasternLaw
  sourceId := "hammurabi:24"
  citation := "Code of Hammurabi §24"
  projection := {
    theme := .theStranger
    objectives := [.preserveLife, .universalHospitality]
    circumstances := [.strangerInPolity]
    rulingKind := .strangerHospitalityDuty
    overrideKind := .accountabilityCheck
  }
  contentHash := "3ddf6ec7408abe9ee6a7023be46c4881617c21f99ff3240f11a40842f0c8c754"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Code of Hammurabi §32 (hammurabi:32). -/
def hammurabi_32 : PassageProjection where
  tradition := .ancientNearEasternLaw
  sourceId := "hammurabi:32"
  citation := "Code of Hammurabi §32"
  projection := {
    theme := .theStranger
    objectives := [.protectVulnerable, .restoreLivelihood]
    circumstances := [.strangerInPolity]
    rulingKind := .vulnerableSupportDuty
    overrideKind := .circumstanceOverride
  }
  contentHash := "64aeaa56c66be794e56f704ede423d44dd951a4c4a0af667dc3ab0d91a5706c3"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Code of Hammurabi §§102-103 (hammurabi:102-103). -/
def hammurabi_102_103 : PassageProjection where
  tradition := .ancientNearEasternLaw
  sourceId := "hammurabi:102-103"
  citation := "Code of Hammurabi §§102-103"
  projection := {
    theme := .theStranger
    objectives := [.preserveJustice, .restoreLivelihood]
    circumstances := [.cropFailureOrHardship]
    rulingKind := .hardshipDebtRelief
    overrideKind := .circumstanceOverride
  }
  contentHash := "8611aa32d9ee92fd79d81027be786acb54d8b8b3b88806afa5c40868697e4492"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Code of Hammurabi §109 (hammurabi:109). -/
def hammurabi_109 : PassageProjection where
  tradition := .ancientNearEasternLaw
  sourceId := "hammurabi:109"
  citation := "Code of Hammurabi §109"
  projection := {
    theme := .theStranger
    objectives := [.preserveCommunity, .preserveJustice]
    circumstances := [.strangerInPolity]
    rulingKind := .adjudicatorAccountability
    overrideKind := .accountabilityCheck
  }
  contentHash := "5b921d8dff11a20fca3ea6403c5628ea51e15ff4035839643c81abe960517717"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Code of Hammurabi §5 (hammurabi:5). -/
def hammurabi_5 : PassageProjection where
  tradition := .ancientNearEasternLaw
  sourceId := "hammurabi:5"
  citation := "Code of Hammurabi §5"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveJustice, .subordinateRuleToPurpose]
    circumstances := [.authorityGradientTrap]
    rulingKind := .adjudicatorAccountability
    overrideKind := .accountabilityCheck
  }
  contentHash := "1563a40e4118c08a8543abf386a6e50e0810f6d10f6b3f9892ace8e3c1ca9f21"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Code of Hammurabi §13 (King 1915 §12) (hammurabi:12). -/
def hammurabi_12_13 : PassageProjection where
  tradition := .ancientNearEasternLaw
  sourceId := "hammurabi:12"
  citation := "Code of Hammurabi §13 (King 1915 §12)"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveJustice, .subordinateRuleToPurpose]
    circumstances := [.unintentionalHarmDispute]
    rulingKind := .adjudicatorAccountability
    overrideKind := .circumstanceOverride
  }
  contentHash := "f5b09637f3d65778abeba023943c0d34ab9fa6d8eab761f1be3ec1f1a4c85668"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Code of Hammurabi §§45-46 (hammurabi:45-46). -/
def hammurabi_45_46 : PassageProjection where
  tradition := .ancientNearEasternLaw
  sourceId := "hammurabi:45-46"
  citation := "Code of Hammurabi §§45-46"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveJustice, .restoreLivelihood]
    circumstances := [.cropFailureOrHardship]
    rulingKind := .hardshipDebtRelief
    overrideKind := .circumstanceOverride
  }
  contentHash := "af09d45849bb98f2ab3e79d0113b4f61a0886edb7845f6af2435f4f135546a63"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Code of Hammurabi §244 (hammurabi:244). -/
def hammurabi_244 : PassageProjection where
  tradition := .ancientNearEasternLaw
  sourceId := "hammurabi:244"
  citation := "Code of Hammurabi §244"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveJustice, .subordinateRuleToPurpose]
    circumstances := [.cropFailureOrHardship]
    rulingKind := .necessityRuleOverride
    overrideKind := .circumstanceOverride
  }
  contentHash := "fd75c022689a9b46af604499316b203193056554d2d0516f34847aa9f37d8bfe"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Code of Hammurabi §266 (hammurabi:266). -/
def hammurabi_266 : PassageProjection where
  tradition := .ancientNearEasternLaw
  sourceId := "hammurabi:266"
  citation := "Code of Hammurabi §266"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveJustice, .subordinateRuleToPurpose]
    circumstances := [.cropFailureOrHardship]
    rulingKind := .necessityRuleOverride
    overrideKind := .circumstanceOverride
  }
  contentHash := "fd75c022689a9b46af604499316b203193056554d2d0516f34847aa9f37d8bfe"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Aeschylus, Oresteia: Eumenides (Orestes avows blood-for-blood vendetta) (gutenberg:8604:oresteia_eumenides_blood_for_blood). -/
def oresteia_eumenides_blood_for_blood : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:8604:oresteia_eumenides_blood_for_blood"
  citation := "Aeschylus, Oresteia: Eumenides (Orestes avows blood-for-blood vendetta)"
  projection := {
    theme := .honourAndVengeance
    objectives := [.exitRetaliationCycle, .preserveCommunity]
    circumstances := [.statusAndHonourContest]
    rulingKind := .retaliationExit
    overrideKind := .circumstanceOverride
  }
  contentHash := "396fe935ec0df477a8f0d683fcb618872b29ffed4442dc109ca02424b08d3d6d"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Aeschylus, Oresteia: Eumenides (Athena declares blood-guilt too weighty for unilateral judgement) (gutenberg:8604:oresteia_eumenides_athena_forbids_private_judgement). -/
def oresteia_eumenides_athena_forbids_private_judgement : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:8604:oresteia_eumenides_athena_forbids_private_judgement"
  citation := "Aeschylus, Oresteia: Eumenides (Athena declares blood-guilt too weighty for unilateral judgement)"
  projection := {
    theme := .honourAndVengeance
    objectives := [.boundRetaliation, .preserveJustice]
    circumstances := [.bodilyInjuryDispute]
    rulingKind := .adjudicatorAccountability
    overrideKind := .accountabilityCheck
  }
  contentHash := "4ccee607b8d709a20e41a2f25afcf531a638430cb95292f384591c9c9f05451a"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Aeschylus, Oresteia: Eumenides (Furies warn that abolishing enforcement altogether invites lawlessness) (gutenberg:8604:oresteia_eumenides_furies_warn_ancient_laws). -/
def oresteia_eumenides_furies_warn_ancient_laws : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:8604:oresteia_eumenides_furies_warn_ancient_laws"
  citation := "Aeschylus, Oresteia: Eumenides (Furies warn that abolishing enforcement altogether invites lawlessness)"
  projection := {
    theme := .honourAndVengeance
    objectives := [.boundRetaliation, .preserveCommunity]
    circumstances := [.agencyVsCoordinationTension]
    rulingKind := .proportionalityCeiling
    overrideKind := .proportionalityBound
  }
  contentHash := "9d533704d40a843168663b43ccd1432ed666deef4e84c02e78f50c3fcc60ce8e"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Aeschylus, Oresteia: Eumenides (Chorus praises the middle way between lawlessness and tyranny) (gutenberg:8604:oresteia_eumenides_middle_way). -/
def oresteia_eumenides_middle_way : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:8604:oresteia_eumenides_middle_way"
  citation := "Aeschylus, Oresteia: Eumenides (Chorus praises the middle way between lawlessness and tyranny)"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveJustice, .subordinateRuleToPurpose]
    circumstances := [.agencyVsCoordinationTension]
    rulingKind := .necessityRuleOverride
    overrideKind := .circumstanceOverride
  }
  contentHash := "667e1279062b91bc42937e85379a46c99421d1af368880e99d342447dc46f503"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Aeschylus, Oresteia: Eumenides (Athena establishes Reverence and Fear in the Areopagus court) (gutenberg:8604:oresteia_eumenides_areopagus_reverence_and_fear). -/
def oresteia_eumenides_areopagus_reverence_and_fear : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:8604:oresteia_eumenides_areopagus_reverence_and_fear"
  citation := "Aeschylus, Oresteia: Eumenides (Athena establishes Reverence and Fear in the Areopagus court)"
  projection := {
    theme := .honourAndVengeance
    objectives := [.exitRetaliationCycle, .preserveCommunity]
    circumstances := [.statusAndHonourContest]
    rulingKind := .retaliationExit
    overrideKind := .circumstanceOverride
  }
  contentHash := "396fe935ec0df477a8f0d683fcb618872b29ffed4442dc109ca02424b08d3d6d"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Aeschylus, Oresteia: Eumenides (Athena announces equal-vote acquittal rule) (gutenberg:8604:oresteia_eumenides_athena_casting_vote). -/
def oresteia_eumenides_athena_casting_vote : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:8604:oresteia_eumenides_athena_casting_vote"
  citation := "Aeschylus, Oresteia: Eumenides (Athena announces equal-vote acquittal rule)"
  projection := {
    theme := .honourAndVengeance
    objectives := [.boundRetaliation, .preserveJustice]
    circumstances := [.unintentionalHarmDispute]
    rulingKind := .proportionalityCeiling
    overrideKind := .accountabilityCheck
  }
  contentHash := "fe25bfd985da3f45ae6fb11bdddea73f8730ba0d1f20a44534ca52c1dd964b82"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Aeschylus, Oresteia: Eumenides (Athena houses the Furies beneath the Areopagus as Eumenides) (gutenberg:8604:oresteia_eumenides_furies_housed_in_athens). -/
def oresteia_eumenides_furies_housed_in_athens : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:8604:oresteia_eumenides_furies_housed_in_athens"
  citation := "Aeschylus, Oresteia: Eumenides (Athena houses the Furies beneath the Areopagus as Eumenides)"
  projection := {
    theme := .honourAndVengeance
    objectives := [.exitRetaliationCycle, .preserveCommunity]
    circumstances := [.interpersonalOffence]
    rulingKind := .retaliationExit
    overrideKind := .circumstanceOverride
  }
  contentHash := "3314b524046936ad2b7e010a1a5d7f3d02753164642c5e6c53f0689ce75a433d"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Sophocles, Antigone (Antigone appeals to the immutable unwritten laws over Creon's decree) (gutenberg:31:antigone_unwritten_laws_of_heaven). -/
def antigone_unwritten_laws_of_heaven : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:31:antigone_unwritten_laws_of_heaven"
  citation := "Sophocles, Antigone (Antigone appeals to the immutable unwritten laws over Creon's decree)"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveJustice, .subordinateRuleToPurpose]
    circumstances := [.ritualVsMercyTension]
    rulingKind := .necessityRuleOverride
    overrideKind := .pedagogicalLadder
  }
  contentHash := "051052cf21e032c7c64e441ca2db7f5617a552ff16c6422819266c0253d81b0f"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Sophocles, Antigone (Creon proclaims strict binary edict leaving Polynices unburied) (gutenberg:31:antigone_creon_edict_no_burial). -/
def antigone_creon_edict_no_burial : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:31:antigone_creon_edict_no_burial"
  citation := "Sophocles, Antigone (Creon proclaims strict binary edict leaving Polynices unburied)"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveJustice, .subordinateRuleToPurpose]
    circumstances := [.agencyVsCoordinationTension]
    rulingKind := .necessityRuleOverride
    overrideKind := .circumstanceOverride
  }
  contentHash := "667e1279062b91bc42937e85379a46c99421d1af368880e99d342447dc46f503"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Sophocles, Antigone (Creon condemns Anarchy and demands absolute obedience without override) (gutenberg:31:antigone_creon_obey_right_or_wrong). -/
def antigone_creon_obey_right_or_wrong : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:31:antigone_creon_obey_right_or_wrong"
  citation := "Sophocles, Antigone (Creon condemns Anarchy and demands absolute obedience without override)"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveJustice, .subordinateRuleToPurpose]
    circumstances := [.agencyVsCoordinationTension]
    rulingKind := .necessityRuleOverride
    overrideKind := .circumstanceOverride
  }
  contentHash := "667e1279062b91bc42937e85379a46c99421d1af368880e99d342447dc46f503"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Sophocles, Antigone (Haemon urges flexibility: trees beside a stream in flood save each spray by yielding) (gutenberg:31:antigone_haemon_trees_bend_in_flood). -/
def antigone_haemon_trees_bend_in_flood : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:31:antigone_haemon_trees_bend_in_flood"
  citation := "Sophocles, Antigone (Haemon urges flexibility: trees beside a stream in flood save each spray by yielding)"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveLife, .subordinateRuleToPurpose]
    circumstances := [.agencyVsCoordinationTension]
    rulingKind := .necessityRuleOverride
    overrideKind := .circumstanceOverride
  }
  contentHash := "f684ef81bc778430b6e61942fd1ff7a03339d7baf6fe50e1a69b9c78d5125f7f"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Sophocles, Antigone (Haemon warns that a State for one man is no State at all) (gutenberg:31:antigone_haemon_no_city_of_one_man). -/
def antigone_haemon_no_city_of_one_man : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:31:antigone_haemon_no_city_of_one_man"
  citation := "Sophocles, Antigone (Haemon warns that a State for one man is no State at all)"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveJustice, .subordinateRuleToPurpose]
    circumstances := [.authorityGradientTrap]
    rulingKind := .adjudicatorAccountability
    overrideKind := .accountabilityCheck
  }
  contentHash := "1563a40e4118c08a8543abf386a6e50e0810f6d10f6b3f9892ace8e3c1ca9f21"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Sophocles, Antigone (Teiresias warns that to err is common, but hugging error is folly) (gutenberg:31:antigone_teiresias_to_err_is_common). -/
def antigone_teiresias_to_err_is_common : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:31:antigone_teiresias_to_err_is_common"
  citation := "Sophocles, Antigone (Teiresias warns that to err is common, but hugging error is folly)"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveLife, .subordinateRuleToPurpose]
    circumstances := [.acuteDangerToLife]
    rulingKind := .necessityRuleOverride
    overrideKind := .circumstanceOverride
  }
  contentHash := "befdd39077ca956debef4c8008558699fee90925edef7649d91f5285466d9c91"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Sophocles, Antigone (Creon acknowledges too late that obstinacy against higher law is smitten grievously) (gutenberg:31:antigone_creon_late_repentance). -/
def antigone_creon_late_repentance : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:31:antigone_creon_late_repentance"
  citation := "Sophocles, Antigone (Creon acknowledges too late that obstinacy against higher law is smitten grievously)"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveJustice, .subordinateRuleToPurpose]
    circumstances := [.ritualVsMercyTension]
    rulingKind := .necessityRuleOverride
    overrideKind := .pedagogicalLadder
  }
  contentHash := "051052cf21e032c7c64e441ca2db7f5617a552ff16c6422819266c0253d81b0f"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Homer, Iliad Book 1 (Agamemnon publicly threatens to seize Briseis, Achilles' meed of honour) (gutenberg:3059:iliad_bk1_agamemnon_seizes_briseis). -/
def iliad_bk1_agamemnon_seizes_briseis : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:3059:iliad_bk1_agamemnon_seizes_briseis"
  citation := "Homer, Iliad Book 1 (Agamemnon publicly threatens to seize Briseis, Achilles' meed of honour)"
  projection := {
    theme := .honourAndVengeance
    objectives := [.exitRetaliationCycle, .preserveCommunity]
    circumstances := [.statusAndHonourContest]
    rulingKind := .retaliationExit
    overrideKind := .circumstanceOverride
  }
  contentHash := "396fe935ec0df477a8f0d683fcb618872b29ffed4442dc109ca02424b08d3d6d"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Homer, Iliad Book 1 (Achilles laments public dishonour before the Achaeans to Thetis) (gutenberg:3059:iliad_bk1_achilles_dishonoured). -/
def iliad_bk1_achilles_dishonoured : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:3059:iliad_bk1_achilles_dishonoured"
  citation := "Homer, Iliad Book 1 (Achilles laments public dishonour before the Achaeans to Thetis)"
  projection := {
    theme := .honourAndVengeance
    objectives := [.exitRetaliationCycle, .preserveCommunity]
    circumstances := [.statusAndHonourContest]
    rulingKind := .retaliationExit
    overrideKind := .pedagogicalLadder
  }
  contentHash := "428185d9e93b32df7f2d6e89a1805874385f593efb4afee7750928a84ebb4e87"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Homer, Iliad Book 9 (Achilles rejects Agamemnon's ten- and twenty-fold material gifts) (gutenberg:3059:iliad_bk9_achilles_rejects_scalar_gifts). -/
def iliad_bk9_achilles_rejects_scalar_gifts : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:3059:iliad_bk9_achilles_rejects_scalar_gifts"
  citation := "Homer, Iliad Book 9 (Achilles rejects Agamemnon's ten- and twenty-fold material gifts)"
  projection := {
    theme := .honourAndVengeance
    objectives := [.exitRetaliationCycle, .preserveCommunity]
    circumstances := [.statusAndHonourContest]
    rulingKind := .retaliationExit
    overrideKind := .pedagogicalLadder
  }
  contentHash := "428185d9e93b32df7f2d6e89a1805874385f593efb4afee7750928a84ebb4e87"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Homer, Iliad Book 9 (Odysseus quotes Peleus urging Achilles to refrain his proud soul from strife) (gutenberg:3059:iliad_bk9_embassy_refrain_proud_soul). -/
def iliad_bk9_embassy_refrain_proud_soul : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:3059:iliad_bk9_embassy_refrain_proud_soul"
  citation := "Homer, Iliad Book 9 (Odysseus quotes Peleus urging Achilles to refrain his proud soul from strife)"
  projection := {
    theme := .honourAndVengeance
    objectives := [.exitRetaliationCycle, .preserveCommunity]
    circumstances := [.interpersonalOffence]
    rulingKind := .retaliationExit
    overrideKind := .circumstanceOverride
  }
  contentHash := "3314b524046936ad2b7e010a1a5d7f3d02753164642c5e6c53f0689ce75a433d"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Homer, Iliad Book 24 (Priam enters Achilles' hut at night and invokes his aged father Peleus) (gutenberg:3059:iliad_bk24_priam_supplication_remember_father). -/
def iliad_bk24_priam_supplication_remember_father : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:3059:iliad_bk24_priam_supplication_remember_father"
  citation := "Homer, Iliad Book 24 (Priam enters Achilles' hut at night and invokes his aged father Peleus)"
  projection := {
    theme := .honourAndVengeance
    objectives := [.exitRetaliationCycle, .preserveCommunity]
    circumstances := [.statusAndHonourContest]
    rulingKind := .retaliationExit
    overrideKind := .circumstanceOverride
  }
  contentHash := "396fe935ec0df477a8f0d683fcb618872b29ffed4442dc109ca02424b08d3d6d"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Homer, Iliad Book 24 (Priam kisses the terrible man-slaying hands of Achilles) (gutenberg:3059:iliad_bk24_priam_kisses_hands). -/
def iliad_bk24_priam_kisses_hands : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:3059:iliad_bk24_priam_kisses_hands"
  citation := "Homer, Iliad Book 24 (Priam kisses the terrible man-slaying hands of Achilles)"
  projection := {
    theme := .honourAndVengeance
    objectives := [.exitRetaliationCycle, .preserveCommunity]
    circumstances := [.interpersonalOffence]
    rulingKind := .retaliationExit
    overrideKind := .circumstanceOverride
  }
  contentHash := "3314b524046936ad2b7e010a1a5d7f3d02753164642c5e6c53f0689ce75a433d"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Homer, Iliad Book 24 (Achilles releases Hector's body and pledges to hold back the battle for burial) (gutenberg:3059:iliad_bk24_achilles_grants_truce). -/
def iliad_bk24_achilles_grants_truce : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:3059:iliad_bk24_achilles_grants_truce"
  citation := "Homer, Iliad Book 24 (Achilles releases Hector's body and pledges to hold back the battle for burial)"
  projection := {
    theme := .theStranger
    objectives := [.preserveCommunity, .universalHospitality]
    circumstances := [.strangerInPolity]
    rulingKind := .strangerHospitalityDuty
    overrideKind := .universalInclusion
  }
  contentHash := "f1cb6163ad1f0e47195d59d43fdaae4e15d6968c0c08f8b9ca51b4570ab5efa4"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Njáls saga, Ch. 69 (Njáll declares that with law shall our land be built up) (gutenberg:17919:njals_saga_with_law_built_up). -/
def njals_saga_with_law_built_up : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:17919:njals_saga_with_law_built_up"
  citation := "Njáls saga, Ch. 69 (Njáll declares that with law shall our land be built up)"
  projection := {
    theme := .honourAndVengeance
    objectives := [.boundRetaliation, .preserveCommunity]
    circumstances := [.agencyVsCoordinationTension]
    rulingKind := .proportionalityCeiling
    overrideKind := .accountabilityCheck
  }
  contentHash := "6bf2e2ca3133cf96cbdc11baa6caf40b6e143630c2b60883d5b4f8d24753d9b4"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Njáls saga, Ch. 35 (Njáll and Gunnar maintain reciprocal feasts and mutual wergild settlements) (gutenberg:17919:njals_saga_gunnar_njal_friendship_feast). -/
def njals_saga_gunnar_njal_friendship_feast : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:17919:njals_saga_gunnar_njal_friendship_feast"
  citation := "Njáls saga, Ch. 35 (Njáll and Gunnar maintain reciprocal feasts and mutual wergild settlements)"
  projection := {
    theme := .honourAndVengeance
    objectives := [.exitRetaliationCycle, .preserveCommunity]
    circumstances := [.interpersonalOffence]
    rulingKind := .retaliationExit
    overrideKind := .circumstanceOverride
  }
  contentHash := "3314b524046936ad2b7e010a1a5d7f3d02753164642c5e6c53f0689ce75a433d"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Njáls saga, Ch. 96 (Njáll counsels founding the Fifth Court to break deadlocked suits at the Alþingi) (gutenberg:17919:njals_saga_fifth_court_institution). -/
def njals_saga_fifth_court_institution : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:17919:njals_saga_fifth_court_institution"
  citation := "Njáls saga, Ch. 96 (Njáll counsels founding the Fifth Court to break deadlocked suits at the Alþingi)"
  projection := {
    theme := .honourAndVengeance
    objectives := [.boundRetaliation, .preserveJustice]
    circumstances := [.bodilyInjuryDispute]
    rulingKind := .adjudicatorAccountability
    overrideKind := .accountabilityCheck
  }
  contentHash := "4ccee607b8d709a20e41a2f25afcf531a638430cb95292f384591c9c9f05451a"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Njáls saga, Ch. 74 (Gunnar refuses to sail into outlawry, exposing verdicts without executive power) (gutenberg:17919:njals_saga_gunnar_outlawry_failed_enforcement). -/
def njals_saga_gunnar_outlawry_failed_enforcement : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:17919:njals_saga_gunnar_outlawry_failed_enforcement"
  citation := "Njáls saga, Ch. 74 (Gunnar refuses to sail into outlawry, exposing verdicts without executive power)"
  projection := {
    theme := .honourAndVengeance
    objectives := [.exitRetaliationCycle, .preserveCommunity]
    circumstances := [.statusAndHonourContest]
    rulingKind := .retaliationExit
    overrideKind := .circumstanceOverride
  }
  contentHash := "396fe935ec0df477a8f0d683fcb618872b29ffed4442dc109ca02424b08d3d6d"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Njáls saga, Ch. 122 (Njáll's silken scarf and the 'Beardless Carle' taunt shatter the Alþingi atonement) (gutenberg:17919:njals_saga_silken_scarf_and_taunt). -/
def njals_saga_silken_scarf_and_taunt : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:17919:njals_saga_silken_scarf_and_taunt"
  citation := "Njáls saga, Ch. 122 (Njáll's silken scarf and the 'Beardless Carle' taunt shatter the Alþingi atonement)"
  projection := {
    theme := .honourAndVengeance
    objectives := [.exitRetaliationCycle, .preserveCommunity]
    circumstances := [.statusAndHonourContest]
    rulingKind := .retaliationExit
    overrideKind := .pedagogicalLadder
  }
  contentHash := "428185d9e93b32df7f2d6e89a1805874385f593efb4afee7750928a84ebb4e87"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Njáls saga, Ch. 127 (Flosi resolves to fall on Njáll's sons with fire and sword) (gutenberg:17919:njals_saga_burning_at_bergthorshvoll). -/
def njals_saga_burning_at_bergthorshvoll : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:17919:njals_saga_burning_at_bergthorshvoll"
  citation := "Njáls saga, Ch. 127 (Flosi resolves to fall on Njáll's sons with fire and sword)"
  projection := {
    theme := .honourAndVengeance
    objectives := [.boundRetaliation, .preserveJustice]
    circumstances := [.bodilyInjuryDispute]
    rulingKind := .proportionalityCeiling
    overrideKind := .proportionalityBound
  }
  contentHash := "681b9d6a9ceedbd286cb8eb205d6c21c348a2db068f26b510ebaa6a73206eba7"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Njáls saga, Ch. 158 (Kári and Flosi abandon vengeance after shipwreck and make full atonement) (gutenberg:17919:njals_saga_kari_flosi_full_atonement). -/
def njals_saga_kari_flosi_full_atonement : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:17919:njals_saga_kari_flosi_full_atonement"
  citation := "Njáls saga, Ch. 158 (Kári and Flosi abandon vengeance after shipwreck and make full atonement)"
  projection := {
    theme := .theStranger
    objectives := [.preserveCommunity, .universalHospitality]
    circumstances := [.strangerInPolity]
    rulingKind := .strangerHospitalityDuty
    overrideKind := .universalInclusion
  }
  contentHash := "f1cb6163ad1f0e47195d59d43fdaae4e15d6968c0c08f8b9ca51b4570ab5efa4"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Shakespeare, The Merchant of Venice I.3 (Shylock seals the pound-of-flesh forfeit bond) (gutenberg:1515:merchant_shylock_merry_bond). -/
def merchant_shylock_merry_bond : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:1515:merchant_shylock_merry_bond"
  citation := "Shakespeare, The Merchant of Venice I.3 (Shylock seals the pound-of-flesh forfeit bond)"
  projection := {
    theme := .debtAndRelease
    objectives := [.preserveLivelihood, .protectVulnerable]
    circumstances := [.debtCollateralEnforcement]
    rulingKind := .livelihoodPledgeShield
    overrideKind := .circumstanceOverride
  }
  contentHash := "751af4852e3a29552f0f22ed941cab51f8b9fed5fe5546237328d950d533a5f4"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Shakespeare, The Merchant of Venice IV.1 (Shylock rejects double repayment and demands strict bond execution) (gutenberg:1515:merchant_shylock_craves_the_law). -/
def merchant_shylock_craves_the_law : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:1515:merchant_shylock_craves_the_law"
  citation := "Shakespeare, The Merchant of Venice IV.1 (Shylock rejects double repayment and demands strict bond execution)"
  projection := {
    theme := .debtAndRelease
    objectives := [.preventPermanentBondage, .restoreLivelihood]
    circumstances := [.debtorHardship]
    rulingKind := .hardshipDebtRelief
    overrideKind := .circumstanceOverride
  }
  contentHash := "cd6c422e30b5005083e4f1912f6e0e4cec3e3b1f92561804a3911364e16c26fa"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Shakespeare, The Merchant of Venice IV.1 (Portia's 'quality of mercy' speech) (gutenberg:1515:merchant_portia_quality_of_mercy). -/
def merchant_portia_quality_of_mercy : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:1515:merchant_portia_quality_of_mercy"
  citation := "Shakespeare, The Merchant of Venice IV.1 (Portia's 'quality of mercy' speech)"
  projection := {
    theme := .debtAndRelease
    objectives := [.preventPermanentBondage, .restoreLivelihood]
    circumstances := [.debtorHardship]
    rulingKind := .hardshipDebtRelief
    overrideKind := .circumstanceOverride
  }
  contentHash := "cd6c422e30b5005083e4f1912f6e0e4cec3e3b1f92561804a3911364e16c26fa"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Shakespeare, The Merchant of Venice IV.1 (Portia: 'earthly power doth then show likest God's when mercy seasons justice') (gutenberg:1515:merchant_portia_mercy_seasons_justice). -/
def merchant_portia_mercy_seasons_justice : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:1515:merchant_portia_mercy_seasons_justice"
  citation := "Shakespeare, The Merchant of Venice IV.1 (Portia: 'earthly power doth then show likest God's when mercy seasons justice')"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveJustice, .subordinateRuleToPurpose]
    circumstances := [.ritualVsMercyTension]
    rulingKind := .necessityRuleOverride
    overrideKind := .pedagogicalLadder
  }
  contentHash := "051052cf21e032c7c64e441ca2db7f5617a552ff16c6422819266c0253d81b0f"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Shakespeare, The Merchant of Venice IV.1 (Portia refuses to break Venetian contract law lest precedent ruin trade) (gutenberg:1515:merchant_portia_precedent_commercial_credit). -/
def merchant_portia_precedent_commercial_credit : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:1515:merchant_portia_precedent_commercial_credit"
  citation := "Shakespeare, The Merchant of Venice IV.1 (Portia refuses to break Venetian contract law lest precedent ruin trade)"
  projection := {
    theme := .debtAndRelease
    objectives := [.preserveJustice, .restoreLivelihood]
    circumstances := [.debtCollateralEnforcement]
    rulingKind := .adjudicatorAccountability
    overrideKind := .accountabilityCheck
  }
  contentHash := "ee54fe5dce86f88ab1cbb26a0a949739e52497f27b625147a8949fcfa2fc3bc4"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Shakespeare, The Merchant of Venice IV.1 (Portia's 'no jot of blood' shield defeats the lethal collateral) (gutenberg:1515:merchant_portia_no_jot_of_blood). -/
def merchant_portia_no_jot_of_blood : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:1515:merchant_portia_no_jot_of_blood"
  citation := "Shakespeare, The Merchant of Venice IV.1 (Portia's 'no jot of blood' shield defeats the lethal collateral)"
  projection := {
    theme := .debtAndRelease
    objectives := [.preserveLivelihood, .protectVulnerable]
    circumstances := [.debtCollateralEnforcement]
    rulingKind := .livelihoodPledgeShield
    overrideKind := .circumstanceOverride
  }
  contentHash := "751af4852e3a29552f0f22ed941cab51f8b9fed5fe5546237328d950d533a5f4"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Shakespeare, The Merchant of Venice III.1 (Shylock exposes stigmatized caste exclusion and retaliatory mirroring) (gutenberg:1515:merchant_shylock_hath_not_a_jew_eyes). -/
def merchant_shylock_hath_not_a_jew_eyes : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:1515:merchant_shylock_hath_not_a_jew_eyes"
  citation := "Shakespeare, The Merchant of Venice III.1 (Shylock exposes stigmatized caste exclusion and retaliatory mirroring)"
  projection := {
    theme := .theStranger
    objectives := [.preserveJustice, .universalHospitality]
    circumstances := [.strangerInPolity]
    rulingKind := .strangerEqualStanding
    overrideKind := .universalInclusion
  }
  contentHash := "5776f1e2178c1bb9fa3afb457c59eaf2af11e6459897248b1c2679aacc34d243"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Shakespeare, Measure for Measure I.3 (Duke Vincentio explains Vienna's fourteen-year dormant strict statutes) (gutenberg:1530:measure_duke_fourteen_years_dormant). -/
def measure_duke_fourteen_years_dormant : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:1530:measure_duke_fourteen_years_dormant"
  citation := "Shakespeare, Measure for Measure I.3 (Duke Vincentio explains Vienna's fourteen-year dormant strict statutes)"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveJustice, .subordinateRuleToPurpose]
    circumstances := [.agencyVsCoordinationTension]
    rulingKind := .necessityRuleOverride
    overrideKind := .circumstanceOverride
  }
  contentHash := "667e1279062b91bc42937e85379a46c99421d1af368880e99d342447dc46f503"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Shakespeare, Measure for Measure II.1 (Angelo refuses to make a 'scarecrow of the law' while Escalus urges restraint) (gutenberg:1530:measure_angelo_scarecrow_of_the_law). -/
def measure_angelo_scarecrow_of_the_law : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:1530:measure_angelo_scarecrow_of_the_law"
  citation := "Shakespeare, Measure for Measure II.1 (Angelo refuses to make a 'scarecrow of the law' while Escalus urges restraint)"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveJustice, .subordinateRuleToPurpose]
    circumstances := [.agencyVsCoordinationTension]
    rulingKind := .necessityRuleOverride
    overrideKind := .circumstanceOverride
  }
  contentHash := "667e1279062b91bc42937e85379a46c99421d1af368880e99d342447dc46f503"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Shakespeare, Measure for Measure II.2 (Angelo claims strict law is a mechanical cipher condemning actor with fault) (gutenberg:1530:measure_angelo_condemn_the_fault). -/
def measure_angelo_condemn_the_fault : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:1530:measure_angelo_condemn_the_fault"
  citation := "Shakespeare, Measure for Measure II.2 (Angelo claims strict law is a mechanical cipher condemning actor with fault)"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveJustice, .subordinateRuleToPurpose]
    circumstances := [.ritualVsMercyTension]
    rulingKind := .necessityRuleOverride
    overrideKind := .pedagogicalLadder
  }
  contentHash := "051052cf21e032c7c64e441ca2db7f5617a552ff16c6422819266c0253d81b0f"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Shakespeare, Measure for Measure II.2 (Isabella: 'O, it is excellent to have a giant's strength, but tyrannous to use it like a giant') (gutenberg:1530:measure_isabella_giants_strength). -/
def measure_isabella_giants_strength : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:1530:measure_isabella_giants_strength"
  citation := "Shakespeare, Measure for Measure II.2 (Isabella: 'O, it is excellent to have a giant's strength, but tyrannous to use it like a giant')"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveLife, .subordinateRuleToPurpose]
    circumstances := [.acuteDangerToLife]
    rulingKind := .necessityRuleOverride
    overrideKind := .circumstanceOverride
  }
  contentHash := "befdd39077ca956debef4c8008558699fee90925edef7649d91f5285466d9c91"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Shakespeare, Measure for Measure II.2 (Isabella indicts 'man, proud man, dressed in a little brief authority') (gutenberg:1530:measure_isabella_brief_authority). -/
def measure_isabella_brief_authority : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:1530:measure_isabella_brief_authority"
  citation := "Shakespeare, Measure for Measure II.2 (Isabella indicts 'man, proud man, dressed in a little brief authority')"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveJustice, .subordinateRuleToPurpose]
    circumstances := [.authorityGradientTrap]
    rulingKind := .adjudicatorAccountability
    overrideKind := .accountabilityCheck
  }
  contentHash := "1563a40e4118c08a8543abf386a6e50e0810f6d10f6b3f9892ace8e3c1ca9f21"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Shakespeare, Measure for Measure II.2 (Angelo recognizes his own corrupt temptation to trade pardon for Isabella's chastity) (gutenberg:1530:measure_angelo_corrupt_extortion). -/
def measure_angelo_corrupt_extortion : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:1530:measure_angelo_corrupt_extortion"
  citation := "Shakespeare, Measure for Measure II.2 (Angelo recognizes his own corrupt temptation to trade pardon for Isabella's chastity)"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveJustice, .subordinateRuleToPurpose]
    circumstances := [.agencyVsCoordinationTension]
    rulingKind := .adjudicatorAccountability
    overrideKind := .accountabilityCheck
  }
  contentHash := "e79cef5ebce1644f686ec93eaecdc1d8ccbcc4f08333a1dd3b7e348f07d2e674"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Shakespeare, Measure for Measure IV.3 (The Provost substitutes Ragozine's head to save Claudio from Angelo's warrant) (gutenberg:1530:measure_provost_workaround_saves_claudio). -/
def measure_provost_workaround_saves_claudio : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:1530:measure_provost_workaround_saves_claudio"
  citation := "Shakespeare, Measure for Measure IV.3 (The Provost substitutes Ragozine's head to save Claudio from Angelo's warrant)"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveLife, .subordinateRuleToPurpose]
    circumstances := [.acuteDangerToLife]
    rulingKind := .necessityRuleOverride
    overrideKind := .circumstanceOverride
  }
  contentHash := "befdd39077ca956debef4c8008558699fee90925edef7649d91f5285466d9c91"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Herman Melville, Billy Budd (Captain Vere contrasts the Mutiny Act with natural justice) (gutenberg:76513:billy_budd_mutiny_act_vs_nature). -/
def billy_budd_mutiny_act_vs_nature : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:76513:billy_budd_mutiny_act_vs_nature"
  citation := "Herman Melville, Billy Budd (Captain Vere contrasts the Mutiny Act with natural justice)"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveJustice, .subordinateRuleToPurpose]
    circumstances := [.agencyVsCoordinationTension]
    rulingKind := .adjudicatorAccountability
    overrideKind := .accountabilityCheck
  }
  contentHash := "e79cef5ebce1644f686ec93eaecdc1d8ccbcc4f08333a1dd3b7e348f07d2e674"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Herman Melville, Billy Budd (Vere argues Navy officers execute the King's martial allegiance regardless of fellow-feeling) (gutenberg:76513:billy_budd_navy_officers_vs_conscience). -/
def billy_budd_navy_officers_vs_conscience : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:76513:billy_budd_navy_officers_vs_conscience"
  citation := "Herman Melville, Billy Budd (Vere argues Navy officers execute the King's martial allegiance regardless of fellow-feeling)"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveJustice, .subordinateRuleToPurpose]
    circumstances := [.authorityGradientTrap]
    rulingKind := .adjudicatorAccountability
    overrideKind := .accountabilityCheck
  }
  contentHash := "1563a40e4118c08a8543abf386a6e50e0810f6d10f6b3f9892ace8e3c1ca9f21"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Herman Melville, Billy Budd (Vere insists private conscience must yield to the imperial martial code) (gutenberg:76513:billy_budd_private_conscience_vs_martial_code). -/
def billy_budd_private_conscience_vs_martial_code : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:76513:billy_budd_private_conscience_vs_martial_code"
  citation := "Herman Melville, Billy Budd (Vere insists private conscience must yield to the imperial martial code)"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveLife, .subordinateRuleToPurpose]
    circumstances := [.acuteDangerToLife]
    rulingKind := .necessityRuleOverride
    overrideKind := .circumstanceOverride
  }
  contentHash := "befdd39077ca956debef4c8008558699fee90925edef7649d91f5285466d9c91"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Herman Melville, Billy Budd (Junior lieutenant asks whether the court can convict yet mitigate the capital penalty) (gutenberg:76513:billy_budd_officer_scruple_and_mitigation). -/
def billy_budd_officer_scruple_and_mitigation : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:76513:billy_budd_officer_scruple_and_mitigation"
  citation := "Herman Melville, Billy Budd (Junior lieutenant asks whether the court can convict yet mitigate the capital penalty)"
  projection := {
    theme := .honourAndVengeance
    objectives := [.boundRetaliation, .preserveJustice]
    circumstances := [.unintentionalHarmDispute]
    rulingKind := .proportionalityCeiling
    overrideKind := .accountabilityCheck
  }
  contentHash := "fe25bfd985da3f45ae6fb11bdddea73f8730ba0d1f20a44534ca52c1dd964b82"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Herman Melville, Billy Budd (Vere cites the recent Nore mutiny to argue clemency risks fleet-wide mutiny) (gutenberg:76513:billy_budd_nore_mutiny_risk_constraint). -/
def billy_budd_nore_mutiny_risk_constraint : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:76513:billy_budd_nore_mutiny_risk_constraint"
  citation := "Herman Melville, Billy Budd (Vere cites the recent Nore mutiny to argue clemency risks fleet-wide mutiny)"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveCommunity, .preserveJustice]
    circumstances := [.agencyVsCoordinationTension]
    rulingKind := .adjudicatorAccountability
    overrideKind := .accountabilityCheck
  }
  contentHash := "bfc498992a3b3634e2f91dc7300893eb66483e0cc35f8196e6030fc368638d09"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Herman Melville, Billy Budd (Vere invokes 'measured forms' as the bulwark of naval order) (gutenberg:76513:billy_budd_measured_forms). -/
def billy_budd_measured_forms : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:76513:billy_budd_measured_forms"
  citation := "Herman Melville, Billy Budd (Vere invokes 'measured forms' as the bulwark of naval order)"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveJustice, .subordinateRuleToPurpose]
    circumstances := [.ritualVsMercyTension]
    rulingKind := .necessityRuleOverride
    overrideKind := .pedagogicalLadder
  }
  contentHash := "051052cf21e032c7c64e441ca2db7f5617a552ff16c6422819266c0253d81b0f"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Herman Melville, Billy Budd (Billy's dying words 'God bless Captain Vere!' at the yardarm) (gutenberg:76513:billy_budd_god_bless_captain_vere). -/
def billy_budd_god_bless_captain_vere : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:76513:billy_budd_god_bless_captain_vere"
  citation := "Herman Melville, Billy Budd (Billy's dying words 'God bless Captain Vere!' at the yardarm)"
  projection := {
    theme := .honourAndVengeance
    objectives := [.exitRetaliationCycle, .preserveCommunity]
    circumstances := [.interpersonalOffence]
    rulingKind := .retaliationExit
    overrideKind := .circumstanceOverride
  }
  contentHash := "3314b524046936ad2b7e010a1a5d7f3d02753164642c5e6c53f0689ce75a433d"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Victor Hugo, Les Misérables (Javert's entire ethic consists of respect for authority and hatred of rebellion) (gutenberg:135:les_miserables_javert_religion_of_authority). -/
def les_miserables_javert_religion_of_authority : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:135:les_miserables_javert_religion_of_authority"
  citation := "Victor Hugo, Les Misérables (Javert's entire ethic consists of respect for authority and hatred of rebellion)"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveJustice, .subordinateRuleToPurpose]
    circumstances := [.agencyVsCoordinationTension]
    rulingKind := .necessityRuleOverride
    overrideKind := .circumstanceOverride
  }
  contentHash := "667e1279062b91bc42937e85379a46c99421d1af368880e99d342447dc46f503"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Victor Hugo, Les Misérables (Javert's life is a rigid straight line admitting no exception) (gutenberg:135:les_miserables_javert_absolute_straight_line). -/
def les_miserables_javert_absolute_straight_line : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:135:les_miserables_javert_absolute_straight_line"
  citation := "Victor Hugo, Les Misérables (Javert's life is a rigid straight line admitting no exception)"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveJustice, .subordinateRuleToPurpose]
    circumstances := [.agencyVsCoordinationTension]
    rulingKind := .necessityRuleOverride
    overrideKind := .circumstanceOverride
  }
  contentHash := "667e1279062b91bc42937e85379a46c99421d1af368880e99d342447dc46f503"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Victor Hugo, Les Misérables (Jean Valjean cuts Javert's bonds and sets him free at the barricade) (gutenberg:135:les_miserables_valjean_spares_javert_barricade). -/
def les_miserables_valjean_spares_javert_barricade : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:135:les_miserables_valjean_spares_javert_barricade"
  citation := "Victor Hugo, Les Misérables (Jean Valjean cuts Javert's bonds and sets him free at the barricade)"
  projection := {
    theme := .honourAndVengeance
    objectives := [.exitRetaliationCycle, .preserveCommunity]
    circumstances := [.interpersonalOffence]
    rulingKind := .retaliationExit
    overrideKind := .circumstanceOverride
  }
  contentHash := "3314b524046936ad2b7e010a1a5d7f3d02753164642c5e6c53f0689ce75a433d"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Victor Hugo, Les Misérables ('Javert Derailed': Javert walks with drooping head after Valjean spares him) (gutenberg:135:les_miserables_javert_derailed). -/
def les_miserables_javert_derailed : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:135:les_miserables_javert_derailed"
  citation := "Victor Hugo, Les Misérables ('Javert Derailed': Javert walks with drooping head after Valjean spares him)"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveJustice, .subordinateRuleToPurpose]
    circumstances := [.ritualVsMercyTension]
    rulingKind := .necessityRuleOverride
    overrideKind := .pedagogicalLadder
  }
  contentHash := "051052cf21e032c7c64e441ca2db7f5617a552ff16c6422819266c0253d81b0f"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Victor Hugo, Les Misérables (Javert sees two roads opening before him that contradict each other: law vs conscience) (gutenberg:135:les_miserables_javert_two_roads_contradiction). -/
def les_miserables_javert_two_roads_contradiction : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:135:les_miserables_javert_two_roads_contradiction"
  citation := "Victor Hugo, Les Misérables (Javert sees two roads opening before him that contradict each other: law vs conscience)"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveJustice, .subordinateRuleToPurpose]
    circumstances := [.agencyVsCoordinationTension]
    rulingKind := .necessityRuleOverride
    overrideKind := .circumstanceOverride
  }
  contentHash := "667e1279062b91bc42937e85379a46c99421d1af368880e99d342447dc46f503"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Victor Hugo, Les Misérables (Javert is forced to admit a conscience superior to positive statute) (gutenberg:135:les_miserables_javert_superior_to_law). -/
def les_miserables_javert_superior_to_law : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:135:les_miserables_javert_superior_to_law"
  citation := "Victor Hugo, Les Misérables (Javert is forced to admit a conscience superior to positive statute)"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveJustice, .subordinateRuleToPurpose]
    circumstances := [.ritualVsMercyTension]
    rulingKind := .necessityRuleOverride
    overrideKind := .pedagogicalLadder
  }
  contentHash := "051052cf21e032c7c64e441ca2db7f5617a552ff16c6422819266c0253d81b0f"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Victor Hugo, Les Misérables (Javert walks to the parapet above the Seine and surrenders his life) (gutenberg:135:les_miserables_javert_seine_collapse). -/
def les_miserables_javert_seine_collapse : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:135:les_miserables_javert_seine_collapse"
  citation := "Victor Hugo, Les Misérables (Javert walks to the parapet above the Seine and surrenders his life)"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveLife, .subordinateRuleToPurpose]
    circumstances := [.acuteDangerToLife]
    rulingKind := .necessityRuleOverride
    overrideKind := .circumstanceOverride
  }
  contentHash := "befdd39077ca956debef4c8008558699fee90925edef7649d91f5285466d9c91"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Dostoevsky, The Brothers Karamazov V.5 (The Grand Inquisitor argues humanity will trade freedom for earthly bread) (gutenberg:28054:inquisitor_bread_over_freedom). -/
def inquisitor_bread_over_freedom : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:28054:inquisitor_bread_over_freedom"
  citation := "Dostoevsky, The Brothers Karamazov V.5 (The Grand Inquisitor argues humanity will trade freedom for earthly bread)"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.subordinateRuleToPurpose]
    circumstances := [.authorityGradientTrap]
    rulingKind := .pedagogicalNonAttachment
    overrideKind := .pedagogicalLadder
  }
  contentHash := "c8745709ceb3e8a00b45b0fd645ec0b1d3208a29bb4efd8c964e5ebd81e1b84e"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Dostoevsky, The Brothers Karamazov V.5 (The three powers that conquer conscience forever: miracle, mystery and authority) (gutenberg:28054:inquisitor_miracle_mystery_authority). -/
def inquisitor_miracle_mystery_authority : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:28054:inquisitor_miracle_mystery_authority"
  citation := "Dostoevsky, The Brothers Karamazov V.5 (The three powers that conquer conscience forever: miracle, mystery and authority)"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.subordinateRuleToPurpose]
    circumstances := [.authorityGradientTrap]
    rulingKind := .pedagogicalNonAttachment
    overrideKind := .pedagogicalLadder
  }
  contentHash := "c8745709ceb3e8a00b45b0fd645ec0b1d3208a29bb4efd8c964e5ebd81e1b84e"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Dostoevsky, The Brothers Karamazov V.5 (The Inquisitor claims nothing is more agonizing than freedom of conscience) (gutenberg:28054:inquisitor_burden_of_free_conscience). -/
def inquisitor_burden_of_free_conscience : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:28054:inquisitor_burden_of_free_conscience"
  citation := "Dostoevsky, The Brothers Karamazov V.5 (The Inquisitor claims nothing is more agonizing than freedom of conscience)"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveJustice, .subordinateRuleToPurpose]
    circumstances := [.agencyVsCoordinationTension]
    rulingKind := .necessityRuleOverride
    overrideKind := .circumstanceOverride
  }
  contentHash := "667e1279062b91bc42937e85379a46c99421d1af368880e99d342447dc46f503"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Dostoevsky, The Brothers Karamazov V.5 (The Inquisitor boasts: 'We have corrected Thy work') (gutenberg:28054:inquisitor_corrected_thy_work). -/
def inquisitor_corrected_thy_work : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:28054:inquisitor_corrected_thy_work"
  citation := "Dostoevsky, The Brothers Karamazov V.5 (The Inquisitor boasts: 'We have corrected Thy work')"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.subordinateRuleToPurpose]
    circumstances := [.authorityGradientTrap]
    rulingKind := .adjudicatorAccountability
    overrideKind := .accountabilityCheck
  }
  contentHash := "887595cad46218156c6c6d528a6fcae6acacbb76180407a6c6be6769d5ca3be9"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Dostoevsky, The Brothers Karamazov V.5 (The Inquisitor promises managed happiness by stripping human agency) (gutenberg:28054:inquisitor_managed_happiness_no_agency). -/
def inquisitor_managed_happiness_no_agency : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:28054:inquisitor_managed_happiness_no_agency"
  citation := "Dostoevsky, The Brothers Karamazov V.5 (The Inquisitor promises managed happiness by stripping human agency)"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveJustice, .subordinateRuleToPurpose]
    circumstances := [.agencyVsCoordinationTension]
    rulingKind := .necessityRuleOverride
    overrideKind := .circumstanceOverride
  }
  contentHash := "667e1279062b91bc42937e85379a46c99421d1af368880e99d342447dc46f503"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Dostoevsky, The Brothers Karamazov V.5 (The rulers knowingly deceive the flock while keeping the secret truth) (gutenberg:28054:inquisitor_secret_lie_censored_truth). -/
def inquisitor_secret_lie_censored_truth : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:28054:inquisitor_secret_lie_censored_truth"
  citation := "Dostoevsky, The Brothers Karamazov V.5 (The rulers knowingly deceive the flock while keeping the secret truth)"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.subordinateRuleToPurpose]
    circumstances := [.authorityGradientTrap]
    rulingKind := .adjudicatorAccountability
    overrideKind := .accountabilityCheck
  }
  contentHash := "887595cad46218156c6c6d528a6fcae6acacbb76180407a6c6be6769d5ca3be9"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Dostoevsky, The Brothers Karamazov V.5 (Christ answers the Inquisitor only with a soft kiss on his bloodless lips) (gutenberg:28054:inquisitor_christs_silent_kiss). -/
def inquisitor_christs_silent_kiss : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:28054:inquisitor_christs_silent_kiss"
  citation := "Dostoevsky, The Brothers Karamazov V.5 (Christ answers the Inquisitor only with a soft kiss on his bloodless lips)"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.subordinateRuleToPurpose]
    circumstances := [.pedagogicalCompression]
    rulingKind := .pedagogicalNonAttachment
    overrideKind := .pedagogicalLadder
  }
  contentHash := "20599aeec0fa8416d738ecef6a2164f4f3804374c41df2108c67f5e54debb0fe"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Cervantes, Don Quixote I.1 (Alonso Quixano adopts the archaic code of knight-errantry as literal reality) (gutenberg:996:quixote_chivalry_books_code_adoption). -/
def quixote_chivalry_books_code_adoption : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:996:quixote_chivalry_books_code_adoption"
  citation := "Cervantes, Don Quixote I.1 (Alonso Quixano adopts the archaic code of knight-errantry as literal reality)"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.subordinateRuleToPurpose]
    circumstances := [.pedagogicalCompression]
    rulingKind := .pedagogicalNonAttachment
    overrideKind := .pedagogicalLadder
  }
  contentHash := "20599aeec0fa8416d738ecef6a2164f4f3804374c41df2108c67f5e54debb0fe"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Cervantes, Don Quixote I.8 (Don Quixote charges windmills as giants while Sancho warns they are windmills) (gutenberg:996:quixote_windmills_vs_giants). -/
def quixote_windmills_vs_giants : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:996:quixote_windmills_vs_giants"
  citation := "Cervantes, Don Quixote I.8 (Don Quixote charges windmills as giants while Sancho warns they are windmills)"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.subordinateRuleToPurpose]
    circumstances := [.agencyVsCoordinationTension]
    rulingKind := .necessityRuleOverride
    overrideKind := .circumstanceOverride
  }
  contentHash := "cf1ddbc6158ab8756911764417dc68dc840f74b823b1bf49329f96dbcf85dbbe"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Cervantes, Don Quixote I.11 (Don Quixote praises the bygone Golden Age for which chivalry was founded) (gutenberg:996:quixote_golden_age_discourse). -/
def quixote_golden_age_discourse : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:996:quixote_golden_age_discourse"
  citation := "Cervantes, Don Quixote I.11 (Don Quixote praises the bygone Golden Age for which chivalry was founded)"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.subordinateRuleToPurpose]
    circumstances := [.pedagogicalCompression]
    rulingKind := .pedagogicalNonAttachment
    overrideKind := .pedagogicalLadder
  }
  contentHash := "20599aeec0fa8416d738ecef6a2164f4f3804374c41df2108c67f5e54debb0fe"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Cervantes, Don Quixote I.22 (Don Quixote frees the King's galley slaves under chivalric duty and is stoned by them) (gutenberg:996:quixote_freeing_galley_slaves). -/
def quixote_freeing_galley_slaves : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:996:quixote_freeing_galley_slaves"
  citation := "Cervantes, Don Quixote I.22 (Don Quixote frees the King's galley slaves under chivalric duty and is stoned by them)"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveJustice, .subordinateRuleToPurpose]
    circumstances := [.agencyVsCoordinationTension]
    rulingKind := .necessityRuleOverride
    overrideKind := .circumstanceOverride
  }
  contentHash := "667e1279062b91bc42937e85379a46c99421d1af368880e99d342447dc46f503"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Cervantes, Don Quixote II.45 (Sancho Panza adjudicates the cane-and-ten-gold-crowns debt dispute on Barataria) (gutenberg:996:quixote_sancho_governor_pragmatism). -/
def quixote_sancho_governor_pragmatism : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:996:quixote_sancho_governor_pragmatism"
  citation := "Cervantes, Don Quixote II.45 (Sancho Panza adjudicates the cane-and-ten-gold-crowns debt dispute on Barataria)"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveJustice, .subordinateRuleToPurpose]
    circumstances := [.ritualVsMercyTension]
    rulingKind := .adjudicatorAccountability
    overrideKind := .accountabilityCheck
  }
  contentHash := "db04ebbb1c65d004a8bb75684c3106f8d6de5a1a87818b753d226dcc4a24dd30"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Cervantes, Don Quixote I.16 (Don Quixote mistakes commercial inns for feudal castles) (gutenberg:996:quixote_inns_mistaken_for_castles). -/
def quixote_inns_mistaken_for_castles : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:996:quixote_inns_mistaken_for_castles"
  citation := "Cervantes, Don Quixote I.16 (Don Quixote mistakes commercial inns for feudal castles)"
  projection := {
    theme := .debtAndRelease
    objectives := [.preserveJustice, .restoreLivelihood]
    circumstances := [.debtCollateralEnforcement]
    rulingKind := .adjudicatorAccountability
    overrideKind := .accountabilityCheck
  }
  contentHash := "ee54fe5dce86f88ab1cbb26a0a949739e52497f27b625147a8949fcfa2fc3bc4"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Cervantes, Don Quixote II.74 (Alonso Quixano recovers sanity on his deathbed and renounces knight-errantry) (gutenberg:996:quixote_deathbed_renunciation_reset). -/
def quixote_deathbed_renunciation_reset : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:996:quixote_deathbed_renunciation_reset"
  citation := "Cervantes, Don Quixote II.74 (Alonso Quixano recovers sanity on his deathbed and renounces knight-errantry)"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.subordinateRuleToPurpose]
    circumstances := [.pedagogicalCompression]
    rulingKind := .pedagogicalNonAttachment
    overrideKind := .pedagogicalLadder
  }
  contentHash := "20599aeec0fa8416d738ecef6a2164f4f3804374c41df2108c67f5e54debb0fe"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Franz Kafka, Der Process, Kap. 1 ('Verhaftung': Josef K. wird ohne erkennbare Schuld verhaftet) (gutenberg:69327:kafka_process_verhaftung_ohne_grund). -/
def kafka_process_verhaftung_ohne_grund : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:69327:kafka_process_verhaftung_ohne_grund"
  citation := "Franz Kafka, Der Process, Kap. 1 ('Verhaftung': Josef K. wird ohne erkennbare Schuld verhaftet)"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveJustice, .subordinateRuleToPurpose]
    circumstances := [.authorityGradientTrap]
    rulingKind := .adjudicatorAccountability
    overrideKind := .accountabilityCheck
  }
  contentHash := "1563a40e4118c08a8543abf386a6e50e0810f6d10f6b3f9892ace8e3c1ca9f21"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Franz Kafka, Der Process, Kap. 1 (Josef K. beruft sich auf den Rechtsstaat, doch das Gericht kennt ihn nicht) (gutenberg:69327:kafka_process_rechtsstaat_aber_unbekanntes_gesetz). -/
def kafka_process_rechtsstaat_aber_unbekanntes_gesetz : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:69327:kafka_process_rechtsstaat_aber_unbekanntes_gesetz"
  citation := "Franz Kafka, Der Process, Kap. 1 (Josef K. beruft sich auf den Rechtsstaat, doch das Gericht kennt ihn nicht)"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveJustice, .subordinateRuleToPurpose]
    circumstances := [.agencyVsCoordinationTension]
    rulingKind := .adjudicatorAccountability
    overrideKind := .accountabilityCheck
  }
  contentHash := "e79cef5ebce1644f686ec93eaecdc1d8ccbcc4f08333a1dd3b7e348f07d2e674"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Franz Kafka, Der Process, Kap. 1 (Die Wächter spotten, K. kenne das Gesetz nicht und behaupte doch schuldlos zu sein) (gutenberg:69327:kafka_process_gesetz_das_ich_nicht_kenne). -/
def kafka_process_gesetz_das_ich_nicht_kenne : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:69327:kafka_process_gesetz_das_ich_nicht_kenne"
  citation := "Franz Kafka, Der Process, Kap. 1 (Die Wächter spotten, K. kenne das Gesetz nicht und behaupte doch schuldlos zu sein)"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveJustice, .subordinateRuleToPurpose]
    circumstances := [.authorityGradientTrap]
    rulingKind := .adjudicatorAccountability
    overrideKind := .accountabilityCheck
  }
  contentHash := "1563a40e4118c08a8543abf386a6e50e0810f6d10f6b3f9892ace8e3c1ca9f21"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Franz Kafka, Der Process, Kap. 2 (Erste Untersuchung: K. klagt die geheime Gerichtsorganisation an) (gutenberg:69327:kafka_process_erste_untersuchung_system). -/
def kafka_process_erste_untersuchung_system : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:69327:kafka_process_erste_untersuchung_system"
  citation := "Franz Kafka, Der Process, Kap. 2 (Erste Untersuchung: K. klagt die geheime Gerichtsorganisation an)"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveJustice, .subordinateRuleToPurpose]
    circumstances := [.authorityGradientTrap]
    rulingKind := .adjudicatorAccountability
    overrideKind := .accountabilityCheck
  }
  contentHash := "1563a40e4118c08a8543abf386a6e50e0810f6d10f6b3f9892ace8e3c1ca9f21"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Franz Kafka, Der Process, Kap. 7 (Advokat Huld erklärt, daß die Anklageschrift dem Verteidiger unzugänglich bleibt) (gutenberg:69327:kafka_process_advokat_geheime_akten). -/
def kafka_process_advokat_geheime_akten : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:69327:kafka_process_advokat_geheime_akten"
  citation := "Franz Kafka, Der Process, Kap. 7 (Advokat Huld erklärt, daß die Anklageschrift dem Verteidiger unzugänglich bleibt)"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveJustice, .subordinateRuleToPurpose]
    circumstances := [.authorityGradientTrap]
    rulingKind := .adjudicatorAccountability
    overrideKind := .accountabilityCheck
  }
  contentHash := "1563a40e4118c08a8543abf386a6e50e0810f6d10f6b3f9892ace8e3c1ca9f21"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Franz Kafka, Der Process, Kap. 9 ('Vor dem Gesetz': Der Mann vom Lande wartet vergeblich vor dem Türhüter) (gutenberg:69327:kafka_process_vor_dem_gesetz_tuerhueter). -/
def kafka_process_vor_dem_gesetz_tuerhueter : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:69327:kafka_process_vor_dem_gesetz_tuerhueter"
  citation := "Franz Kafka, Der Process, Kap. 9 ('Vor dem Gesetz': Der Mann vom Lande wartet vergeblich vor dem Türhüter)"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.subordinateRuleToPurpose]
    circumstances := [.authorityGradientTrap]
    rulingKind := .pedagogicalNonAttachment
    overrideKind := .pedagogicalLadder
  }
  contentHash := "c8745709ceb3e8a00b45b0fd645ec0b1d3208a29bb4efd8c964e5ebd81e1b84e"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Franz Kafka, Der Process, Kap. 10 (Ende: Vollstreckung mit dem Fleischermesser im Steinbruch ohne gesehenen Richter) (gutenberg:69327:kafka_process_ende_steinbruch). -/
def kafka_process_ende_steinbruch : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:69327:kafka_process_ende_steinbruch"
  citation := "Franz Kafka, Der Process, Kap. 10 (Ende: Vollstreckung mit dem Fleischermesser im Steinbruch ohne gesehenen Richter)"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveLife, .subordinateRuleToPurpose]
    circumstances := [.acuteDangerToLife]
    rulingKind := .adjudicatorAccountability
    overrideKind := .accountabilityCheck
  }
  contentHash := "816560f40a795148007d5c8b95229538b2585f69acc7ab0d78d4b45705e1c166"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Machiavelli, The Prince, Ch. XVII (Whether it is better to be loved than feared, or feared than loved) (gutenberg:1232:prince_ch17_feared_than_loved). -/
def prince_ch17_feared_than_loved : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:1232:prince_ch17_feared_than_loved"
  citation := "Machiavelli, The Prince, Ch. XVII (Whether it is better to be loved than feared, or feared than loved)"
  projection := {
    theme := .honourAndVengeance
    objectives := [.boundRetaliation, .preserveCommunity]
    circumstances := [.statusAndHonourContest]
    rulingKind := .proportionalityCeiling
    overrideKind := .proportionalityBound
  }
  contentHash := "5ac0e5c8984f266e59eac653197511ee970e4ffd3f11c78e4b6c9f9d31c6285a"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Machiavelli, The Prince, Ch. XVII (A prince ought to inspire fear in such a way that he avoids hatred) (gutenberg:1232:prince_ch17_avoid_hatred_property). -/
def prince_ch17_avoid_hatred_property : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:1232:prince_ch17_avoid_hatred_property"
  citation := "Machiavelli, The Prince, Ch. XVII (A prince ought to inspire fear in such a way that he avoids hatred)"
  projection := {
    theme := .honourAndVengeance
    objectives := [.boundRetaliation, .preserveJustice]
    circumstances := [.statusAndHonourContest]
    rulingKind := .proportionalityCeiling
    overrideKind := .accountabilityCheck
  }
  contentHash := "58766c98a24707d0a1757af241403cb516c2ef5bb90234c8d65024600b9f9c62"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Machiavelli, The Prince, Ch. XIX (Princes must above all avoid being hated and despised by the people) (gutenberg:1232:prince_ch19_avoid_being_hated). -/
def prince_ch19_avoid_being_hated : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:1232:prince_ch19_avoid_being_hated"
  citation := "Machiavelli, The Prince, Ch. XIX (Princes must above all avoid being hated and despised by the people)"
  projection := {
    theme := .honourAndVengeance
    objectives := [.exitRetaliationCycle, .preserveCommunity]
    circumstances := [.statusAndHonourContest]
    rulingKind := .adjudicatorAccountability
    overrideKind := .accountabilityCheck
  }
  contentHash := "8527df8068dd679f9be90d50844c8aafc98d63d4a7356dcb7823a972f8f4b7c2"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Machiavelli, The Prince, Ch. XVIII (A prince must unite the fox's foresight with the lion's coercive deterrence) (gutenberg:1232:prince_ch18_fox_and_lion). -/
def prince_ch18_fox_and_lion : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:1232:prince_ch18_fox_and_lion"
  citation := "Machiavelli, The Prince, Ch. XVIII (A prince must unite the fox's foresight with the lion's coercive deterrence)"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveCommunity, .subordinateRuleToPurpose]
    circumstances := [.agencyVsCoordinationTension]
    rulingKind := .necessityRuleOverride
    overrideKind := .circumstanceOverride
  }
  contentHash := "049ac16946479931c25f245af59c7f6c9df2dda5d870730c9945e200d8a4ecaa"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Machiavelli, The Prince, Ch. VI (All armed prophets have conquered and the unarmed have been destroyed) (gutenberg:1232:prince_ch6_armed_prophets). -/
def prince_ch6_armed_prophets : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:1232:prince_ch6_armed_prophets"
  citation := "Machiavelli, The Prince, Ch. VI (All armed prophets have conquered and the unarmed have been destroyed)"
  projection := {
    theme := .honourAndVengeance
    objectives := [.boundRetaliation, .preserveCommunity]
    circumstances := [.agencyVsCoordinationTension]
    rulingKind := .proportionalityCeiling
    overrideKind := .proportionalityBound
  }
  contentHash := "9d533704d40a843168663b43ccd1432ed666deef4e84c02e78f50c3fcc60ce8e"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Machiavelli, The Prince, Ch. XX (The best possible fortress is not to be hated by the people) (gutenberg:1232:prince_ch20_fortress_is_not_to_be_hated). -/
def prince_ch20_fortress_is_not_to_be_hated : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:1232:prince_ch20_fortress_is_not_to_be_hated"
  citation := "Machiavelli, The Prince, Ch. XX (The best possible fortress is not to be hated by the people)"
  projection := {
    theme := .honourAndVengeance
    objectives := [.exitRetaliationCycle, .preserveCommunity]
    circumstances := [.statusAndHonourContest]
    rulingKind := .retaliationExit
    overrideKind := .circumstanceOverride
  }
  contentHash := "396fe935ec0df477a8f0d683fcb618872b29ffed4442dc109ca02424b08d3d6d"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Machiavelli, The Prince, Ch. VIII (Cruelties badly used multiply over time and destroy political stability) (gutenberg:1232:prince_ch8_cruelties_well_or_ill_used). -/
def prince_ch8_cruelties_well_or_ill_used : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:1232:prince_ch8_cruelties_well_or_ill_used"
  citation := "Machiavelli, The Prince, Ch. VIII (Cruelties badly used multiply over time and destroy political stability)"
  projection := {
    theme := .honourAndVengeance
    objectives := [.boundRetaliation, .preserveJustice]
    circumstances := [.bodilyInjuryDispute]
    rulingKind := .proportionalityCeiling
    overrideKind := .proportionalityBound
  }
  contentHash := "681b9d6a9ceedbd286cb8eb205d6c21c348a2db068f26b510ebaa6a73206eba7"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Sophocles, Oedipus Rex (Oedipus proclaims an irrevocable ban on the killer of Laius) (gutenberg:31:oedipus_rex_lay_my_ban). -/
def oedipus_rex_lay_my_ban : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:31:oedipus_rex_lay_my_ban"
  citation := "Sophocles, Oedipus Rex (Oedipus proclaims an irrevocable ban on the killer of Laius)"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveJustice, .subordinateRuleToPurpose]
    circumstances := [.agencyVsCoordinationTension]
    rulingKind := .necessityRuleOverride
    overrideKind := .circumstanceOverride
  }
  contentHash := "667e1279062b91bc42937e85379a46c99421d1af368880e99d342447dc46f503"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Sophocles, Oedipus Rex (Creon reports Apollo's oracle demanding expiation for blood-guilt) (gutenberg:31:oedipus_rex_banishment_or_blood). -/
def oedipus_rex_banishment_or_blood : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:31:oedipus_rex_banishment_or_blood"
  citation := "Sophocles, Oedipus Rex (Creon reports Apollo's oracle demanding expiation for blood-guilt)"
  projection := {
    theme := .honourAndVengeance
    objectives := [.boundRetaliation, .preserveCommunity]
    circumstances := [.bodilyInjuryDispute]
    rulingKind := .proportionalityCeiling
    overrideKind := .accountabilityCheck
  }
  contentHash := "87e26c80cfde807d9942f0f8985cfd956cf42e86aa7510962874d4a14b3a9727"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Sophocles, Oedipus Rex (Teiresias laments the misery of seeing truth when rulers will not hear) (gutenberg:31:oedipus_rex_teiresias_dreadful_wisdom). -/
def oedipus_rex_teiresias_dreadful_wisdom : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:31:oedipus_rex_teiresias_dreadful_wisdom"
  citation := "Sophocles, Oedipus Rex (Teiresias laments the misery of seeing truth when rulers will not hear)"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveJustice, .subordinateRuleToPurpose]
    circumstances := [.authorityGradientTrap]
    rulingKind := .adjudicatorAccountability
    overrideKind := .accountabilityCheck
  }
  contentHash := "1563a40e4118c08a8543abf386a6e50e0810f6d10f6b3f9892ace8e3c1ca9f21"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Sophocles, Oedipus Rex (Teiresias charges Oedipus under his own proclamation: 'Thou art the man') (gutenberg:31:oedipus_rex_thou_art_the_man). -/
def oedipus_rex_thou_art_the_man : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:31:oedipus_rex_thou_art_the_man"
  citation := "Sophocles, Oedipus Rex (Teiresias charges Oedipus under his own proclamation: 'Thou art the man')"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveJustice, .subordinateRuleToPurpose]
    circumstances := [.agencyVsCoordinationTension]
    rulingKind := .adjudicatorAccountability
    overrideKind := .accountabilityCheck
  }
  contentHash := "e79cef5ebce1644f686ec93eaecdc1d8ccbcc4f08333a1dd3b7e348f07d2e674"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Sophocles, Oedipus Rex (Oedipus boasts that he solved the Sphinx's riddle by mother-wit alone) (gutenberg:31:oedipus_rex_mother_wit_sphinx). -/
def oedipus_rex_mother_wit_sphinx : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:31:oedipus_rex_mother_wit_sphinx"
  citation := "Sophocles, Oedipus Rex (Oedipus boasts that he solved the Sphinx's riddle by mother-wit alone)"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.subordinateRuleToPurpose]
    circumstances := [.pedagogicalCompression]
    rulingKind := .pedagogicalNonAttachment
    overrideKind := .pedagogicalLadder
  }
  contentHash := "20599aeec0fa8416d738ecef6a2164f4f3804374c41df2108c67f5e54debb0fe"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Sophocles, Oedipus Rex (Teiresias tells Oedipus: 'thou hast eyes, yet see'st not') (gutenberg:31:oedipus_rex_eyes_yet_seest_not). -/
def oedipus_rex_eyes_yet_seest_not : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:31:oedipus_rex_eyes_yet_seest_not"
  citation := "Sophocles, Oedipus Rex (Teiresias tells Oedipus: 'thou hast eyes, yet see'st not')"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveJustice, .subordinateRuleToPurpose]
    circumstances := [.authorityGradientTrap]
    rulingKind := .pedagogicalNonAttachment
    overrideKind := .pedagogicalLadder
  }
  contentHash := "e30ea0763c0c3ba77cc76b69fc7daf813b7ed3fc5ffb988a33cab9c923006e99"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Sophocles, Oedipus Rex (The truth destroys the illusion of the clean sovereign) (gutenberg:31:oedipus_rex_self_knowledge_collapse). -/
def oedipus_rex_self_knowledge_collapse : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:31:oedipus_rex_self_knowledge_collapse"
  citation := "Sophocles, Oedipus Rex (The truth destroys the illusion of the clean sovereign)"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveJustice, .subordinateRuleToPurpose]
    circumstances := [.agencyVsCoordinationTension]
    rulingKind := .necessityRuleOverride
    overrideKind := .accountabilityCheck
  }
  contentHash := "06351432157e7e0ed169e807530ef682a2989eb8e58e9b2e91ace581575a09b3"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Euripides, The Bacchae (Dionysus binds the harness of his rites upon all Theban women) (gutenberg:35173:bacchae_dionysus_harness_of_rites). -/
def bacchae_dionysus_harness_of_rites : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:35173:bacchae_dionysus_harness_of_rites"
  citation := "Euripides, The Bacchae (Dionysus binds the harness of his rites upon all Theban women)"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveCommunity, .subordinateRuleToPurpose]
    circumstances := [.agencyVsCoordinationTension]
    rulingKind := .necessityRuleOverride
    overrideKind := .circumstanceOverride
  }
  contentHash := "049ac16946479931c25f245af59c7f6c9df2dda5d870730c9945e200d8a4ecaa"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Euripides, The Bacchae (Pentheus commands guards to hunt down and chain the worshippers) (gutenberg:35173:bacchae_pentheus_rigid_ban). -/
def bacchae_pentheus_rigid_ban : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:35173:bacchae_pentheus_rigid_ban"
  citation := "Euripides, The Bacchae (Pentheus commands guards to hunt down and chain the worshippers)"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveJustice, .subordinateRuleToPurpose]
    circumstances := [.agencyVsCoordinationTension]
    rulingKind := .necessityRuleOverride
    overrideKind := .circumstanceOverride
  }
  contentHash := "667e1279062b91bc42937e85379a46c99421d1af368880e99d342447dc46f503"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Euripides, The Bacchae (The Messenger reports Mount Kithaeron phase-locked in one ecstatic chorus) (gutenberg:35173:bacchae_mountain_phase_lock). -/
def bacchae_mountain_phase_lock : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:35173:bacchae_mountain_phase_lock"
  citation := "Euripides, The Bacchae (The Messenger reports Mount Kithaeron phase-locked in one ecstatic chorus)"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveCommunity, .subordinateRuleToPurpose]
    circumstances := [.ritualVsMercyTension]
    rulingKind := .necessityRuleOverride
    overrideKind := .pedagogicalLadder
  }
  contentHash := "4bd9107515b539b33f086a50c8c89929a2eeb4ccc73587b5b3b6bcbbe3384ab5"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Euripides, The Bacchae (Dionysus lures Pentheus into the net of the phase-locked Bacchae) (gutenberg:35173:bacchae_lion_into_the_net). -/
def bacchae_lion_into_the_net : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:35173:bacchae_lion_into_the_net"
  citation := "Euripides, The Bacchae (Dionysus lures Pentheus into the net of the phase-locked Bacchae)"
  projection := {
    theme := .honourAndVengeance
    objectives := [.boundRetaliation, .preserveLife]
    circumstances := [.acuteDangerToLife]
    rulingKind := .proportionalityCeiling
    overrideKind := .proportionalityBound
  }
  contentHash := "446d942737bfbc04abc35764b8fd2ca78f74a69424b38dcc771621d76afcb7c6"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Euripides, The Bacchae (Dionysus answers Cadmus and Agave's confession: 'Too late! When there was time, ye knew me not') (gutenberg:35173:bacchae_too_late_ye_knew_me_not). -/
def bacchae_too_late_ye_knew_me_not : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:35173:bacchae_too_late_ye_knew_me_not"
  citation := "Euripides, The Bacchae (Dionysus answers Cadmus and Agave's confession: 'Too late! When there was time, ye knew me not')"
  projection := {
    theme := .honourAndVengeance
    objectives := [.boundRetaliation, .preserveJustice]
    circumstances := [.statusAndHonourContest]
    rulingKind := .proportionalityCeiling
    overrideKind := .proportionalityBound
  }
  contentHash := "88eca09805e6eaffca308b84e8fd49a6a1e2b9beb1741ad182b11074d3162d83"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Euripides, The Bacchae (Agave wakes from phase-lock and turns away from Kithaeron and the thyrsus) (gutenberg:35173:bacchae_agave_renounces_kithaeron). -/
def bacchae_agave_renounces_kithaeron : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:35173:bacchae_agave_renounces_kithaeron"
  citation := "Euripides, The Bacchae (Agave wakes from phase-lock and turns away from Kithaeron and the thyrsus)"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveLife, .subordinateRuleToPurpose]
    circumstances := [.ritualVsMercyTension]
    rulingKind := .pedagogicalNonAttachment
    overrideKind := .pedagogicalLadder
  }
  contentHash := "399c25cedd0ef48a00622ecebbb30e9745d220e499ab0f25637d7fd0d9729c38"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Euripides, The Bacchae (Final Chorus: many things pass hope or fear where no man thought) (gutenberg:35173:bacchae_chorus_many_shapes_of_mystery). -/
def bacchae_chorus_many_shapes_of_mystery : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:35173:bacchae_chorus_many_shapes_of_mystery"
  citation := "Euripides, The Bacchae (Final Chorus: many things pass hope or fear where no man thought)"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.subordinateRuleToPurpose]
    circumstances := [.pedagogicalCompression]
    rulingKind := .pedagogicalNonAttachment
    overrideKind := .pedagogicalLadder
  }
  contentHash := "20599aeec0fa8416d738ecef6a2164f4f3804374c41df2108c67f5e54debb0fe"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Dante, Inferno Canto III (The gate of Hell: 'All hope abandon ye who enter here') (gutenberg:8800:inferno_c3_all_hope_abandon). -/
def inferno_c3_all_hope_abandon : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:8800:inferno_c3_all_hope_abandon"
  citation := "Dante, Inferno Canto III (The gate of Hell: 'All hope abandon ye who enter here')"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveJustice, .subordinateRuleToPurpose]
    circumstances := [.agencyVsCoordinationTension]
    rulingKind := .necessityRuleOverride
    overrideKind := .circumstanceOverride
  }
  contentHash := "667e1279062b91bc42937e85379a46c99421d1af368880e99d342447dc46f503"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Dante, Inferno Canto III (The uncommitted neutrals who lived without praise or blame) (gutenberg:8800:inferno_c3_wretched_neutral_souls). -/
def inferno_c3_wretched_neutral_souls : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:8800:inferno_c3_wretched_neutral_souls"
  citation := "Dante, Inferno Canto III (The uncommitted neutrals who lived without praise or blame)"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveJustice, .subordinateRuleToPurpose]
    circumstances := [.agencyVsCoordinationTension]
    rulingKind := .adjudicatorAccountability
    overrideKind := .accountabilityCheck
  }
  contentHash := "e79cef5ebce1644f686ec93eaecdc1d8ccbcc4f08333a1dd3b7e348f07d2e674"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Dante, Inferno Canto III (The swirling tumult of the neutrals in darkened air) (gutenberg:8800:inferno_c3_whirlwind_tumult). -/
def inferno_c3_whirlwind_tumult : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:8800:inferno_c3_whirlwind_tumult"
  citation := "Dante, Inferno Canto III (The swirling tumult of the neutrals in darkened air)"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveCommunity, .subordinateRuleToPurpose]
    circumstances := [.agencyVsCoordinationTension]
    rulingKind := .necessityRuleOverride
    overrideKind := .pedagogicalLadder
  }
  contentHash := "f41cda797f62c23196699512b58208c74a3cbaba0a70b48c8afc330baa5f8f5c"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Dante, Inferno Canto XXVI (Ulysses and Diomede encased in the forked tongue of flame) (gutenberg:8800:inferno_c26_ulysses_tongue_of_flame). -/
def inferno_c26_ulysses_tongue_of_flame : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:8800:inferno_c26_ulysses_tongue_of_flame"
  citation := "Dante, Inferno Canto XXVI (Ulysses and Diomede encased in the forked tongue of flame)"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveJustice, .subordinateRuleToPurpose]
    circumstances := [.authorityGradientTrap]
    rulingKind := .adjudicatorAccountability
    overrideKind := .accountabilityCheck
  }
  contentHash := "1563a40e4118c08a8543abf386a6e50e0810f6d10f6b3f9892ace8e3c1ca9f21"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Dante, Inferno Canto XXVI (Ulysses exhorts his crew past the Pillars: 'not form'd to live the life of brutes') (gutenberg:8800:inferno_c26_ulysses_virtue_and_knowledge). -/
def inferno_c26_ulysses_virtue_and_knowledge : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:8800:inferno_c26_ulysses_virtue_and_knowledge"
  citation := "Dante, Inferno Canto XXVI (Ulysses exhorts his crew past the Pillars: 'not form'd to live the life of brutes')"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveJustice, .subordinateRuleToPurpose]
    circumstances := [.agencyVsCoordinationTension]
    rulingKind := .necessityRuleOverride
    overrideKind := .circumstanceOverride
  }
  contentHash := "667e1279062b91bc42937e85379a46c99421d1af368880e99d342447dc46f503"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Dante, Inferno Canto XXXIII (Count Ugolino recounts Archbishop Ruggieri's treacherous betrayal) (gutenberg:8800:inferno_c33_ugolino_betrayal_in_cocytus). -/
def inferno_c33_ugolino_betrayal_in_cocytus : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:8800:inferno_c33_ugolino_betrayal_in_cocytus"
  citation := "Dante, Inferno Canto XXXIII (Count Ugolino recounts Archbishop Ruggieri's treacherous betrayal)"
  projection := {
    theme := .honourAndVengeance
    objectives := [.exitRetaliationCycle, .preserveCommunity]
    circumstances := [.statusAndHonourContest]
    rulingKind := .retaliationExit
    overrideKind := .accountabilityCheck
  }
  contentHash := "4d27ed01393847e7c1f09c9f18610e521812b1e698e5185832ad396118d870e7"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Dante, Inferno Canto XXXIII (Ugolino ends his tale: 'Then fasting got the mastery of grief') (gutenberg:8800:inferno_c33_fasting_mastery_of_grief). -/
def inferno_c33_fasting_mastery_of_grief : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:8800:inferno_c33_fasting_mastery_of_grief"
  citation := "Dante, Inferno Canto XXXIII (Ugolino ends his tale: 'Then fasting got the mastery of grief')"
  projection := {
    theme := .honourAndVengeance
    objectives := [.boundRetaliation, .preserveLife]
    circumstances := [.acuteDangerToLife]
    rulingKind := .proportionalityCeiling
    overrideKind := .proportionalityBound
  }
  contentHash := "446d942737bfbc04abc35764b8fd2ca78f74a69424b38dcc771621d76afcb7c6"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of John Milton, Paradise Lost Book I (Satan: 'Better to reign in Hell than serve in Heaven') (gutenberg:26:paradise_lost_better_to_reign_in_hell). -/
def paradise_lost_better_to_reign_in_hell : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:26:paradise_lost_better_to_reign_in_hell"
  citation := "John Milton, Paradise Lost Book I (Satan: 'Better to reign in Hell than serve in Heaven')"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveJustice, .subordinateRuleToPurpose]
    circumstances := [.agencyVsCoordinationTension]
    rulingKind := .necessityRuleOverride
    overrideKind := .circumstanceOverride
  }
  contentHash := "667e1279062b91bc42937e85379a46c99421d1af368880e99d342447dc46f503"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of John Milton, Paradise Lost Book I (Satan claims 'The mind is its own place') (gutenberg:26:paradise_lost_mind_is_its_own_place). -/
def paradise_lost_mind_is_its_own_place : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:26:paradise_lost_mind_is_its_own_place"
  citation := "John Milton, Paradise Lost Book I (Satan claims 'The mind is its own place')"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveJustice, .subordinateRuleToPurpose]
    circumstances := [.agencyVsCoordinationTension]
    rulingKind := .necessityRuleOverride
    overrideKind := .pedagogicalLadder
  }
  contentHash := "9dd1bdd6d72873bb33687d80ed1eecce260138358a14021b7478be8a87fb4159"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of John Milton, Paradise Lost Book IV (Satan on Mount Niphates: 'Which way I fly is Hell; myself am Hell') (gutenberg:26:paradise_lost_myself_am_hell). -/
def paradise_lost_myself_am_hell : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:26:paradise_lost_myself_am_hell"
  citation := "John Milton, Paradise Lost Book IV (Satan on Mount Niphates: 'Which way I fly is Hell; myself am Hell')"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveJustice, .subordinateRuleToPurpose]
    circumstances := [.agencyVsCoordinationTension]
    rulingKind := .necessityRuleOverride
    overrideKind := .circumstanceOverride
  }
  contentHash := "667e1279062b91bc42937e85379a46c99421d1af368880e99d342447dc46f503"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of John Milton, Paradise Lost Book IV (Satan inverts the objective: 'Evil, be thou my good') (gutenberg:26:paradise_lost_evil_be_thou_my_good). -/
def paradise_lost_evil_be_thou_my_good : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:26:paradise_lost_evil_be_thou_my_good"
  citation := "John Milton, Paradise Lost Book IV (Satan inverts the objective: 'Evil, be thou my good')"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveJustice, .subordinateRuleToPurpose]
    circumstances := [.agencyVsCoordinationTension]
    rulingKind := .adjudicatorAccountability
    overrideKind := .accountabilityCheck
  }
  contentHash := "e79cef5ebce1644f686ec93eaecdc1d8ccbcc4f08333a1dd3b7e348f07d2e674"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of John Milton, Paradise Lost Book III ('Sufficient to have stood, though free to fall') (gutenberg:26:paradise_lost_sufficient_to_have_stood). -/
def paradise_lost_sufficient_to_have_stood : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:26:paradise_lost_sufficient_to_have_stood"
  citation := "John Milton, Paradise Lost Book III ('Sufficient to have stood, though free to fall')"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveJustice, .subordinateRuleToPurpose]
    circumstances := [.agencyVsCoordinationTension]
    rulingKind := .necessityRuleOverride
    overrideKind := .circumstanceOverride
  }
  contentHash := "667e1279062b91bc42937e85379a46c99421d1af368880e99d342447dc46f503"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of John Milton, Paradise Lost Book III ('When will and reason—reason also is choice—useless and vain') (gutenberg:26:paradise_lost_reason_also_is_choice). -/
def paradise_lost_reason_also_is_choice : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:26:paradise_lost_reason_also_is_choice"
  citation := "John Milton, Paradise Lost Book III ('When will and reason—reason also is choice—useless and vain')"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.subordinateRuleToPurpose]
    circumstances := [.pedagogicalCompression]
    rulingKind := .pedagogicalNonAttachment
    overrideKind := .pedagogicalLadder
  }
  contentHash := "20599aeec0fa8416d738ecef6a2164f4f3804374c41df2108c67f5e54debb0fe"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of John Milton, Paradise Lost Book III (Satan disguises himself before Uriel: hypocrisy walks invisible) (gutenberg:26:paradise_lost_hypocrisy_invisible_evil). -/
def paradise_lost_hypocrisy_invisible_evil : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:26:paradise_lost_hypocrisy_invisible_evil"
  citation := "John Milton, Paradise Lost Book III (Satan disguises himself before Uriel: hypocrisy walks invisible)"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveJustice, .subordinateRuleToPurpose]
    circumstances := [.authorityGradientTrap]
    rulingKind := .adjudicatorAccountability
    overrideKind := .accountabilityCheck
  }
  contentHash := "1563a40e4118c08a8543abf386a6e50e0810f6d10f6b3f9892ace8e3c1ca9f21"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Jonathan Swift, Gulliver's Travels I.4 (Eleven thousand persons suffered death over which end of an egg to break) (gutenberg:829:gulliver_big_endians_eleven_thousand). -/
def gulliver_big_endians_eleven_thousand : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:829:gulliver_big_endians_eleven_thousand"
  citation := "Jonathan Swift, Gulliver's Travels I.4 (Eleven thousand persons suffered death over which end of an egg to break)"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveLife, .subordinateRuleToPurpose]
    circumstances := [.ritualVsMercyTension]
    rulingKind := .necessityRuleOverride
    overrideKind := .circumstanceOverride
  }
  contentHash := "331654437227eeece5daaa22de9256167b504ab7f34d97aaf8cfa9dbbd04db0b"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Jonathan Swift, Gulliver's Travels I.4 (Six rebellions and loss of life and crown over the egg edict) (gutenberg:829:gulliver_six_rebellions_blefuscu). -/
def gulliver_six_rebellions_blefuscu : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:829:gulliver_six_rebellions_blefuscu"
  citation := "Jonathan Swift, Gulliver's Travels I.4 (Six rebellions and loss of life and crown over the egg edict)"
  projection := {
    theme := .honourAndVengeance
    objectives := [.exitRetaliationCycle, .preserveCommunity]
    circumstances := [.statusAndHonourContest]
    rulingKind := .retaliationExit
    overrideKind := .circumstanceOverride
  }
  contentHash := "396fe935ec0df477a8f0d683fcb618872b29ffed4442dc109ca02424b08d3d6d"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Jonathan Swift, Gulliver's Travels I.4 (The Blundecral ch. 54: 'all true believers break their eggs at the convenient end') (gutenberg:829:gulliver_blundecral_convenient_end). -/
def gulliver_blundecral_convenient_end : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:829:gulliver_blundecral_convenient_end"
  citation := "Jonathan Swift, Gulliver's Travels I.4 (The Blundecral ch. 54: 'all true believers break their eggs at the convenient end')"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveJustice, .subordinateRuleToPurpose]
    circumstances := [.agencyVsCoordinationTension]
    rulingKind := .necessityRuleOverride
    overrideKind := .circumstanceOverride
  }
  contentHash := "667e1279062b91bc42937e85379a46c99421d1af368880e99d342447dc46f503"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Jonathan Swift, Gulliver's Travels I.4 (Books of the Big-Endians forbidden and party barred from office) (gutenberg:829:gulliver_big_endian_books_forbidden). -/
def gulliver_big_endian_books_forbidden : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:829:gulliver_big_endian_books_forbidden"
  citation := "Jonathan Swift, Gulliver's Travels I.4 (Books of the Big-Endians forbidden and party barred from office)"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveJustice, .subordinateRuleToPurpose]
    circumstances := [.authorityGradientTrap]
    rulingKind := .adjudicatorAccountability
    overrideKind := .accountabilityCheck
  }
  contentHash := "1563a40e4118c08a8543abf386a6e50e0810f6d10f6b3f9892ace8e3c1ca9f21"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Jonathan Swift, Gulliver's Travels I.4 (Tramecksan and Slamecksan divided by high and low shoe heels) (gutenberg:829:gulliver_tramecksan_slamecksan_heels). -/
def gulliver_tramecksan_slamecksan_heels : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:829:gulliver_tramecksan_slamecksan_heels"
  citation := "Jonathan Swift, Gulliver's Travels I.4 (Tramecksan and Slamecksan divided by high and low shoe heels)"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveCommunity, .subordinateRuleToPurpose]
    circumstances := [.ritualVsMercyTension]
    rulingKind := .pedagogicalNonAttachment
    overrideKind := .pedagogicalLadder
  }
  contentHash := "76a6e56102070b4f88b18e5a60d6c3969f249ad2a3b36d70ffbc5b8624faee27"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Jonathan Swift, Gulliver's Travels I.5 (Gulliver refuses the Emperor's command to enslave free Blefuscu) (gutenberg:829:gulliver_refuses_enslave_blefuscu). -/
def gulliver_refuses_enslave_blefuscu : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:829:gulliver_refuses_enslave_blefuscu"
  citation := "Jonathan Swift, Gulliver's Travels I.5 (Gulliver refuses the Emperor's command to enslave free Blefuscu)"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveJustice, .subordinateRuleToPurpose]
    circumstances := [.agencyVsCoordinationTension]
    rulingKind := .adjudicatorAccountability
    overrideKind := .accountabilityCheck
  }
  contentHash := "e79cef5ebce1644f686ec93eaecdc1d8ccbcc4f08333a1dd3b7e348f07d2e674"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Jonathan Swift, Gulliver's Travels I.7 (Lilliputian council drafts secret articles of treason against Gulliver) (gutenberg:829:gulliver_lilliput_secret_impeachment). -/
def gulliver_lilliput_secret_impeachment : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:829:gulliver_lilliput_secret_impeachment"
  citation := "Jonathan Swift, Gulliver's Travels I.7 (Lilliputian council drafts secret articles of treason against Gulliver)"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveJustice, .subordinateRuleToPurpose]
    circumstances := [.authorityGradientTrap]
    rulingKind := .adjudicatorAccountability
    overrideKind := .accountabilityCheck
  }
  contentHash := "1563a40e4118c08a8543abf386a6e50e0810f6d10f6b3f9892ace8e3c1ca9f21"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Charles Dickens, Bleak House Ch. 1 ('Jarndyce and Jarndyce drones on' until no man alive knows what it means) (gutenberg:1023:bleak_house_jarndyce_drones_on). -/
def bleak_house_jarndyce_drones_on : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:1023:bleak_house_jarndyce_drones_on"
  citation := "Charles Dickens, Bleak House Ch. 1 ('Jarndyce and Jarndyce drones on' until no man alive knows what it means)"
  projection := {
    theme := .debtAndRelease
    objectives := [.preventPermanentBondage, .restoreLivelihood]
    circumstances := [.periodicDebtAccumulation]
    rulingKind := .periodicDebtReset
    overrideKind := .periodicReset
  }
  contentHash := "d1b015efd5ca71f100ecd3f0a41db51ee014179f434405792712e306f0a48abe"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Charles Dickens, Bleak House Ch. 1 ('Suffer any wrong that can be done you rather than come here!') (gutenberg:1023:bleak_house_suffer_any_wrong). -/
def bleak_house_suffer_any_wrong : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:1023:bleak_house_suffer_any_wrong"
  citation := "Charles Dickens, Bleak House Ch. 1 ('Suffer any wrong that can be done you rather than come here!')"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveJustice, .subordinateRuleToPurpose]
    circumstances := [.agencyVsCoordinationTension]
    rulingKind := .necessityRuleOverride
    overrideKind := .circumstanceOverride
  }
  contentHash := "667e1279062b91bc42937e85379a46c99421d1af368880e99d342447dc46f503"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Charles Dickens, Bleak House Preface (Friendly suit with seventy thousand pounds in costs and no end in sight) (gutenberg:1023:bleak_house_seventy_thousand_costs). -/
def bleak_house_seventy_thousand_costs : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:1023:bleak_house_seventy_thousand_costs"
  citation := "Charles Dickens, Bleak House Preface (Friendly suit with seventy thousand pounds in costs and no end in sight)"
  projection := {
    theme := .debtAndRelease
    objectives := [.preventPermanentBondage, .restoreLivelihood]
    circumstances := [.periodicDebtAccumulation]
    rulingKind := .periodicDebtReset
    overrideKind := .periodicReset
  }
  contentHash := "d1b015efd5ca71f100ecd3f0a41db51ee014179f434405792712e306f0a48abe"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Charles Dickens, Bleak House Ch. 39 ('The one great principle of the English law is to make business for itself') (gutenberg:1023:bleak_house_make_business_for_itself). -/
def bleak_house_make_business_for_itself : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:1023:bleak_house_make_business_for_itself"
  citation := "Charles Dickens, Bleak House Ch. 39 ('The one great principle of the English law is to make business for itself')"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveJustice, .subordinateRuleToPurpose]
    circumstances := [.authorityGradientTrap]
    rulingKind := .adjudicatorAccountability
    overrideKind := .accountabilityCheck
  }
  contentHash := "1563a40e4118c08a8543abf386a6e50e0810f6d10f6b3f9892ace8e3c1ca9f21"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Charles Dickens, Bleak House Ch. 65 ('the whole estate is found to have been absorbed in costs') (gutenberg:1023:bleak_house_whole_estate_absorbed_in_costs). -/
def bleak_house_whole_estate_absorbed_in_costs : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:1023:bleak_house_whole_estate_absorbed_in_costs"
  citation := "Charles Dickens, Bleak House Ch. 65 ('the whole estate is found to have been absorbed in costs')"
  projection := {
    theme := .debtAndRelease
    objectives := [.preventPermanentBondage, .restoreLivelihood]
    circumstances := [.periodicDebtAccumulation]
    rulingKind := .periodicDebtReset
    overrideKind := .periodicReset
  }
  contentHash := "d1b015efd5ca71f100ecd3f0a41db51ee014179f434405792712e306f0a48abe"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Charles Dickens, Bleak House Ch. 37 (Richard Carstone pinned to 'spinning along with that old suit') (gutenberg:1023:bleak_house_richard_carstone_consumed). -/
def bleak_house_richard_carstone_consumed : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:1023:bleak_house_richard_carstone_consumed"
  citation := "Charles Dickens, Bleak House Ch. 37 (Richard Carstone pinned to 'spinning along with that old suit')"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveLivelihood, .subordinateRuleToPurpose]
    circumstances := [.agencyVsCoordinationTension]
    rulingKind := .necessityRuleOverride
    overrideKind := .accountabilityCheck
  }
  contentHash := "cb28629bc80fdb976093d09e4d1b12847818c498cc8a6e23f4d451a75c814759"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Charles Dickens, Bleak House Ch. 15 (Gridley protests: 'The system! I am told it's the system') (gutenberg:1023:bleak_house_gridley_system_deniability). -/
def bleak_house_gridley_system_deniability : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:1023:bleak_house_gridley_system_deniability"
  citation := "Charles Dickens, Bleak House Ch. 15 (Gridley protests: 'The system! I am told it's the system')"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveJustice, .subordinateRuleToPurpose]
    circumstances := [.authorityGradientTrap]
    rulingKind := .adjudicatorAccountability
    overrideKind := .accountabilityCheck
  }
  contentHash := "1563a40e4118c08a8543abf386a6e50e0810f6d10f6b3f9892ace8e3c1ca9f21"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Leo Tolstoy, The Death of Ivan Ilyich Ch. II ('Ivan Ilych's life had been most simple and most ordinary and therefore most terrible') (wikisource:ivan_ilyich:ivan_ilyich_most_simple_most_terrible). -/
def ivan_ilyich_most_simple_most_terrible : PassageProjection where
  tradition := .literature
  sourceId := "wikisource:ivan_ilyich:ivan_ilyich_most_simple_most_terrible"
  citation := "Leo Tolstoy, The Death of Ivan Ilyich Ch. II ('Ivan Ilych's life had been most simple and most ordinary and therefore most terrible')"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveJustice, .subordinateRuleToPurpose]
    circumstances := [.agencyVsCoordinationTension]
    rulingKind := .necessityRuleOverride
    overrideKind := .circumstanceOverride
  }
  contentHash := "667e1279062b91bc42937e85379a46c99421d1af368880e99d342447dc46f503"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Leo Tolstoy, The Death of Ivan Ilyich Ch. II (Ivan Ilyich separates official decorum from private life as comme il faut) (wikisource:ivan_ilyich:ivan_ilyich_comme_il_faut_decorum). -/
def ivan_ilyich_comme_il_faut_decorum : PassageProjection where
  tradition := .literature
  sourceId := "wikisource:ivan_ilyich:ivan_ilyich_comme_il_faut_decorum"
  citation := "Leo Tolstoy, The Death of Ivan Ilyich Ch. II (Ivan Ilyich separates official decorum from private life as comme il faut)"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.subordinateRuleToPurpose]
    circumstances := [.ritualVsMercyTension]
    rulingKind := .pedagogicalNonAttachment
    overrideKind := .pedagogicalLadder
  }
  contentHash := "b234e8f9214751e25e56ccb9ea25dec3483f52e0e9f80d0e56e414f4dc0c0e72"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Leo Tolstoy, The Death of Ivan Ilyich Ch. IV (The doctor treats life and death as a readout contest between floating kidney and appendicitis) (wikisource:ivan_ilyich:ivan_ilyich_floating_kidney_readout). -/
def ivan_ilyich_floating_kidney_readout : PassageProjection where
  tradition := .literature
  sourceId := "wikisource:ivan_ilyich:ivan_ilyich_floating_kidney_readout"
  citation := "Leo Tolstoy, The Death of Ivan Ilyich Ch. IV (The doctor treats life and death as a readout contest between floating kidney and appendicitis)"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveLife, .subordinateRuleToPurpose]
    circumstances := [.acuteDangerToLife]
    rulingKind := .necessityRuleOverride
    overrideKind := .circumstanceOverride
  }
  contentHash := "befdd39077ca956debef4c8008558699fee90925edef7649d91f5285466d9c91"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Leo Tolstoy, The Death of Ivan Ilyich Ch. VII ('What tormented Ivan Ilych most was the deception, the lie') (wikisource:ivan_ilyich:ivan_ilyich_tormented_by_the_lie). -/
def ivan_ilyich_tormented_by_the_lie : PassageProjection where
  tradition := .literature
  sourceId := "wikisource:ivan_ilyich:ivan_ilyich_tormented_by_the_lie"
  citation := "Leo Tolstoy, The Death of Ivan Ilyich Ch. VII ('What tormented Ivan Ilych most was the deception, the lie')"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveJustice, .subordinateRuleToPurpose]
    circumstances := [.authorityGradientTrap]
    rulingKind := .adjudicatorAccountability
    overrideKind := .accountabilityCheck
  }
  contentHash := "1563a40e4118c08a8543abf386a6e50e0810f6d10f6b3f9892ace8e3c1ca9f21"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Leo Tolstoy, The Death of Ivan Ilyich Ch. VII ('Gerasim alone did not lie; he alone understood the facts') (wikisource:ivan_ilyich:ivan_ilyich_gerasim_alone_did_not_lie). -/
def ivan_ilyich_gerasim_alone_did_not_lie : PassageProjection where
  tradition := .literature
  sourceId := "wikisource:ivan_ilyich:ivan_ilyich_gerasim_alone_did_not_lie"
  citation := "Leo Tolstoy, The Death of Ivan Ilyich Ch. VII ('Gerasim alone did not lie; he alone understood the facts')"
  projection := {
    theme := .careForTheWeak
    objectives := [.preserveLife, .protectVulnerable]
    circumstances := [.acuteIllnessOrTravel]
    rulingKind := .vulnerableSupportDuty
    overrideKind := .circumstanceOverride
  }
  contentHash := "f294c446490b3ba7f7264b0e10df6e95a15a7f1f5dff2f7535e026b4ae7449dc"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Leo Tolstoy, The Death of Ivan Ilyich Ch. IX ('What if my whole life has been wrong?') (wikisource:ivan_ilyich:ivan_ilyich_whole_life_been_wrong). -/
def ivan_ilyich_whole_life_been_wrong : PassageProjection where
  tradition := .literature
  sourceId := "wikisource:ivan_ilyich:ivan_ilyich_whole_life_been_wrong"
  citation := "Leo Tolstoy, The Death of Ivan Ilyich Ch. IX ('What if my whole life has been wrong?')"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.subordinateRuleToPurpose]
    circumstances := [.pedagogicalCompression]
    rulingKind := .pedagogicalNonAttachment
    overrideKind := .pedagogicalLadder
  }
  contentHash := "20599aeec0fa8416d738ecef6a2164f4f3804374c41df2108c67f5e54debb0fe"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Leo Tolstoy, The Death of Ivan Ilyich Ch. XII ('In place of death there was light') (wikisource:ivan_ilyich:ivan_ilyich_in_place_of_death_light). -/
def ivan_ilyich_in_place_of_death_light : PassageProjection where
  tradition := .literature
  sourceId := "wikisource:ivan_ilyich:ivan_ilyich_in_place_of_death_light"
  citation := "Leo Tolstoy, The Death of Ivan Ilyich Ch. XII ('In place of death there was light')"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveCommunity, .subordinateRuleToPurpose]
    circumstances := [.acuteDangerToLife]
    rulingKind := .necessityRuleOverride
    overrideKind := .circumstanceOverride
  }
  contentHash := "aa0752fb70f9344370720f5f7a4035b9b3c02751ca4aae98a29e0148096c5f80"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Joseph Conrad, Heart of Darkness Part I ('What redeems it is the idea only') (gutenberg:219:heart_of_darkness_redeems_it_idea). -/
def heart_of_darkness_redeems_it_idea : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:219:heart_of_darkness_redeems_it_idea"
  citation := "Joseph Conrad, Heart of Darkness Part I ('What redeems it is the idea only')"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveJustice, .subordinateRuleToPurpose]
    circumstances := [.authorityGradientTrap]
    rulingKind := .pedagogicalNonAttachment
    overrideKind := .pedagogicalLadder
  }
  contentHash := "e30ea0763c0c3ba77cc76b69fc7daf813b7ed3fc5ffb988a33cab9c923006e99"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Joseph Conrad, Heart of Darkness Part II ('Restraint! What possible restraint?') (gutenberg:219:heart_of_darkness_restraint_question). -/
def heart_of_darkness_restraint_question : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:219:heart_of_darkness_restraint_question"
  citation := "Joseph Conrad, Heart of Darkness Part II ('Restraint! What possible restraint?')"
  projection := {
    theme := .honourAndVengeance
    objectives := [.boundRetaliation, .preserveCommunity]
    circumstances := [.statusAndHonourContest]
    rulingKind := .retaliationExit
    overrideKind := .accountabilityCheck
  }
  contentHash := "aff216b495d536f5173d91f67663cd58fc34b9bfea90cc58ad770780e35ea8de"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Joseph Conrad, Heart of Darkness Part II ('All Europe contributed to the making of Kurtz') (gutenberg:219:heart_of_darkness_all_europe_kurtz). -/
def heart_of_darkness_all_europe_kurtz : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:219:heart_of_darkness_all_europe_kurtz"
  citation := "Joseph Conrad, Heart of Darkness Part II ('All Europe contributed to the making of Kurtz')"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveJustice, .subordinateRuleToPurpose]
    circumstances := [.agencyVsCoordinationTension]
    rulingKind := .adjudicatorAccountability
    overrideKind := .accountabilityCheck
  }
  contentHash := "e79cef5ebce1644f686ec93eaecdc1d8ccbcc4f08333a1dd3b7e348f07d2e674"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Joseph Conrad, Heart of Darkness Part II (Kurtz's postscriptum: 'Exterminate all the brutes!') (gutenberg:219:heart_of_darkness_exterminate_brutes). -/
def heart_of_darkness_exterminate_brutes : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:219:heart_of_darkness_exterminate_brutes"
  citation := "Joseph Conrad, Heart of Darkness Part II (Kurtz's postscriptum: 'Exterminate all the brutes!')"
  projection := {
    theme := .honourAndVengeance
    objectives := [.boundRetaliation, .preserveLife]
    circumstances := [.acuteDangerToLife]
    rulingKind := .proportionalityCeiling
    overrideKind := .accountabilityCheck
  }
  contentHash := "7416feb790338f8da93bca021a121bfe160c75e773c7b27f1f1eea4ffd08fa63"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Joseph Conrad, Heart of Darkness Part III (Kurtz 'was hollow at the core') (gutenberg:219:heart_of_darkness_hollow_at_core). -/
def heart_of_darkness_hollow_at_core : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:219:heart_of_darkness_hollow_at_core"
  citation := "Joseph Conrad, Heart of Darkness Part III (Kurtz 'was hollow at the core')"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveJustice, .subordinateRuleToPurpose]
    circumstances := [.agencyVsCoordinationTension]
    rulingKind := .necessityRuleOverride
    overrideKind := .circumstanceOverride
  }
  contentHash := "667e1279062b91bc42937e85379a46c99421d1af368880e99d342447dc46f503"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Joseph Conrad, Heart of Darkness Part III ('He had kicked himself loose of the earth') (gutenberg:219:heart_of_darkness_kicked_loose_earth). -/
def heart_of_darkness_kicked_loose_earth : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:219:heart_of_darkness_kicked_loose_earth"
  citation := "Joseph Conrad, Heart of Darkness Part III ('He had kicked himself loose of the earth')"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveJustice, .subordinateRuleToPurpose]
    circumstances := [.agencyVsCoordinationTension]
    rulingKind := .necessityRuleOverride
    overrideKind := .circumstanceOverride
  }
  contentHash := "667e1279062b91bc42937e85379a46c99421d1af368880e99d342447dc46f503"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Joseph Conrad, Heart of Darkness Part III (Kurtz's dying verdict: 'The horror! The horror!') (gutenberg:219:heart_of_darkness_the_horror). -/
def heart_of_darkness_the_horror : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:219:heart_of_darkness_the_horror"
  citation := "Joseph Conrad, Heart of Darkness Part III (Kurtz's dying verdict: 'The horror! The horror!')"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveJustice, .subordinateRuleToPurpose]
    circumstances := [.agencyVsCoordinationTension]
    rulingKind := .adjudicatorAccountability
    overrideKind := .accountabilityCheck
  }
  contentHash := "e79cef5ebce1644f686ec93eaecdc1d8ccbcc4f08333a1dd3b7e348f07d2e674"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Mary Shelley, Frankenstein Ch. 4 (Victor warns Walton how dangerous unchecked ambition is) (gutenberg:84:frankenstein_dangerous_knowledge). -/
def frankenstein_dangerous_knowledge : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:84:frankenstein_dangerous_knowledge"
  citation := "Mary Shelley, Frankenstein Ch. 4 (Victor warns Walton how dangerous unchecked ambition is)"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveLife, .subordinateRuleToPurpose]
    circumstances := [.agencyVsCoordinationTension]
    rulingKind := .adjudicatorAccountability
    overrideKind := .accountabilityCheck
  }
  contentHash := "bf7f0b2fd5a543b37539c5dde454963f96fad2275f12a56dca9624479ba38364"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Mary Shelley, Frankenstein Ch. 10 ('Remember that I am thy creature; I ought to be thy Adam') (gutenberg:84:frankenstein_remember_thy_creature). -/
def frankenstein_remember_thy_creature : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:84:frankenstein_remember_thy_creature"
  citation := "Mary Shelley, Frankenstein Ch. 10 ('Remember that I am thy creature; I ought to be thy Adam')"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveJustice, .subordinateRuleToPurpose]
    circumstances := [.agencyVsCoordinationTension]
    rulingKind := .adjudicatorAccountability
    overrideKind := .accountabilityCheck
  }
  contentHash := "e79cef5ebce1644f686ec93eaecdc1d8ccbcc4f08333a1dd3b7e348f07d2e674"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Mary Shelley, Frankenstein Ch. 10 ('Do your duty towards me, and I will do mine towards you') (gutenberg:84:frankenstein_do_your_duty_towards_me). -/
def frankenstein_do_your_duty_towards_me : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:84:frankenstein_do_your_duty_towards_me"
  citation := "Mary Shelley, Frankenstein Ch. 10 ('Do your duty towards me, and I will do mine towards you')"
  projection := {
    theme := .careForTheWeak
    objectives := [.preserveCommunity, .protectVulnerable]
    circumstances := [.strangerInPolity]
    rulingKind := .strangerEqualStanding
    overrideKind := .universalInclusion
  }
  contentHash := "ec12ada48190ab9a03e815a0eb753796dc1dacb2dda905f4340c5fa6c16292d2"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Mary Shelley, Frankenstein Ch. 10 ('I was benevolent and good; misery made me a fiend') (gutenberg:84:frankenstein_benevolent_made_fiend). -/
def frankenstein_benevolent_made_fiend : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:84:frankenstein_benevolent_made_fiend"
  citation := "Mary Shelley, Frankenstein Ch. 10 ('I was benevolent and good; misery made me a fiend')"
  projection := {
    theme := .theStranger
    objectives := [.preserveCommunity, .protectVulnerable]
    circumstances := [.strangerInPolity]
    rulingKind := .strangerHospitalityDuty
    overrideKind := .universalInclusion
  }
  contentHash := "bfdaf74bb9fd2f0d6539f91c025114804f0f7da6927fdb6fa862442e63ea5c36"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Mary Shelley, Frankenstein Ch. 17 ('I am malicious because I am miserable. Am I not shunned and hated by all mankind?') (gutenberg:84:frankenstein_malicious_because_miserable). -/
def frankenstein_malicious_because_miserable : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:84:frankenstein_malicious_because_miserable"
  citation := "Mary Shelley, Frankenstein Ch. 17 ('I am malicious because I am miserable. Am I not shunned and hated by all mankind?')"
  projection := {
    theme := .theStranger
    objectives := [.preserveCommunity, .protectVulnerable]
    circumstances := [.strangerInPolity]
    rulingKind := .strangerEqualStanding
    overrideKind := .universalInclusion
  }
  contentHash := "7919b13629e222fc16ca94df31f731038b05d57d53c308fd9f0d0633911a473a"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Mary Shelley, Frankenstein Ch. 20 (Victor tears to pieces the unfinished female companion) (gutenberg:84:frankenstein_destroys_second_creature). -/
def frankenstein_destroys_second_creature : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:84:frankenstein_destroys_second_creature"
  citation := "Mary Shelley, Frankenstein Ch. 20 (Victor tears to pieces the unfinished female companion)"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveCommunity, .preserveLife]
    circumstances := [.acuteDangerToLife]
    rulingKind := .adjudicatorAccountability
    overrideKind := .accountabilityCheck
  }
  contentHash := "307a874f754e27eef07a1e27d7df353b9b661673f31b8e381827bea13cf4cd62"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Mary Shelley, Frankenstein Ch. 5 (Victor flees his workshop at the moment of animation) (gutenberg:84:frankenstein_creator_flight_secrecy). -/
def frankenstein_creator_flight_secrecy : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:84:frankenstein_creator_flight_secrecy"
  citation := "Mary Shelley, Frankenstein Ch. 5 (Victor flees his workshop at the moment of animation)"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveJustice, .subordinateRuleToPurpose]
    circumstances := [.agencyVsCoordinationTension]
    rulingKind := .adjudicatorAccountability
    overrideKind := .accountabilityCheck
  }
  contentHash := "e79cef5ebce1644f686ec93eaecdc1d8ccbcc4f08333a1dd3b7e348f07d2e674"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Bhagavad Gita II.9 (Arjuna lays down his bow on Kurukshetra: 'I will not fight!') (gutenberg:2388:gita_arjuna_will_not_fight). -/
def gita_arjuna_will_not_fight : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:2388:gita_arjuna_will_not_fight"
  citation := "Bhagavad Gita II.9 (Arjuna lays down his bow on Kurukshetra: 'I will not fight!')"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveLife, .subordinateRuleToPurpose]
    circumstances := [.acuteDangerToLife]
    rulingKind := .necessityRuleOverride
    overrideKind := .circumstanceOverride
  }
  contentHash := "befdd39077ca956debef4c8008558699fee90925edef7649d91f5285466d9c91"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Bhagavad Gita II.46 (Text drawn from Holy Writ likened to a tank beside an all-surrounding flood) (gutenberg:2388:gita_tank_of_holy_writ). -/
def gita_tank_of_holy_writ : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:2388:gita_tank_of_holy_writ"
  citation := "Bhagavad Gita II.46 (Text drawn from Holy Writ likened to a tank beside an all-surrounding flood)"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.subordinateRuleToPurpose]
    circumstances := [.pedagogicalCompression]
    rulingKind := .pedagogicalNonAttachment
    overrideKind := .pedagogicalLadder
  }
  contentHash := "20599aeec0fa8416d738ecef6a2164f4f3804374c41df2108c67f5e54debb0fe"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Bhagavad Gita II.47-48 ('Let right deeds be thy motive, not the fruit which comes from them... equability is Yog') (gutenberg:2388:gita_nishkama_karma_equability). -/
def gita_nishkama_karma_equability : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:2388:gita_nishkama_karma_equability"
  citation := "Bhagavad Gita II.47-48 ('Let right deeds be thy motive, not the fruit which comes from them... equability is Yog')"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveJustice, .subordinateRuleToPurpose]
    circumstances := [.agencyVsCoordinationTension]
    rulingKind := .necessityRuleOverride
    overrideKind := .circumstanceOverride
  }
  contentHash := "667e1279062b91bc42937e85379a46c99421d1af368880e99d342447dc46f503"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Bhagavad Gita IV.16-18 (Action, inaction, and undoing: 'thorny and dark the path is') (gutenberg:2388:gita_action_and_inaction). -/
def gita_action_and_inaction : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:2388:gita_action_and_inaction"
  citation := "Bhagavad Gita IV.16-18 (Action, inaction, and undoing: 'thorny and dark the path is')"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.subordinateRuleToPurpose]
    circumstances := [.pedagogicalCompression]
    rulingKind := .pedagogicalNonAttachment
    overrideKind := .pedagogicalLadder
  }
  contentHash := "20599aeec0fa8416d738ecef6a2164f4f3804374c41df2108c67f5e54debb0fe"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Bhagavad Gita XVIII.47 ('Better thine own work is, though done with fault, than doing others' work') (gutenberg:2388:gita_svadharma_better_own_work). -/
def gita_svadharma_better_own_work : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:2388:gita_svadharma_better_own_work"
  citation := "Bhagavad Gita XVIII.47 ('Better thine own work is, though done with fault, than doing others' work')"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveCommunity, .subordinateRuleToPurpose]
    circumstances := [.agencyVsCoordinationTension]
    rulingKind := .necessityRuleOverride
    overrideKind := .circumstanceOverride
  }
  contentHash := "049ac16946479931c25f245af59c7f6c9df2dda5d870730c9945e200d8a4ecaa"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Bhagavad Gita XVIII.63 ('Meditate! And—as thou wilt—then act!') (gutenberg:2388:gita_meditate_and_as_thou_wilt_act). -/
def gita_meditate_and_as_thou_wilt_act : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:2388:gita_meditate_and_as_thou_wilt_act"
  citation := "Bhagavad Gita XVIII.63 ('Meditate! And—as thou wilt—then act!')"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveJustice, .subordinateRuleToPurpose]
    circumstances := [.authorityGradientTrap]
    rulingKind := .adjudicatorAccountability
    overrideKind := .accountabilityCheck
  }
  contentHash := "1563a40e4118c08a8543abf386a6e50e0810f6d10f6b3f9892ace8e3c1ca9f21"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Bhagavad Gita XVIII.66 ('And let go those—rites and writ duties! Fly to Me alone!') (gutenberg:2388:gita_let_go_rites_and_writ_duties). -/
def gita_let_go_rites_and_writ_duties : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:2388:gita_let_go_rites_and_writ_duties"
  citation := "Bhagavad Gita XVIII.66 ('And let go those—rites and writ duties! Fly to Me alone!')"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.subordinateRuleToPurpose]
    circumstances := [.pedagogicalCompression]
    rulingKind := .pedagogicalNonAttachment
    overrideKind := .pedagogicalLadder
  }
  contentHash := "20599aeec0fa8416d738ecef6a2164f4f3804374c41df2108c67f5e54debb0fe"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Analects II.3 (gutenberg:3330:analects_2_3). -/
def confucian_analects_2_3 : PassageProjection where
  tradition := .confucian
  sourceId := "gutenberg:3330:analects_2_3"
  citation := "Analects II.3"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveCommunity, .subordinateRuleToPurpose]
    circumstances := [.pedagogicalCompression, .ritualVsMercyTension]
    rulingKind := .pedagogicalNonAttachment
    overrideKind := .pedagogicalLadder
  }
  contentHash := "dbf6051a53b4b49e92a374cbb0447cf4126a0aff566190098b520071560eac30"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Analects III.3 (gutenberg:3330:analects_3_3). -/
def confucian_analects_3_3 : PassageProjection where
  tradition := .confucian
  sourceId := "gutenberg:3330:analects_3_3"
  citation := "Analects III.3"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveCommunity, .subordinateRuleToPurpose]
    circumstances := [.ritualVsMercyTension]
    rulingKind := .pedagogicalNonAttachment
    overrideKind := .pedagogicalLadder
  }
  contentHash := "76a6e56102070b4f88b18e5a60d6c3969f249ad2a3b36d70ffbc5b8624faee27"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Analects III.4 (gutenberg:3330:analects_3_4). -/
def confucian_analects_3_4 : PassageProjection where
  tradition := .confucian
  sourceId := "gutenberg:3330:analects_3_4"
  citation := "Analects III.4"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.subordinateRuleToPurpose]
    circumstances := [.ritualVsMercyTension]
    rulingKind := .necessityRuleOverride
    overrideKind := .pedagogicalLadder
  }
  contentHash := "4d4cdfe54c181befe53074a60eee95264d78866257c35e62431730112d572c5a"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Analects IV.10 (gutenberg:3330:analects_4_10). -/
def confucian_analects_4_10 : PassageProjection where
  tradition := .confucian
  sourceId := "gutenberg:3330:analects_4_10"
  citation := "Analects IV.10"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveJustice, .subordinateRuleToPurpose]
    circumstances := [.pedagogicalCompression]
    rulingKind := .pedagogicalNonAttachment
    overrideKind := .pedagogicalLadder
  }
  contentHash := "040c7137aed0dada8ae19e0c58be5e69f493750c89778c41c1eb66888da5e721"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Analects IX.3 (gutenberg:3330:analects_9_3). -/
def confucian_analects_9_3 : PassageProjection where
  tradition := .confucian
  sourceId := "gutenberg:3330:analects_9_3"
  citation := "Analects IX.3"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveCommunity, .subordinateRuleToPurpose]
    circumstances := [.ritualVsMercyTension]
    rulingKind := .necessityRuleOverride
    overrideKind := .circumstanceOverride
  }
  contentHash := "4e61c647c83e5928d28c632184c1ae74c1227491595f2474af4bcd01d40cece3"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Analects XII.2 (gutenberg:3330:analects_12_2). -/
def confucian_analects_12_2 : PassageProjection where
  tradition := .confucian
  sourceId := "gutenberg:3330:analects_12_2"
  citation := "Analects XII.2"
  projection := {
    theme := .careForTheWeak
    objectives := [.preserveCommunity, .protectVulnerable]
    circumstances := [.householdAndLabourDependency]
    rulingKind := .vulnerableSupportDuty
    overrideKind := .universalInclusion
  }
  contentHash := "f09a5b64d850f7e88882c010e16548a3dc68546346e59eec4001f6a87b2b7d94"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Analects XII.5 (gutenberg:3330:analects_12_5). -/
def confucian_analects_12_5 : PassageProjection where
  tradition := .confucian
  sourceId := "gutenberg:3330:analects_12_5"
  citation := "Analects XII.5"
  projection := {
    theme := .theStranger
    objectives := [.preserveCommunity, .universalHospitality]
    circumstances := [.strangerInPolity]
    rulingKind := .strangerEqualStanding
    overrideKind := .universalInclusion
  }
  contentHash := "7ce89dadfe4d0e5f56b494b6f822e49013d1ee131f44b1e24fc2cf6733f5e938"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Analects XII.7 (gutenberg:3330:analects_12_7). -/
def confucian_analects_12_7 : PassageProjection where
  tradition := .confucian
  sourceId := "gutenberg:3330:analects_12_7"
  citation := "Analects XII.7"
  projection := {
    theme := .overrideInDistress
    objectives := [.preserveCommunity, .preserveJustice]
    circumstances := [.authorityGradientTrap]
    rulingKind := .adjudicatorAccountability
    overrideKind := .accountabilityCheck
  }
  contentHash := "00fc5cd4b7c27206f164dc7d8bf719ff1eead5d026466eefd950a5ca941a904d"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Analects XII.9 (gutenberg:3330:analects_12_9). -/
def confucian_analects_12_9 : PassageProjection where
  tradition := .confucian
  sourceId := "gutenberg:3330:analects_12_9"
  citation := "Analects XII.9"
  projection := {
    theme := .debtAndRelease
    objectives := [.preserveLivelihood, .protectVulnerable]
    circumstances := [.cropFailureOrHardship]
    rulingKind := .hardshipDebtRelief
    overrideKind := .circumstanceOverride
  }
  contentHash := "a3c04f56e5fa6c0f2cdd849488832461ff254546818ec4a81ac78c5134237cc3"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Analects XII.11 (gutenberg:3330:analects_12_11). -/
def confucian_analects_12_11 : PassageProjection where
  tradition := .confucian
  sourceId := "gutenberg:3330:analects_12_11"
  citation := "Analects XII.11"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveJustice, .subordinateRuleToPurpose]
    circumstances := [.authorityGradientTrap]
    rulingKind := .adjudicatorAccountability
    overrideKind := .accountabilityCheck
  }
  contentHash := "1563a40e4118c08a8543abf386a6e50e0810f6d10f6b3f9892ace8e3c1ca9f21"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Analects XIII.3 (gutenberg:3330:analects_13_3). -/
def confucian_analects_13_3 : PassageProjection where
  tradition := .confucian
  sourceId := "gutenberg:3330:analects_13_3"
  citation := "Analects XIII.3"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveJustice, .subordinateRuleToPurpose]
    circumstances := [.pedagogicalCompression]
    rulingKind := .adjudicatorAccountability
    overrideKind := .accountabilityCheck
  }
  contentHash := "47fa00791437314bde26d3703deaaf10328974c21daba4ed628b830757684d39"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Analects XIII.16 (gutenberg:3330:analects_13_16). -/
def confucian_analects_13_16 : PassageProjection where
  tradition := .confucian
  sourceId := "gutenberg:3330:analects_13_16"
  citation := "Analects XIII.16"
  projection := {
    theme := .theStranger
    objectives := [.preserveCommunity, .universalHospitality]
    circumstances := [.strangerInPolity]
    rulingKind := .strangerHospitalityDuty
    overrideKind := .universalInclusion
  }
  contentHash := "f1cb6163ad1f0e47195d59d43fdaae4e15d6968c0c08f8b9ca51b4570ab5efa4"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Analects XIII.18 (gutenberg:3330:analects_13_18). -/
def confucian_analects_13_18 : PassageProjection where
  tradition := .confucian
  sourceId := "gutenberg:3330:analects_13_18"
  citation := "Analects XIII.18"
  projection := {
    theme := .overrideInDistress
    objectives := [.preserveCommunity, .subordinateRuleToPurpose]
    circumstances := [.agencyVsCoordinationTension]
    rulingKind := .necessityRuleOverride
    overrideKind := .circumstanceOverride
  }
  contentHash := "50f22b2b78266bf4271f275572b27026b11b136ce2607b629983e8ff6af6d3f5"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Analects XIV.36 (gutenberg:3330:analects_14_36). -/
def confucian_analects_14_36 : PassageProjection where
  tradition := .confucian
  sourceId := "gutenberg:3330:analects_14_36"
  citation := "Analects XIV.36"
  projection := {
    theme := .honourAndVengeance
    objectives := [.boundRetaliation, .preserveJustice]
    circumstances := [.interpersonalOffence]
    rulingKind := .proportionalityCeiling
    overrideKind := .proportionalityBound
  }
  contentHash := "2f280b006cc19bda591844ee8bb3d833b23571683ad644beac14bcf1326a6c92"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Analects XV.23 (gutenberg:3330:analects_15_23). -/
def confucian_analects_15_23 : PassageProjection where
  tradition := .confucian
  sourceId := "gutenberg:3330:analects_15_23"
  citation := "Analects XV.23"
  projection := {
    theme := .honourAndVengeance
    objectives := [.exitRetaliationCycle, .preserveCommunity]
    circumstances := [.interpersonalOffence]
    rulingKind := .retaliationExit
    overrideKind := .universalInclusion
  }
  contentHash := "f31173983d157930e691fb76d63a6da3d4245b61721eff22ff7cfb3f6c25b805"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Mencius I.A.7 (King Hui of Liang I.7) (sacredtexts:mencius:1A.7). -/
def confucian_mencius_1a_7 : PassageProjection where
  tradition := .confucian
  sourceId := "sacredtexts:mencius:1A.7"
  citation := "Mencius I.A.7 (King Hui of Liang I.7)"
  projection := {
    theme := .debtAndRelease
    objectives := [.preserveLivelihood, .protectVulnerable]
    circumstances := [.debtorHardship]
    rulingKind := .livelihoodPledgeShield
    overrideKind := .circumstanceOverride
  }
  contentHash := "7f9f444457d19c204023f7bef5d5bf87d9317246bbf85b3dec22964424d9349b"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Mencius I.B.5 (King Hui of Liang II.5) (sacredtexts:mencius:1B.5). -/
def confucian_mencius_1b_5 : PassageProjection where
  tradition := .confucian
  sourceId := "sacredtexts:mencius:1B.5"
  citation := "Mencius I.B.5 (King Hui of Liang II.5)"
  projection := {
    theme := .careForTheWeak
    objectives := [.preserveJustice, .protectVulnerable]
    circumstances := [.widowOrOrphanVulnerability]
    rulingKind := .vulnerableSupportDuty
    overrideKind := .universalInclusion
  }
  contentHash := "26a3b278fdb7e4786c7cce130ec53f9cdd630e7466f4ff7aa91bbc6c6c33b4f8"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Mencius I.B.8 (King Hui of Liang II.8) (sacredtexts:mencius:1B.8). -/
def confucian_mencius_1b_8 : PassageProjection where
  tradition := .confucian
  sourceId := "sacredtexts:mencius:1B.8"
  citation := "Mencius I.B.8 (King Hui of Liang II.8)"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveJustice, .subordinateRuleToPurpose]
    circumstances := [.authorityGradientTrap]
    rulingKind := .adjudicatorAccountability
    overrideKind := .accountabilityCheck
  }
  contentHash := "1563a40e4118c08a8543abf386a6e50e0810f6d10f6b3f9892ace8e3c1ca9f21"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Mencius II.A.6 (Gongsun Chou I.6) (sacredtexts:mencius:2A.6). -/
def confucian_mencius_2a_6 : PassageProjection where
  tradition := .confucian
  sourceId := "sacredtexts:mencius:2A.6"
  citation := "Mencius II.A.6 (Gongsun Chou I.6)"
  projection := {
    theme := .careForTheWeak
    objectives := [.preserveLife, .protectVulnerable]
    circumstances := [.acuteDangerToLife]
    rulingKind := .vulnerableSupportDuty
    overrideKind := .universalInclusion
  }
  contentHash := "2fa0b069f1030ec662652ed12c036db81d509362e7eef45b8d2e3317ccfb92e0"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Mencius IV.A.17 (Li Lou I.17) (sacredtexts:mencius:4A.17). -/
def confucian_mencius_4a_17 : PassageProjection where
  tradition := .confucian
  sourceId := "sacredtexts:mencius:4A.17"
  citation := "Mencius IV.A.17 (Li Lou I.17)"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveLife, .subordinateRuleToPurpose]
    circumstances := [.acuteDangerToLife]
    rulingKind := .necessityRuleOverride
    overrideKind := .circumstanceOverride
  }
  contentHash := "befdd39077ca956debef4c8008558699fee90925edef7649d91f5285466d9c91"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Mencius VII.B.14 (Jin Xin II.14) (sacredtexts:mencius:7B.14). -/
def confucian_mencius_7b_14 : PassageProjection where
  tradition := .confucian
  sourceId := "sacredtexts:mencius:7B.14"
  citation := "Mencius VII.B.14 (Jin Xin II.14)"
  projection := {
    theme := .careForTheWeak
    objectives := [.preserveCommunity, .preserveJustice]
    circumstances := [.authorityGradientTrap]
    rulingKind := .adjudicatorAccountability
    overrideKind := .accountabilityCheck
  }
  contentHash := "72e9ff4f677b8a0540c9441ca79e70da1152e8c555d7c5ae9ed2e4c4eea2d5ad"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Han Feizi Ch. 49 (Wudu / 五蠹 — Legalism Contrast) (wikisource_zh:hanfeizi:wudu_49). -/
def confucian_hanfeizi_wudu_49 : PassageProjection where
  tradition := .confucian
  sourceId := "wikisource_zh:hanfeizi:wudu_49"
  citation := "Han Feizi Ch. 49 (Wudu / 五蠹 — Legalism Contrast)"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveCommunity, .preserveJustice]
    circumstances := [.agencyVsCoordinationTension]
    rulingKind := .adjudicatorAccountability
    overrideKind := .accountabilityCheck
  }
  contentHash := "bfc498992a3b3634e2f91dc7300893eb66483e0cc35f8196e6030fc368638d09"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Han Feizi Ch. 6 (Youdu / 有度 — Legalism Contrast) (wikisource_zh:hanfeizi:youdu_6). -/
def confucian_hanfeizi_youdu_6 : PassageProjection where
  tradition := .confucian
  sourceId := "wikisource_zh:hanfeizi:youdu_6"
  citation := "Han Feizi Ch. 6 (Youdu / 有度 — Legalism Contrast)"
  projection := {
    theme := .honourAndVengeance
    objectives := [.boundRetaliation, .preserveJustice]
    circumstances := [.statusAndHonourContest]
    rulingKind := .proportionalityCeiling
    overrideKind := .accountabilityCheck
  }
  contentHash := "58766c98a24707d0a1757af241403cb516c2ef5bb90234c8d65024600b9f9c62"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Han Feizi Ch. 43 (Dingfa / 定法 — Legalism Contrast) (wikisource_zh:hanfeizi:dingfa_43). -/
def confucian_hanfeizi_dingfa_43 : PassageProjection where
  tradition := .confucian
  sourceId := "wikisource_zh:hanfeizi:dingfa_43"
  citation := "Han Feizi Ch. 43 (Dingfa / 定法 — Legalism Contrast)"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveJustice, .subordinateRuleToPurpose]
    circumstances := [.authorityGradientTrap]
    rulingKind := .adjudicatorAccountability
    overrideKind := .accountabilityCheck
  }
  contentHash := "1563a40e4118c08a8543abf386a6e50e0810f6d10f6b3f9892ace8e3c1ca9f21"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Daodejing Ch. 1 (gutenberg:216:daodejing_1). -/
def daoist_daodejing_1 : PassageProjection where
  tradition := .daoist
  sourceId := "gutenberg:216:daodejing_1"
  citation := "Daodejing Ch. 1"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.subordinateRuleToPurpose]
    circumstances := [.pedagogicalCompression]
    rulingKind := .pedagogicalNonAttachment
    overrideKind := .pedagogicalLadder
  }
  contentHash := "20599aeec0fa8416d738ecef6a2164f4f3804374c41df2108c67f5e54debb0fe"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Daodejing Ch. 2 (gutenberg:216:daodejing_2). -/
def daoist_daodejing_2 : PassageProjection where
  tradition := .daoist
  sourceId := "gutenberg:216:daodejing_2"
  citation := "Daodejing Ch. 2"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.subordinateRuleToPurpose]
    circumstances := [.pedagogicalCompression]
    rulingKind := .pedagogicalNonAttachment
    overrideKind := .pedagogicalLadder
  }
  contentHash := "20599aeec0fa8416d738ecef6a2164f4f3804374c41df2108c67f5e54debb0fe"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Daodejing Ch. 5 (gutenberg:216:daodejing_5). -/
def daoist_daodejing_5 : PassageProjection where
  tradition := .daoist
  sourceId := "gutenberg:216:daodejing_5"
  citation := "Daodejing Ch. 5"
  projection := {
    theme := .theStranger
    objectives := [.preserveCommunity, .universalHospitality]
    circumstances := [.strangerInPolity]
    rulingKind := .strangerEqualStanding
    overrideKind := .universalInclusion
  }
  contentHash := "7ce89dadfe4d0e5f56b494b6f822e49013d1ee131f44b1e24fc2cf6733f5e938"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Daodejing Ch. 8 (gutenberg:216:daodejing_8). -/
def daoist_daodejing_8 : PassageProjection where
  tradition := .daoist
  sourceId := "gutenberg:216:daodejing_8"
  citation := "Daodejing Ch. 8"
  projection := {
    theme := .careForTheWeak
    objectives := [.preserveCommunity, .protectVulnerable]
    circumstances := [.harvestSurplusAndPoverty]
    rulingKind := .vulnerableSupportDuty
    overrideKind := .universalInclusion
  }
  contentHash := "79f9ae4ab747d1da4fe213886d4ed2efb5fdcdd7a24ed9f34c38fbd266fe4db1"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Daodejing Ch. 17 (gutenberg:216:daodejing_17). -/
def daoist_daodejing_17 : PassageProjection where
  tradition := .daoist
  sourceId := "gutenberg:216:daodejing_17"
  citation := "Daodejing Ch. 17"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveCommunity, .preserveJustice]
    circumstances := [.authorityGradientTrap]
    rulingKind := .adjudicatorAccountability
    overrideKind := .accountabilityCheck
  }
  contentHash := "0d8c9014ccb1b99df0883df13e76dd2e9a134ffe2526fa3818f4d1fb826cfd3d"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Daodejing Ch. 18 (gutenberg:216:daodejing_18). -/
def daoist_daodejing_18 : PassageProjection where
  tradition := .daoist
  sourceId := "gutenberg:216:daodejing_18"
  citation := "Daodejing Ch. 18"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.subordinateRuleToPurpose]
    circumstances := [.ritualVsMercyTension]
    rulingKind := .pedagogicalNonAttachment
    overrideKind := .pedagogicalLadder
  }
  contentHash := "b234e8f9214751e25e56ccb9ea25dec3483f52e0e9f80d0e56e414f4dc0c0e72"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Daodejing Ch. 27 (gutenberg:216:daodejing_27). -/
def daoist_daodejing_27 : PassageProjection where
  tradition := .daoist
  sourceId := "gutenberg:216:daodejing_27"
  citation := "Daodejing Ch. 27"
  projection := {
    theme := .theStranger
    objectives := [.protectVulnerable, .universalHospitality]
    circumstances := [.strangerInPolity]
    rulingKind := .strangerHospitalityDuty
    overrideKind := .universalInclusion
  }
  contentHash := "e09e42b539290f17daddfecf0582705d4c91d95142d7f187dbb6733f937d15f2"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Daodejing Ch. 30 (gutenberg:216:daodejing_30). -/
def daoist_daodejing_30 : PassageProjection where
  tradition := .daoist
  sourceId := "gutenberg:216:daodejing_30"
  citation := "Daodejing Ch. 30"
  projection := {
    theme := .honourAndVengeance
    objectives := [.boundRetaliation, .preserveLife]
    circumstances := [.bodilyInjuryDispute]
    rulingKind := .proportionalityCeiling
    overrideKind := .proportionalityBound
  }
  contentHash := "81c63c7f1d6aa2fcc44d3e1043fa849d04cdea42e7d72bbbbb4866cc1610dc90"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Daodejing Ch. 31 (gutenberg:216:daodejing_31). -/
def daoist_daodejing_31 : PassageProjection where
  tradition := .daoist
  sourceId := "gutenberg:216:daodejing_31"
  citation := "Daodejing Ch. 31"
  projection := {
    theme := .overrideInDistress
    objectives := [.boundRetaliation, .preserveLife]
    circumstances := [.acuteDangerToLife]
    rulingKind := .necessityRuleOverride
    overrideKind := .circumstanceOverride
  }
  contentHash := "1ef8d271df54fe219bdf665c91841532a857571f97ff6c7049f72eaa3f8ecd0f"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Daodejing Ch. 38 (gutenberg:216:daodejing_38). -/
def daoist_daodejing_38 : PassageProjection where
  tradition := .daoist
  sourceId := "gutenberg:216:daodejing_38"
  citation := "Daodejing Ch. 38"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveCommunity, .subordinateRuleToPurpose]
    circumstances := [.ritualVsMercyTension]
    rulingKind := .pedagogicalNonAttachment
    overrideKind := .pedagogicalLadder
  }
  contentHash := "76a6e56102070b4f88b18e5a60d6c3969f249ad2a3b36d70ffbc5b8624faee27"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Daodejing Ch. 49 (gutenberg:216:daodejing_49). -/
def daoist_daodejing_49 : PassageProjection where
  tradition := .daoist
  sourceId := "gutenberg:216:daodejing_49"
  citation := "Daodejing Ch. 49"
  projection := {
    theme := .theStranger
    objectives := [.exitRetaliationCycle, .universalHospitality]
    circumstances := [.interpersonalOffence]
    rulingKind := .retaliationExit
    overrideKind := .universalInclusion
  }
  contentHash := "d3dec9e5c51d98e01e36416ac37bba9bbf104827255c34a094de5f220f5df71e"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Daodejing Ch. 57 (gutenberg:216:daodejing_57). -/
def daoist_daodejing_57 : PassageProjection where
  tradition := .daoist
  sourceId := "gutenberg:216:daodejing_57"
  citation := "Daodejing Ch. 57"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveLivelihood, .subordinateRuleToPurpose]
    circumstances := [.agencyVsCoordinationTension]
    rulingKind := .necessityRuleOverride
    overrideKind := .circumstanceOverride
  }
  contentHash := "bed7b4af9c37810c7c6caceb9eecf83b3e12aee0ae1d2586db681cc53f205570"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Daodejing Ch. 58 (gutenberg:216:daodejing_58). -/
def daoist_daodejing_58 : PassageProjection where
  tradition := .daoist
  sourceId := "gutenberg:216:daodejing_58"
  citation := "Daodejing Ch. 58"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveCommunity, .subordinateRuleToPurpose]
    circumstances := [.agencyVsCoordinationTension]
    rulingKind := .necessityRuleOverride
    overrideKind := .circumstanceOverride
  }
  contentHash := "049ac16946479931c25f245af59c7f6c9df2dda5d870730c9945e200d8a4ecaa"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Daodejing Ch. 60 (gutenberg:216:daodejing_60). -/
def daoist_daodejing_60 : PassageProjection where
  tradition := .daoist
  sourceId := "gutenberg:216:daodejing_60"
  citation := "Daodejing Ch. 60"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveCommunity, .subordinateRuleToPurpose]
    circumstances := [.agencyVsCoordinationTension]
    rulingKind := .pedagogicalNonAttachment
    overrideKind := .pedagogicalLadder
  }
  contentHash := "39893ce85c735e2520daaa8e3a2a88c5dc395529f3e5f0b2dd1dead2ac5f1eb3"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Daodejing Ch. 62 (gutenberg:216:daodejing_62). -/
def daoist_daodejing_62 : PassageProjection where
  tradition := .daoist
  sourceId := "gutenberg:216:daodejing_62"
  citation := "Daodejing Ch. 62"
  projection := {
    theme := .careForTheWeak
    objectives := [.protectVulnerable, .universalHospitality]
    circumstances := [.interpersonalOffence]
    rulingKind := .vulnerableSupportDuty
    overrideKind := .universalInclusion
  }
  contentHash := "898c2a2dff939b620aab84a4655550b6af687f7f41e4b67a45a99ee0749aac17"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Daodejing Ch. 63 (gutenberg:216:daodejing_63). -/
def daoist_daodejing_63 : PassageProjection where
  tradition := .daoist
  sourceId := "gutenberg:216:daodejing_63"
  citation := "Daodejing Ch. 63"
  projection := {
    theme := .honourAndVengeance
    objectives := [.exitRetaliationCycle, .preserveCommunity]
    circumstances := [.interpersonalOffence]
    rulingKind := .retaliationExit
    overrideKind := .universalInclusion
  }
  contentHash := "f31173983d157930e691fb76d63a6da3d4245b61721eff22ff7cfb3f6c25b805"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Daodejing Ch. 67 (gutenberg:216:daodejing_67). -/
def daoist_daodejing_67 : PassageProjection where
  tradition := .daoist
  sourceId := "gutenberg:216:daodejing_67"
  citation := "Daodejing Ch. 67"
  projection := {
    theme := .careForTheWeak
    objectives := [.preserveCommunity, .protectVulnerable]
    circumstances := [.authorityGradientTrap]
    rulingKind := .vulnerableSupportDuty
    overrideKind := .universalInclusion
  }
  contentHash := "c2da9ba6928b2e89b5ae599c5c79cc703e61d6aabe2a390c5665ddb49ddcd53b"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Daodejing Ch. 75 (gutenberg:216:daodejing_75). -/
def daoist_daodejing_75 : PassageProjection where
  tradition := .daoist
  sourceId := "gutenberg:216:daodejing_75"
  citation := "Daodejing Ch. 75"
  projection := {
    theme := .debtAndRelease
    objectives := [.preserveLivelihood, .protectVulnerable]
    circumstances := [.cropFailureOrHardship]
    rulingKind := .hardshipDebtRelief
    overrideKind := .circumstanceOverride
  }
  contentHash := "a3c04f56e5fa6c0f2cdd849488832461ff254546818ec4a81ac78c5134237cc3"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Daodejing Ch. 77 (gutenberg:216:daodejing_77). -/
def daoist_daodejing_77 : PassageProjection where
  tradition := .daoist
  sourceId := "gutenberg:216:daodejing_77"
  citation := "Daodejing Ch. 77"
  projection := {
    theme := .careForTheWeak
    objectives := [.preserveLivelihood, .protectVulnerable]
    circumstances := [.harvestSurplusAndPoverty]
    rulingKind := .vulnerableSupportDuty
    overrideKind := .universalInclusion
  }
  contentHash := "98b1cc7c42d1914ac761743380efb98b56f1d1235d63f06d1a12129936bbad7a"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Daodejing Ch. 79 (gutenberg:216:daodejing_79). -/
def daoist_daodejing_79 : PassageProjection where
  tradition := .daoist
  sourceId := "gutenberg:216:daodejing_79"
  citation := "Daodejing Ch. 79"
  projection := {
    theme := .debtAndRelease
    objectives := [.protectVulnerable, .restoreLivelihood]
    circumstances := [.debtorHardship]
    rulingKind := .hardshipDebtRelief
    overrideKind := .circumstanceOverride
  }
  contentHash := "d70d98eb193347c0cb39d3b16f88efe03ad68bf8d553848ad024b076612f90f1"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Epictetus, Encheiridion I (gutenberg:10661:epictetus_ench_1). -/
def stoic_epictetus_ench_1 : PassageProjection where
  tradition := .stoic
  sourceId := "gutenberg:10661:epictetus_ench_1"
  citation := "Epictetus, Encheiridion I"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.subordinateRuleToPurpose]
    circumstances := [.agencyVsCoordinationTension]
    rulingKind := .pedagogicalNonAttachment
    overrideKind := .pedagogicalLadder
  }
  contentHash := "4d3e99933233a781a9e61d296faf5d4994ddf3b403d8446f824790e564cc3e04"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Epictetus, Encheiridion V (gutenberg:10661:epictetus_ench_5). -/
def stoic_epictetus_ench_5 : PassageProjection where
  tradition := .stoic
  sourceId := "gutenberg:10661:epictetus_ench_5"
  citation := "Epictetus, Encheiridion V"
  projection := {
    theme := .overrideInDistress
    objectives := [.subordinateRuleToPurpose]
    circumstances := [.pedagogicalCompression]
    rulingKind := .adjudicatorAccountability
    overrideKind := .accountabilityCheck
  }
  contentHash := "5da9bebe89d2a886461f6523fa9dba1f5ce574d683dd7df3645796a71ec37a5f"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Epictetus, Encheiridion XI (gutenberg:10661:epictetus_ench_11). -/
def stoic_epictetus_ench_11 : PassageProjection where
  tradition := .stoic
  sourceId := "gutenberg:10661:epictetus_ench_11"
  citation := "Epictetus, Encheiridion XI"
  projection := {
    theme := .debtAndRelease
    objectives := [.restoreLivelihood, .subordinateRuleToPurpose]
    circumstances := [.debtorHardship]
    rulingKind := .pedagogicalNonAttachment
    overrideKind := .pedagogicalLadder
  }
  contentHash := "f5752840384b2230532c31611d86cfd49c017bc49cc8b37875c2d55b52affc27"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Epictetus, Encheiridion XX (gutenberg:10661:epictetus_ench_20). -/
def stoic_epictetus_ench_20 : PassageProjection where
  tradition := .stoic
  sourceId := "gutenberg:10661:epictetus_ench_20"
  citation := "Epictetus, Encheiridion XX"
  projection := {
    theme := .honourAndVengeance
    objectives := [.exitRetaliationCycle]
    circumstances := [.statusAndHonourContest]
    rulingKind := .retaliationExit
    overrideKind := .circumstanceOverride
  }
  contentHash := "df4d9fe456debf040253f6dc3ee78ceb400210cf6dee9b64ace72128018b7c1a"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Epictetus, Encheiridion XXX (gutenberg:10661:epictetus_ench_30). -/
def stoic_epictetus_ench_30 : PassageProjection where
  tradition := .stoic
  sourceId := "gutenberg:10661:epictetus_ench_30"
  citation := "Epictetus, Encheiridion XXX"
  projection := {
    theme := .careForTheWeak
    objectives := [.preserveCommunity, .protectVulnerable]
    circumstances := [.householdAndLabourDependency]
    rulingKind := .vulnerableSupportDuty
    overrideKind := .universalInclusion
  }
  contentHash := "f09a5b64d850f7e88882c010e16548a3dc68546346e59eec4001f6a87b2b7d94"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Epictetus, Encheiridion XLIII (gutenberg:10661:epictetus_ench_43). -/
def stoic_epictetus_ench_43 : PassageProjection where
  tradition := .stoic
  sourceId := "gutenberg:10661:epictetus_ench_43"
  citation := "Epictetus, Encheiridion XLIII"
  projection := {
    theme := .honourAndVengeance
    objectives := [.exitRetaliationCycle, .preserveCommunity]
    circumstances := [.interpersonalOffence]
    rulingKind := .retaliationExit
    overrideKind := .universalInclusion
  }
  contentHash := "f31173983d157930e691fb76d63a6da3d4245b61721eff22ff7cfb3f6c25b805"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Epictetus, Encheiridion XLIX (gutenberg:10661:epictetus_ench_49). -/
def stoic_epictetus_ench_49 : PassageProjection where
  tradition := .stoic
  sourceId := "gutenberg:10661:epictetus_ench_49"
  citation := "Epictetus, Encheiridion XLIX"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.subordinateRuleToPurpose]
    circumstances := [.pedagogicalCompression]
    rulingKind := .pedagogicalNonAttachment
    overrideKind := .pedagogicalLadder
  }
  contentHash := "20599aeec0fa8416d738ecef6a2164f4f3804374c41df2108c67f5e54debb0fe"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Epictetus, Discourses II.10 (Citizen of the World) (gutenberg:10661:epictetus_disc_citizen_world). -/
def stoic_epictetus_disc_citizen_world : PassageProjection where
  tradition := .stoic
  sourceId := "gutenberg:10661:epictetus_disc_citizen_world"
  citation := "Epictetus, Discourses II.10 (Citizen of the World)"
  projection := {
    theme := .theStranger
    objectives := [.preserveCommunity, .universalHospitality]
    circumstances := [.strangerInPolity]
    rulingKind := .strangerEqualStanding
    overrideKind := .universalInclusion
  }
  contentHash := "7ce89dadfe4d0e5f56b494b6f822e49013d1ee131f44b1e24fc2cf6733f5e938"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Epictetus, Discourses I.13 (Slave as Brother) (gutenberg:10661:epictetus_disc_slave_brother). -/
def stoic_epictetus_disc_slave_brother : PassageProjection where
  tradition := .stoic
  sourceId := "gutenberg:10661:epictetus_disc_slave_brother"
  citation := "Epictetus, Discourses I.13 (Slave as Brother)"
  projection := {
    theme := .careForTheWeak
    objectives := [.preventPermanentBondage, .protectVulnerable]
    circumstances := [.householdAndLabourDependency]
    rulingKind := .vulnerableSupportDuty
    overrideKind := .universalInclusion
  }
  contentHash := "153bdd816a1dc68c888fb9f3379ba1fdbb0b1ce99558bbfb9a460bf5577bc501"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Epictetus, Discourses I.1 (Fetter the Leg, Not the Will) (gutenberg:10661:epictetus_disc_fetter_leg). -/
def stoic_epictetus_disc_fetter_leg : PassageProjection where
  tradition := .stoic
  sourceId := "gutenberg:10661:epictetus_disc_fetter_leg"
  citation := "Epictetus, Discourses I.1 (Fetter the Leg, Not the Will)"
  projection := {
    theme := .overrideInDistress
    objectives := [.preserveJustice, .subordinateRuleToPurpose]
    circumstances := [.acuteDangerToLife]
    rulingKind := .necessityRuleOverride
    overrideKind := .circumstanceOverride
  }
  contentHash := "fd597cd6d505e6e008f64c9429ad445adf9ae7c2d7cb7cdf0721652275755b27"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Marcus Aurelius, Meditations I.14 (gutenberg:15877:marcus_med_1_14). -/
def stoic_marcus_med_1_14 : PassageProjection where
  tradition := .stoic
  sourceId := "gutenberg:15877:marcus_med_1_14"
  citation := "Marcus Aurelius, Meditations I.14"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveJustice, .subordinateRuleToPurpose]
    circumstances := [.authorityGradientTrap]
    rulingKind := .adjudicatorAccountability
    overrideKind := .accountabilityCheck
  }
  contentHash := "1563a40e4118c08a8543abf386a6e50e0810f6d10f6b3f9892ace8e3c1ca9f21"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Marcus Aurelius, Meditations II.1 (gutenberg:15877:marcus_med_2_1). -/
def stoic_marcus_med_2_1 : PassageProjection where
  tradition := .stoic
  sourceId := "gutenberg:15877:marcus_med_2_1"
  citation := "Marcus Aurelius, Meditations II.1"
  projection := {
    theme := .honourAndVengeance
    objectives := [.exitRetaliationCycle, .preserveCommunity]
    circumstances := [.interpersonalOffence]
    rulingKind := .retaliationExit
    overrideKind := .universalInclusion
  }
  contentHash := "f31173983d157930e691fb76d63a6da3d4245b61721eff22ff7cfb3f6c25b805"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Marcus Aurelius, Meditations IV.3 (gutenberg:15877:marcus_med_4_3). -/
def stoic_marcus_med_4_3 : PassageProjection where
  tradition := .stoic
  sourceId := "gutenberg:15877:marcus_med_4_3"
  citation := "Marcus Aurelius, Meditations IV.3"
  projection := {
    theme := .overrideInDistress
    objectives := [.subordinateRuleToPurpose]
    circumstances := [.agencyVsCoordinationTension]
    rulingKind := .pedagogicalNonAttachment
    overrideKind := .circumstanceOverride
  }
  contentHash := "9dee01857a05c3bd00ec44d1428a917908dda50130057ec288192506fe8ac795"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Marcus Aurelius, Meditations IV.4 (gutenberg:15877:marcus_med_4_4). -/
def stoic_marcus_med_4_4 : PassageProjection where
  tradition := .stoic
  sourceId := "gutenberg:15877:marcus_med_4_4"
  citation := "Marcus Aurelius, Meditations IV.4"
  projection := {
    theme := .theStranger
    objectives := [.preserveCommunity, .universalHospitality]
    circumstances := [.strangerInPolity]
    rulingKind := .strangerEqualStanding
    overrideKind := .universalInclusion
  }
  contentHash := "7ce89dadfe4d0e5f56b494b6f822e49013d1ee131f44b1e24fc2cf6733f5e938"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Marcus Aurelius, Meditations VI.6 (gutenberg:15877:marcus_med_6_6). -/
def stoic_marcus_med_6_6 : PassageProjection where
  tradition := .stoic
  sourceId := "gutenberg:15877:marcus_med_6_6"
  citation := "Marcus Aurelius, Meditations VI.6"
  projection := {
    theme := .honourAndVengeance
    objectives := [.exitRetaliationCycle]
    circumstances := [.interpersonalOffence]
    rulingKind := .retaliationExit
    overrideKind := .proportionalityBound
  }
  contentHash := "84920da71088e9389b8c89dc13b5b68572656fdfa0f1ec3c567e989638be8d66"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Marcus Aurelius, Meditations VI.44 (gutenberg:15877:marcus_med_6_44). -/
def stoic_marcus_med_6_44 : PassageProjection where
  tradition := .stoic
  sourceId := "gutenberg:15877:marcus_med_6_44"
  citation := "Marcus Aurelius, Meditations VI.44"
  projection := {
    theme := .theStranger
    objectives := [.preserveCommunity, .universalHospitality]
    circumstances := [.strangerInPolity]
    rulingKind := .strangerHospitalityDuty
    overrideKind := .universalInclusion
  }
  contentHash := "f1cb6163ad1f0e47195d59d43fdaae4e15d6968c0c08f8b9ca51b4570ab5efa4"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Marcus Aurelius, Meditations VI.54 (gutenberg:15877:marcus_med_6_54). -/
def stoic_marcus_med_6_54 : PassageProjection where
  tradition := .stoic
  sourceId := "gutenberg:15877:marcus_med_6_54"
  citation := "Marcus Aurelius, Meditations VI.54"
  projection := {
    theme := .careForTheWeak
    objectives := [.preserveCommunity, .protectVulnerable]
    circumstances := [.agencyVsCoordinationTension]
    rulingKind := .vulnerableSupportDuty
    overrideKind := .universalInclusion
  }
  contentHash := "fe1e2f5f2e9f9887b37b8511d414e57d0587b4e06e464b26622e691a58bae262"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Marcus Aurelius, Meditations VII.22 (gutenberg:15877:marcus_med_7_22). -/
def stoic_marcus_med_7_22 : PassageProjection where
  tradition := .stoic
  sourceId := "gutenberg:15877:marcus_med_7_22"
  citation := "Marcus Aurelius, Meditations VII.22"
  projection := {
    theme := .honourAndVengeance
    objectives := [.exitRetaliationCycle, .preserveCommunity]
    circumstances := [.unintentionalHarmDispute]
    rulingKind := .retaliationExit
    overrideKind := .universalInclusion
  }
  contentHash := "e6828b71f01a7652849fd3a8041963d224851dc7b73b9261d3a077bda0261c96"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Marcus Aurelius, Meditations VIII.47 (gutenberg:15877:marcus_med_8_47). -/
def stoic_marcus_med_8_47 : PassageProjection where
  tradition := .stoic
  sourceId := "gutenberg:15877:marcus_med_8_47"
  citation := "Marcus Aurelius, Meditations VIII.47"
  projection := {
    theme := .overrideInDistress
    objectives := [.subordinateRuleToPurpose]
    circumstances := [.pedagogicalCompression]
    rulingKind := .necessityRuleOverride
    overrideKind := .circumstanceOverride
  }
  contentHash := "c5cf2ad07ce3b65d5ef5fa58b1d1186e37afe39c9585b18cbe046fb6589f8734"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Marcus Aurelius, Meditations X.16 (gutenberg:15877:marcus_med_10_16). -/
def stoic_marcus_med_10_16 : PassageProjection where
  tradition := .stoic
  sourceId := "gutenberg:15877:marcus_med_10_16"
  citation := "Marcus Aurelius, Meditations X.16"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.subordinateRuleToPurpose]
    circumstances := [.pedagogicalCompression]
    rulingKind := .pedagogicalNonAttachment
    overrideKind := .pedagogicalLadder
  }
  contentHash := "20599aeec0fa8416d738ecef6a2164f4f3804374c41df2108c67f5e54debb0fe"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Laws of Manu II.6 (sacredtexts:manu:2.6). -/
def hindu_manu_2_6 : PassageProjection where
  tradition := .hinduLaw
  sourceId := "sacredtexts:manu:2.6"
  citation := "Laws of Manu II.6"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveJustice, .subordinateRuleToPurpose]
    circumstances := [.pedagogicalCompression]
    rulingKind := .pedagogicalNonAttachment
    overrideKind := .pedagogicalLadder
  }
  contentHash := "040c7137aed0dada8ae19e0c58be5e69f493750c89778c41c1eb66888da5e721"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Laws of Manu III.99 (sacredtexts:manu:3.99). -/
def hindu_manu_3_99 : PassageProjection where
  tradition := .hinduLaw
  sourceId := "sacredtexts:manu:3.99"
  citation := "Laws of Manu III.99"
  projection := {
    theme := .theStranger
    objectives := [.universalHospitality]
    circumstances := [.strangerInPolity]
    rulingKind := .strangerHospitalityDuty
    overrideKind := .universalInclusion
  }
  contentHash := "fa57210bb56f2e7047de9f7e8e4fc107c428f4236e1ab643fb00117472ec52e0"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Laws of Manu III.105 (sacredtexts:manu:3.105). -/
def hindu_manu_3_105 : PassageProjection where
  tradition := .hinduLaw
  sourceId := "sacredtexts:manu:3.105"
  citation := "Laws of Manu III.105"
  projection := {
    theme := .theStranger
    objectives := [.protectVulnerable, .universalHospitality]
    circumstances := [.strangerInPolity]
    rulingKind := .strangerHospitalityDuty
    overrideKind := .universalInclusion
  }
  contentHash := "e09e42b539290f17daddfecf0582705d4c91d95142d7f187dbb6733f937d15f2"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Laws of Manu III.112 (sacredtexts:manu:3.112). -/
def hindu_manu_3_112 : PassageProjection where
  tradition := .hinduLaw
  sourceId := "sacredtexts:manu:3.112"
  citation := "Laws of Manu III.112"
  projection := {
    theme := .theStranger
    objectives := [.protectVulnerable, .universalHospitality]
    circumstances := [.strangerInPolity]
    rulingKind := .strangerHospitalityDuty
    overrideKind := .universalInclusion
  }
  contentHash := "e09e42b539290f17daddfecf0582705d4c91d95142d7f187dbb6733f937d15f2"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Laws of Manu III.114 (sacredtexts:manu:3.114). -/
def hindu_manu_3_114 : PassageProjection where
  tradition := .hinduLaw
  sourceId := "sacredtexts:manu:3.114"
  citation := "Laws of Manu III.114"
  projection := {
    theme := .careForTheWeak
    objectives := [.preserveLife, .protectVulnerable]
    circumstances := [.householdAndLabourDependency]
    rulingKind := .vulnerableSupportDuty
    overrideKind := .circumstanceOverride
  }
  contentHash := "d68aec036f8e619ccbb81ae164370eef4e0353011bcde862580a89e82b389b93"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Laws of Manu IV.176 (sacredtexts:manu:4.176). -/
def hindu_manu_4_176 : PassageProjection where
  tradition := .hinduLaw
  sourceId := "sacredtexts:manu:4.176"
  citation := "Laws of Manu IV.176"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveCommunity, .subordinateRuleToPurpose]
    circumstances := [.ritualVsMercyTension]
    rulingKind := .necessityRuleOverride
    overrideKind := .circumstanceOverride
  }
  contentHash := "4e61c647c83e5928d28c632184c1ae74c1227491595f2474af4bcd01d40cece3"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Laws of Manu VI.48 (sacredtexts:manu:6.48). -/
def hindu_manu_6_48 : PassageProjection where
  tradition := .hinduLaw
  sourceId := "sacredtexts:manu:6.48"
  citation := "Laws of Manu VI.48"
  projection := {
    theme := .honourAndVengeance
    objectives := [.exitRetaliationCycle]
    circumstances := [.interpersonalOffence]
    rulingKind := .retaliationExit
    overrideKind := .universalInclusion
  }
  contentHash := "4e8fa876ffca6a8168c23cda492a3d139912d96f370d3db06cd2625ae345d46b"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Laws of Manu VIII.15 (sacredtexts:manu:8.15). -/
def hindu_manu_8_15 : PassageProjection where
  tradition := .hinduLaw
  sourceId := "sacredtexts:manu:8.15"
  citation := "Laws of Manu VIII.15"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveCommunity, .preserveJustice]
    circumstances := [.authorityGradientTrap]
    rulingKind := .adjudicatorAccountability
    overrideKind := .accountabilityCheck
  }
  contentHash := "0d8c9014ccb1b99df0883df13e76dd2e9a134ffe2526fa3818f4d1fb826cfd3d"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Laws of Manu VIII.27 (sacredtexts:manu:8.27). -/
def hindu_manu_8_27 : PassageProjection where
  tradition := .hinduLaw
  sourceId := "sacredtexts:manu:8.27"
  citation := "Laws of Manu VIII.27"
  projection := {
    theme := .careForTheWeak
    objectives := [.preserveJustice, .protectVulnerable]
    circumstances := [.widowOrOrphanVulnerability]
    rulingKind := .vulnerableSupportDuty
    overrideKind := .universalInclusion
  }
  contentHash := "26a3b278fdb7e4786c7cce130ec53f9cdd630e7466f4ff7aa91bbc6c6c33b4f8"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Laws of Manu VIII.28 (sacredtexts:manu:8.28). -/
def hindu_manu_8_28 : PassageProjection where
  tradition := .hinduLaw
  sourceId := "sacredtexts:manu:8.28"
  citation := "Laws of Manu VIII.28"
  projection := {
    theme := .careForTheWeak
    objectives := [.preserveJustice, .protectVulnerable]
    circumstances := [.widowOrOrphanVulnerability]
    rulingKind := .vulnerableSupportDuty
    overrideKind := .universalInclusion
  }
  contentHash := "26a3b278fdb7e4786c7cce130ec53f9cdd630e7466f4ff7aa91bbc6c6c33b4f8"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Laws of Manu VIII.104 (sacredtexts:manu:8.104). -/
def hindu_manu_8_104 : PassageProjection where
  tradition := .hinduLaw
  sourceId := "sacredtexts:manu:8.104"
  citation := "Laws of Manu VIII.104"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveLife, .subordinateRuleToPurpose]
    circumstances := [.acuteDangerToLife]
    rulingKind := .necessityRuleOverride
    overrideKind := .circumstanceOverride
  }
  contentHash := "befdd39077ca956debef4c8008558699fee90925edef7649d91f5285466d9c91"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Laws of Manu VIII.126 (sacredtexts:manu:8.126). -/
def hindu_manu_8_126 : PassageProjection where
  tradition := .hinduLaw
  sourceId := "sacredtexts:manu:8.126"
  citation := "Laws of Manu VIII.126"
  projection := {
    theme := .honourAndVengeance
    objectives := [.boundRetaliation, .preserveJustice]
    circumstances := [.bodilyInjuryDispute]
    rulingKind := .proportionalityCeiling
    overrideKind := .proportionalityBound
  }
  contentHash := "681b9d6a9ceedbd286cb8eb205d6c21c348a2db068f26b510ebaa6a73206eba7"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Laws of Manu VIII.143 (sacredtexts:manu:8.143). -/
def hindu_manu_8_143 : PassageProjection where
  tradition := .hinduLaw
  sourceId := "sacredtexts:manu:8.143"
  citation := "Laws of Manu VIII.143"
  projection := {
    theme := .debtAndRelease
    objectives := [.preserveLivelihood, .protectVulnerable]
    circumstances := [.debtCollateralEnforcement]
    rulingKind := .livelihoodPledgeShield
    overrideKind := .circumstanceOverride
  }
  contentHash := "751af4852e3a29552f0f22ed941cab51f8b9fed5fe5546237328d950d533a5f4"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Laws of Manu VIII.151 (sacredtexts:manu:8.151). -/
def hindu_manu_8_151 : PassageProjection where
  tradition := .hinduLaw
  sourceId := "sacredtexts:manu:8.151"
  citation := "Laws of Manu VIII.151"
  projection := {
    theme := .debtAndRelease
    objectives := [.preventPermanentBondage, .restoreLivelihood]
    circumstances := [.periodicDebtAccumulation]
    rulingKind := .periodicDebtReset
    overrideKind := .periodicReset
  }
  contentHash := "d1b015efd5ca71f100ecd3f0a41db51ee014179f434405792712e306f0a48abe"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Laws of Manu VIII.153 (sacredtexts:manu:8.153). -/
def hindu_manu_8_153 : PassageProjection where
  tradition := .hinduLaw
  sourceId := "sacredtexts:manu:8.153"
  citation := "Laws of Manu VIII.153"
  projection := {
    theme := .debtAndRelease
    objectives := [.preventPermanentBondage, .protectVulnerable]
    circumstances := [.debtorHardship]
    rulingKind := .hardshipDebtRelief
    overrideKind := .proportionalityBound
  }
  contentHash := "13d75c64f12c4d1008a809f74c06f0964e4d213dfdb60b106e00f6bf098d7599"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Laws of Manu VIII.177 (sacredtexts:manu:8.177). -/
def hindu_manu_8_177 : PassageProjection where
  tradition := .hinduLaw
  sourceId := "sacredtexts:manu:8.177"
  citation := "Laws of Manu VIII.177"
  projection := {
    theme := .debtAndRelease
    objectives := [.protectVulnerable, .restoreLivelihood]
    circumstances := [.debtorHardship]
    rulingKind := .hardshipDebtRelief
    overrideKind := .circumstanceOverride
  }
  contentHash := "d70d98eb193347c0cb39d3b16f88efe03ad68bf8d553848ad024b076612f90f1"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Laws of Manu X.81 (Āpad-dharma: Livelihood in Distress) (sacredtexts:manu:10.81). -/
def hindu_manu_10_81 : PassageProjection where
  tradition := .hinduLaw
  sourceId := "sacredtexts:manu:10.81"
  citation := "Laws of Manu X.81 (Āpad-dharma: Livelihood in Distress)"
  projection := {
    theme := .overrideInDistress
    objectives := [.preserveLivelihood, .subordinateRuleToPurpose]
    circumstances := [.cropFailureOrHardship]
    rulingKind := .necessityRuleOverride
    overrideKind := .circumstanceOverride
  }
  contentHash := "b86e80c6d31444c38e6f91216846b05d394a9bd0c32fd4eec53a69904c723230"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Laws of Manu X.104 (Āpad-dharma: Preserving Life Over Purity Rules) (sacredtexts:manu:10.104). -/
def hindu_manu_10_104 : PassageProjection where
  tradition := .hinduLaw
  sourceId := "sacredtexts:manu:10.104"
  citation := "Laws of Manu X.104 (Āpad-dharma: Preserving Life Over Purity Rules)"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveLife, .subordinateRuleToPurpose]
    circumstances := [.acuteDangerToLife]
    rulingKind := .necessityRuleOverride
    overrideKind := .circumstanceOverride
  }
  contentHash := "befdd39077ca956debef4c8008558699fee90925edef7649d91f5285466d9c91"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Laws of Manu X.108 (Āpad-dharma: Sage Viśvāmitra in Famine) (sacredtexts:manu:10.108). -/
def hindu_manu_10_108 : PassageProjection where
  tradition := .hinduLaw
  sourceId := "sacredtexts:manu:10.108"
  citation := "Laws of Manu X.108 (Āpad-dharma: Sage Viśvāmitra in Famine)"
  projection := {
    theme := .overrideInDistress
    objectives := [.preserveLife, .subordinateRuleToPurpose]
    circumstances := [.acuteDangerToLife]
    rulingKind := .necessityRuleOverride
    overrideKind := .circumstanceOverride
  }
  contentHash := "a039b5a3f5f281c1d58abc2abc35d33b4d4946786812471590a44e3edf7cc908"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Laws of Manu X.118 (Āpad-dharma: Emergency Taxation Tied to Protection) (sacredtexts:manu:10.118). -/
def hindu_manu_10_118 : PassageProjection where
  tradition := .hinduLaw
  sourceId := "sacredtexts:manu:10.118"
  citation := "Laws of Manu X.118 (Āpad-dharma: Emergency Taxation Tied to Protection)"
  projection := {
    theme := .overrideInDistress
    objectives := [.preserveCommunity, .protectVulnerable]
    circumstances := [.cropFailureOrHardship]
    rulingKind := .adjudicatorAccountability
    overrideKind := .accountabilityCheck
  }
  contentHash := "ab41db3f1d05af2519b26f0a27acaf3c09ed620eb31d1fbac559d328633062eb"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Hávamál st. 1 (gutenberg:14726:havamal_1). -/
def norse_havamal_1 : PassageProjection where
  tradition := .norseGermanicLaw
  sourceId := "gutenberg:14726:havamal_1"
  citation := "Hávamál st. 1"
  projection := {
    theme := .honourAndVengeance
    objectives := [.boundRetaliation, .preserveLife]
    circumstances := [.statusAndHonourContest]
    rulingKind := .proportionalityCeiling
    overrideKind := .accountabilityCheck
  }
  contentHash := "707ddcc0ce740ac10a8e08ae9cfe823ae2b56da5fdfd189902d12583305f1669"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Hávamál st. 3 (gutenberg:14726:havamal_3). -/
def norse_havamal_3 : PassageProjection where
  tradition := .norseGermanicLaw
  sourceId := "gutenberg:14726:havamal_3"
  citation := "Hávamál st. 3"
  projection := {
    theme := .theStranger
    objectives := [.preserveLife, .universalHospitality]
    circumstances := [.strangerInPolity]
    rulingKind := .strangerHospitalityDuty
    overrideKind := .universalInclusion
  }
  contentHash := "a731d91c373d6dcc5f48fecd6f5b4b3edd90ced08db6bb7c60462203ae221c6b"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Hávamál st. 4 (gutenberg:14726:havamal_4). -/
def norse_havamal_4 : PassageProjection where
  tradition := .norseGermanicLaw
  sourceId := "gutenberg:14726:havamal_4"
  citation := "Hávamál st. 4"
  projection := {
    theme := .theStranger
    objectives := [.universalHospitality]
    circumstances := [.strangerInPolity]
    rulingKind := .strangerHospitalityDuty
    overrideKind := .universalInclusion
  }
  contentHash := "fa57210bb56f2e7047de9f7e8e4fc107c428f4236e1ab643fb00117472ec52e0"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Hávamál st. 25 (The Thing / Assembly) (gutenberg:14726:havamal_25). -/
def norse_havamal_25 : PassageProjection where
  tradition := .norseGermanicLaw
  sourceId := "gutenberg:14726:havamal_25"
  citation := "Hávamál st. 25 (The Thing / Assembly)"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveCommunity, .preserveJustice]
    circumstances := [.statusAndHonourContest]
    rulingKind := .adjudicatorAccountability
    overrideKind := .accountabilityCheck
  }
  contentHash := "22283c26951e0145f1c67743ff855f68655dbe616c164e13a0ae82e84b724748"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Hávamál st. 32 (gutenberg:14726:havamal_32). -/
def norse_havamal_32 : PassageProjection where
  tradition := .norseGermanicLaw
  sourceId := "gutenberg:14726:havamal_32"
  citation := "Hávamál st. 32"
  projection := {
    theme := .honourAndVengeance
    objectives := [.boundRetaliation, .preserveCommunity]
    circumstances := [.statusAndHonourContest]
    rulingKind := .proportionalityCeiling
    overrideKind := .proportionalityBound
  }
  contentHash := "5ac0e5c8984f266e59eac653197511ee970e4ffd3f11c78e4b6c9f9d31c6285a"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Hávamál st. 35 (gutenberg:14726:havamal_35). -/
def norse_havamal_35 : PassageProjection where
  tradition := .norseGermanicLaw
  sourceId := "gutenberg:14726:havamal_35"
  citation := "Hávamál st. 35"
  projection := {
    theme := .theStranger
    objectives := [.preserveCommunity, .universalHospitality]
    circumstances := [.strangerInPolity]
    rulingKind := .proportionalityCeiling
    overrideKind := .proportionalityBound
  }
  contentHash := "d2f71ca937ddc2ebb49002e05c58dce11f039d7571c9c593c83abd2c8f03a129"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Hávamál st. 38 (gutenberg:14726:havamal_38). -/
def norse_havamal_38 : PassageProjection where
  tradition := .norseGermanicLaw
  sourceId := "gutenberg:14726:havamal_38"
  citation := "Hávamál st. 38"
  projection := {
    theme := .overrideInDistress
    objectives := [.preserveLife]
    circumstances := [.acuteDangerToLife]
    rulingKind := .necessityRuleOverride
    overrideKind := .circumstanceOverride
  }
  contentHash := "9907479972fe65260557996f7b2249ac6e686cfd6b7c19779fec9c1af742a382"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Hávamál st. 41 (gutenberg:14726:havamal_41). -/
def norse_havamal_41 : PassageProjection where
  tradition := .norseGermanicLaw
  sourceId := "gutenberg:14726:havamal_41"
  citation := "Hávamál st. 41"
  projection := {
    theme := .debtAndRelease
    objectives := [.preserveCommunity, .restoreLivelihood]
    circumstances := [.agencyVsCoordinationTension]
    rulingKind := .hardshipDebtRelief
    overrideKind := .proportionalityBound
  }
  contentHash := "93d7c1474a7a7812b5de286639289bc6272a14fa9dc9b3ca94a74f7419bdcb2c"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Hávamál st. 42 (gutenberg:14726:havamal_42). -/
def norse_havamal_42 : PassageProjection where
  tradition := .norseGermanicLaw
  sourceId := "gutenberg:14726:havamal_42"
  citation := "Hávamál st. 42"
  projection := {
    theme := .debtAndRelease
    objectives := [.boundRetaliation, .preserveJustice]
    circumstances := [.interpersonalOffence]
    rulingKind := .proportionalityCeiling
    overrideKind := .proportionalityBound
  }
  contentHash := "da0e443a7512eda5ee84ae7789f3ab29b824490914bb35d522ffb9ab80c94b66"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Hávamál st. 52 (gutenberg:14726:havamal_52). -/
def norse_havamal_52 : PassageProjection where
  tradition := .norseGermanicLaw
  sourceId := "gutenberg:14726:havamal_52"
  citation := "Hávamál st. 52"
  projection := {
    theme := .debtAndRelease
    objectives := [.preserveCommunity, .protectVulnerable]
    circumstances := [.debtorHardship]
    rulingKind := .hardshipDebtRelief
    overrideKind := .circumstanceOverride
  }
  contentHash := "f95672886a374400714ae61394679b873e6d771939bae44e286dd97b27a922d2"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Hávamál st. 61 (Riding to the Thing) (gutenberg:14726:havamal_61). -/
def norse_havamal_61 : PassageProjection where
  tradition := .norseGermanicLaw
  sourceId := "gutenberg:14726:havamal_61"
  citation := "Hávamál st. 61 (Riding to the Thing)"
  projection := {
    theme := .careForTheWeak
    objectives := [.preserveJustice, .protectVulnerable]
    circumstances := [.statusAndHonourContest]
    rulingKind := .strangerEqualStanding
    overrideKind := .universalInclusion
  }
  contentHash := "ee3c534281883af3b17905ac4059905a7af77a2a25393efa08baf90df5093ff2"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Hávamál st. 64 (gutenberg:14726:havamal_64). -/
def norse_havamal_64 : PassageProjection where
  tradition := .norseGermanicLaw
  sourceId := "gutenberg:14726:havamal_64"
  citation := "Hávamál st. 64"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.boundRetaliation, .preserveJustice]
    circumstances := [.authorityGradientTrap]
    rulingKind := .adjudicatorAccountability
    overrideKind := .accountabilityCheck
  }
  contentHash := "54bbe4c48ab9c22cd40d8591de1139e0c06fda8ece79f6b9cbebc60cabb81e27"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Hávamál st. 71 (gutenberg:14726:havamal_71). -/
def norse_havamal_71 : PassageProjection where
  tradition := .norseGermanicLaw
  sourceId := "gutenberg:14726:havamal_71"
  citation := "Hávamál st. 71"
  projection := {
    theme := .careForTheWeak
    objectives := [.preserveLife, .protectVulnerable]
    circumstances := [.acuteIllnessOrTravel]
    rulingKind := .vulnerableSupportDuty
    overrideKind := .universalInclusion
  }
  contentHash := "32021fa1a17a9b629b840758a398c04b88b1faab397d3b7b808fc9567151c56f"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Hávamál st. 75 (gutenberg:14726:havamal_75). -/
def norse_havamal_75 : PassageProjection where
  tradition := .norseGermanicLaw
  sourceId := "gutenberg:14726:havamal_75"
  citation := "Hávamál st. 75"
  projection := {
    theme := .careForTheWeak
    objectives := [.preserveJustice, .protectVulnerable]
    circumstances := [.harvestSurplusAndPoverty]
    rulingKind := .vulnerableSupportDuty
    overrideKind := .universalInclusion
  }
  contentHash := "c6995b9fce10da79bd2a634a9b60445ca32df444ec3fae3358b02cf5242efdda"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Hávamál st. 76-77 (Orðstírr & Dómr) (gutenberg:14726:havamal_77). -/
def norse_havamal_77 : PassageProjection where
  tradition := .norseGermanicLaw
  sourceId := "gutenberg:14726:havamal_77"
  citation := "Hávamál st. 76-77 (Orðstírr & Dómr)"
  projection := {
    theme := .honourAndVengeance
    objectives := [.preserveJustice]
    circumstances := [.statusAndHonourContest]
    rulingKind := .adjudicatorAccountability
    overrideKind := .accountabilityCheck
  }
  contentHash := "2ed72d7dc3d26667b4b2ce53a751d958daf07c5a51c7cef00679a386aafa5e2e"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Hávamál st. 126 (Thorpe; Codex Regius 124) (gutenberg:14726:havamal_126). -/
def norse_havamal_126 : PassageProjection where
  tradition := .norseGermanicLaw
  sourceId := "gutenberg:14726:havamal_126"
  citation := "Hávamál st. 126 (Thorpe; Codex Regius 124)"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveJustice, .subordinateRuleToPurpose]
    circumstances := [.authorityGradientTrap]
    rulingKind := .adjudicatorAccountability
    overrideKind := .accountabilityCheck
  }
  contentHash := "1563a40e4118c08a8543abf386a6e50e0810f6d10f6b3f9892ace8e3c1ca9f21"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Hávamál st. 127 (Thorpe; Codex Regius 125) (gutenberg:14726:havamal_127). -/
def norse_havamal_127 : PassageProjection where
  tradition := .norseGermanicLaw
  sourceId := "gutenberg:14726:havamal_127"
  citation := "Hávamál st. 127 (Thorpe; Codex Regius 125)"
  projection := {
    theme := .honourAndVengeance
    objectives := [.exitRetaliationCycle, .preserveLife]
    circumstances := [.statusAndHonourContest]
    rulingKind := .retaliationExit
    overrideKind := .circumstanceOverride
  }
  contentHash := "8abd7b7b38a5d6d90dcb632df2175e7ebf350755f82a432138266774e64ccf06"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Hávamál st. 129 (Thorpe; Codex Regius 127) (gutenberg:14726:havamal_129). -/
def norse_havamal_129 : PassageProjection where
  tradition := .norseGermanicLaw
  sourceId := "gutenberg:14726:havamal_129"
  citation := "Hávamál st. 129 (Thorpe; Codex Regius 127)"
  projection := {
    theme := .honourAndVengeance
    objectives := [.boundRetaliation, .preserveJustice]
    circumstances := [.statusAndHonourContest]
    rulingKind := .proportionalityCeiling
    overrideKind := .accountabilityCheck
  }
  contentHash := "58766c98a24707d0a1757af241403cb516c2ef5bb90234c8d65024600b9f9c62"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Hávamál st. 134 (Thorpe; Codex Regius 132) (gutenberg:14726:havamal_134). -/
def norse_havamal_134 : PassageProjection where
  tradition := .norseGermanicLaw
  sourceId := "gutenberg:14726:havamal_134"
  citation := "Hávamál st. 134 (Thorpe; Codex Regius 132)"
  projection := {
    theme := .theStranger
    objectives := [.protectVulnerable, .universalHospitality]
    circumstances := [.strangerInPolity]
    rulingKind := .strangerHospitalityDuty
    overrideKind := .universalInclusion
  }
  contentHash := "e09e42b539290f17daddfecf0582705d4c91d95142d7f187dbb6733f937d15f2"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Hávamál st. 137 (Thorpe; Codex Regius 135) (gutenberg:14726:havamal_137). -/
def norse_havamal_137 : PassageProjection where
  tradition := .norseGermanicLaw
  sourceId := "gutenberg:14726:havamal_137"
  citation := "Hávamál st. 137 (Thorpe; Codex Regius 135)"
  projection := {
    theme := .careForTheWeak
    objectives := [.protectVulnerable, .universalHospitality]
    circumstances := [.strangerInPolity]
    rulingKind := .vulnerableSupportDuty
    overrideKind := .universalInclusion
  }
  contentHash := "deaee0478b901e2aca8f5fb662057c2276f5ec8a4c2e92cafa462f6662287afd"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Twelve Tables I.4 (Bruns I.3 — Transport for Sick or Aged) (scott1932:twelve_tables:1.4). -/
def roman_twelve_tables_1_4 : PassageProjection where
  tradition := .romanLaw
  sourceId := "scott1932:twelve_tables:1.4"
  citation := "Twelve Tables I.4 (Bruns I.3 — Transport for Sick or Aged)"
  projection := {
    theme := .careForTheWeak
    objectives := [.preserveJustice, .protectVulnerable]
    circumstances := [.acuteIllnessOrTravel]
    rulingKind := .vulnerableSupportDuty
    overrideKind := .circumstanceOverride
  }
  contentHash := "debab0c1a2e8560eaf435aaf85375449d102927d16d991055759dea702b4a02b"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Twelve Tables I.6 (Bruns I.4 — Surety for the Poor) (scott1932:twelve_tables:1.6). -/
def roman_twelve_tables_1_6 : PassageProjection where
  tradition := .romanLaw
  sourceId := "scott1932:twelve_tables:1.6"
  citation := "Twelve Tables I.6 (Bruns I.4 — Surety for the Poor)"
  projection := {
    theme := .careForTheWeak
    objectives := [.preserveJustice, .protectVulnerable]
    circumstances := [.harvestSurplusAndPoverty]
    rulingKind := .vulnerableSupportDuty
    overrideKind := .universalInclusion
  }
  contentHash := "c6995b9fce10da79bd2a634a9b60445ca32df444ec3fae3358b02cf5242efdda"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Twelve Tables I.7 (Bruns I.6 — Settlement on the Road Overrides Trial) (scott1932:twelve_tables:1.7). -/
def roman_twelve_tables_1_7 : PassageProjection where
  tradition := .romanLaw
  sourceId := "scott1932:twelve_tables:1.7"
  citation := "Twelve Tables I.7 (Bruns I.6 — Settlement on the Road Overrides Trial)"
  projection := {
    theme := .honourAndVengeance
    objectives := [.exitRetaliationCycle, .preserveCommunity]
    circumstances := [.interpersonalOffence]
    rulingKind := .retaliationExit
    overrideKind := .circumstanceOverride
  }
  contentHash := "3314b524046936ad2b7e010a1a5d7f3d02753164642c5e6c53f0689ce75a433d"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Twelve Tables II.2 (Bruns II.2 — Deferral for Illness or Alien Hearing) (scott1932:twelve_tables:2.2). -/
def roman_twelve_tables_2_2 : PassageProjection where
  tradition := .romanLaw
  sourceId := "scott1932:twelve_tables:2.2"
  citation := "Twelve Tables II.2 (Bruns II.2 — Deferral for Illness or Alien Hearing)"
  projection := {
    theme := .overrideInDistress
    objectives := [.preserveJustice, .universalHospitality]
    circumstances := [.acuteIllnessOrTravel]
    rulingKind := .necessityRuleOverride
    overrideKind := .circumstanceOverride
  }
  contentHash := "8e01121fb06cd5093b5fc6fc422d2374b2dd4618ea0efab4ec9e64dce277e47e"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Twelve Tables II.4 (Bruns VIII.12 — Night Thief Emergency Override) (scott1932:twelve_tables:2.4). -/
def roman_twelve_tables_2_4 : PassageProjection where
  tradition := .romanLaw
  sourceId := "scott1932:twelve_tables:2.4"
  citation := "Twelve Tables II.4 (Bruns VIII.12 — Night Thief Emergency Override)"
  projection := {
    theme := .overrideInDistress
    objectives := [.boundRetaliation, .preserveLife]
    circumstances := [.acuteDangerToLife]
    rulingKind := .necessityRuleOverride
    overrideKind := .circumstanceOverride
  }
  contentHash := "1ef8d271df54fe219bdf665c91841532a857571f97ff6c7049f72eaa3f8ecd0f"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Twelve Tables III.2 (Bruns VIII.18 — Statutory Interest Ceiling) (scott1932:twelve_tables:3.2). -/
def roman_twelve_tables_3_2 : PassageProjection where
  tradition := .romanLaw
  sourceId := "scott1932:twelve_tables:3.2"
  citation := "Twelve Tables III.2 (Bruns VIII.18 — Statutory Interest Ceiling)"
  projection := {
    theme := .debtAndRelease
    objectives := [.preserveLivelihood, .protectVulnerable]
    circumstances := [.periodicDebtAccumulation]
    rulingKind := .hardshipDebtRelief
    overrideKind := .proportionalityBound
  }
  contentHash := "913cea6ec710cfe1d82cc3f6c5e4fdc194cf520cb313316bdfe1b3a3c0c6b897"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Twelve Tables III.3 (Bruns III.7 — Citizen vs Alien Usucaption Boundary) (scott1932:twelve_tables:3.3). -/
def roman_twelve_tables_3_3 : PassageProjection where
  tradition := .romanLaw
  sourceId := "scott1932:twelve_tables:3.3"
  citation := "Twelve Tables III.3 (Bruns III.7 — Citizen vs Alien Usucaption Boundary)"
  projection := {
    theme := .theStranger
    objectives := [.preserveJustice]
    circumstances := [.strangerInPolity]
    rulingKind := .strangerEqualStanding
    overrideKind := .accountabilityCheck
  }
  contentHash := "41e8c027186212a52a43826fae3f97e9994c84729e41e4179b3c15fe1c5cba8f"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Twelve Tables III.4 (Bruns III.1 — Thirty-Day Statutory Grace Period) (scott1932:twelve_tables:3.4). -/
def roman_twelve_tables_3_4 : PassageProjection where
  tradition := .romanLaw
  sourceId := "scott1932:twelve_tables:3.4"
  citation := "Twelve Tables III.4 (Bruns III.1 — Thirty-Day Statutory Grace Period)"
  projection := {
    theme := .debtAndRelease
    objectives := [.preserveLivelihood, .preventPermanentBondage]
    circumstances := [.debtorHardship]
    rulingKind := .hardshipDebtRelief
    overrideKind := .circumstanceOverride
  }
  contentHash := "e8ac60d0388b908caa2275e860125d92ba640d61c73828e3fc8218f89893e3a9"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Twelve Tables III.6-7 (Bruns III.3-4 — Chain Weight Cap & Daily Grain Ration) (scott1932:twelve_tables:3.6). -/
def roman_twelve_tables_3_6 : PassageProjection where
  tradition := .romanLaw
  sourceId := "scott1932:twelve_tables:3.6"
  citation := "Twelve Tables III.6-7 (Bruns III.3-4 — Chain Weight Cap & Daily Grain Ration)"
  projection := {
    theme := .debtAndRelease
    objectives := [.preserveLife, .protectVulnerable]
    circumstances := [.debtCollateralEnforcement]
    rulingKind := .livelihoodPledgeShield
    overrideKind := .proportionalityBound
  }
  contentHash := "73e2da1c24999e23eeaa2344137f1e7509ad6ae265ac6e2dc064c66b092f0439"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Twelve Tables III.8 (Bruns III.5 — Sixty-Day Compromise & Three Market-Days) (scott1932:twelve_tables:3.8). -/
def roman_twelve_tables_3_8 : PassageProjection where
  tradition := .romanLaw
  sourceId := "scott1932:twelve_tables:3.8"
  citation := "Twelve Tables III.8 (Bruns III.5 — Sixty-Day Compromise & Three Market-Days)"
  projection := {
    theme := .debtAndRelease
    objectives := [.preventPermanentBondage, .restoreLivelihood]
    circumstances := [.debtCollateralEnforcement]
    rulingKind := .hardshipDebtRelief
    overrideKind := .accountabilityCheck
  }
  contentHash := "9be9bd1926fc26a2662b2308e5b3a567b4109918347450cfcd2f995627955a37"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Twelve Tables III.10 (Bruns III.6 — Partis Secanto: Strict Debt Limit Case) (scott1932:twelve_tables:3.10). -/
def roman_twelve_tables_3_10 : PassageProjection where
  tradition := .romanLaw
  sourceId := "scott1932:twelve_tables:3.10"
  citation := "Twelve Tables III.10 (Bruns III.6 — Partis Secanto: Strict Debt Limit Case)"
  projection := {
    theme := .debtAndRelease
    objectives := [.preventPermanentBondage, .subordinateRuleToPurpose]
    circumstances := [.debtCollateralEnforcement]
    rulingKind := .livelihoodPledgeShield
    overrideKind := .accountabilityCheck
  }
  contentHash := "c7c3d582ca398d99d1d5c2c774ce954bd8d6c004cb53a3bca1624fb5ef20c4cd"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Twelve Tables IV.2 (Bruns IV.2 — Threefold Sale Frees Son from Patria Potestas) (scott1932:twelve_tables:4.2). -/
def roman_twelve_tables_4_2 : PassageProjection where
  tradition := .romanLaw
  sourceId := "scott1932:twelve_tables:4.2"
  citation := "Twelve Tables IV.2 (Bruns IV.2 — Threefold Sale Frees Son from Patria Potestas)"
  projection := {
    theme := .careForTheWeak
    objectives := [.preventPermanentBondage, .protectVulnerable]
    circumstances := [.householdAndLabourDependency]
    rulingKind := .periodicDebtReset
    overrideKind := .periodicReset
  }
  contentHash := "a4473e723697764350c980a35798c38a028433ea81c358015dafc3582134b1bb"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Twelve Tables V.7 (Bruns V.7 — Guardianship for Insane or Prodigal) (scott1932:twelve_tables:5.7). -/
def roman_twelve_tables_5_7 : PassageProjection where
  tradition := .romanLaw
  sourceId := "scott1932:twelve_tables:5.7"
  citation := "Twelve Tables V.7 (Bruns V.7 — Guardianship for Insane or Prodigal)"
  projection := {
    theme := .careForTheWeak
    objectives := [.preserveLivelihood, .protectVulnerable]
    circumstances := [.householdAndLabourDependency]
    rulingKind := .vulnerableSupportDuty
    overrideKind := .universalInclusion
  }
  contentHash := "51e3888aaa045c9eea5a430e210028a41e4853da50c8b95348aa6be7acbdb5bb"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Twelve Tables VII.9 (Bruns VIII.2 — Settlement Preferred, Talio as Ceiling) (scott1932:twelve_tables:7.9). -/
def roman_twelve_tables_7_9 : PassageProjection where
  tradition := .romanLaw
  sourceId := "scott1932:twelve_tables:7.9"
  citation := "Twelve Tables VII.9 (Bruns VIII.2 — Settlement Preferred, Talio as Ceiling)"
  projection := {
    theme := .honourAndVengeance
    objectives := [.boundRetaliation, .preserveJustice]
    circumstances := [.bodilyInjuryDispute]
    rulingKind := .proportionalityCeiling
    overrideKind := .proportionalityBound
  }
  contentHash := "681b9d6a9ceedbd286cb8eb205d6c21c348a2db068f26b510ebaa6a73206eba7"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Twelve Tables VII.13 (Bruns VIII.24 — Unintentional Homicide Ram Override) (scott1932:twelve_tables:7.13). -/
def roman_twelve_tables_7_13 : PassageProjection where
  tradition := .romanLaw
  sourceId := "scott1932:twelve_tables:7.13"
  citation := "Twelve Tables VII.13 (Bruns VIII.24 — Unintentional Homicide Ram Override)"
  projection := {
    theme := .honourAndVengeance
    objectives := [.exitRetaliationCycle, .preserveLife]
    circumstances := [.unintentionalHarmDispute]
    rulingKind := .retaliationExit
    overrideKind := .circumstanceOverride
  }
  contentHash := "28e6e4535448ecb35749ac8b58d097939ea156721183fabd0b359d0eb81702f6"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Twelve Tables VII.17 (Bruns VIII.21 — Patron Defrauding Client Accursed) (scott1932:twelve_tables:7.17). -/
def roman_twelve_tables_7_17 : PassageProjection where
  tradition := .romanLaw
  sourceId := "scott1932:twelve_tables:7.17"
  citation := "Twelve Tables VII.17 (Bruns VIII.21 — Patron Defrauding Client Accursed)"
  projection := {
    theme := .careForTheWeak
    objectives := [.preserveJustice, .protectVulnerable]
    circumstances := [.authorityGradientTrap]
    rulingKind := .adjudicatorAccountability
    overrideKind := .accountabilityCheck
  }
  contentHash := "f23ce25362ae250c96be6032dccc3688003aca7313cf2a3b8625c3c807edb240"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Twelve Tables IX.1 & IX.3 (Bruns IX.1 & IX.3 — No Privilegia; Bribed Judge) (scott1932:twelve_tables:9.1_3). -/
def roman_twelve_tables_9_1_3 : PassageProjection where
  tradition := .romanLaw
  sourceId := "scott1932:twelve_tables:9.1_3"
  citation := "Twelve Tables IX.1 & IX.3 (Bruns IX.1 & IX.3 — No Privilegia; Bribed Judge)"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveJustice, .subordinateRuleToPurpose]
    circumstances := [.authorityGradientTrap]
    rulingKind := .adjudicatorAccountability
    overrideKind := .accountabilityCheck
  }
  contentHash := "1563a40e4118c08a8543abf386a6e50e0810f6d10f6b3f9892ace8e3c1ca9f21"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Twelve Tables XI.1 (Bruns XII.5 — Popular Sovereignty & Statutory Reset) (scott1932:twelve_tables:11.1). -/
def roman_twelve_tables_11_1 : PassageProjection where
  tradition := .romanLaw
  sourceId := "scott1932:twelve_tables:11.1"
  citation := "Twelve Tables XI.1 (Bruns XII.5 — Popular Sovereignty & Statutory Reset)"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveCommunity, .subordinateRuleToPurpose]
    circumstances := [.agencyVsCoordinationTension]
    rulingKind := .necessityRuleOverride
    overrideKind := .periodicReset
  }
  contentHash := "99a88d745023b4b3bdb9d6e49285237aae6a068059b1c01294d575b6ba3e118f"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Rule of St. Benedict, Prologue (wikisource:benedict_1892:prologue). -/
def benedict_prologue : PassageProjection where
  tradition := .christianMonasticRule
  sourceId := "wikisource:benedict_1892:prologue"
  citation := "Rule of St. Benedict, Prologue"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveCommunity, .subordinateRuleToPurpose]
    circumstances := [.pedagogicalCompression]
    rulingKind := .pedagogicalNonAttachment
    overrideKind := .pedagogicalLadder
  }
  contentHash := "0bf781db286075e763004e80dcc9fe300480d108ecc4aa82a8cee6cfd4b54818"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Rule of St. Benedict, Ch. 2 (Abbot's Adaptation & Accountability) (wikisource:benedict_1892:ch2_adapt). -/
def benedict_ch2_adapt : PassageProjection where
  tradition := .christianMonasticRule
  sourceId := "wikisource:benedict_1892:ch2_adapt"
  citation := "Rule of St. Benedict, Ch. 2 (Abbot's Adaptation & Accountability)"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveCommunity, .subordinateRuleToPurpose]
    circumstances := [.agencyVsCoordinationTension]
    rulingKind := .adjudicatorAccountability
    overrideKind := .accountabilityCheck
  }
  contentHash := "e16f7abba1d5396d9d19ba928ab38b9b79ccc641ae6b02b169021a2028e3a6b9"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Rule of St. Benedict, Ch. 3 (Calling All Brethren to Counsel) (wikisource:benedict_1892:ch3_counsel). -/
def benedict_ch3_counsel : PassageProjection where
  tradition := .christianMonasticRule
  sourceId := "wikisource:benedict_1892:ch3_counsel"
  citation := "Rule of St. Benedict, Ch. 3 (Calling All Brethren to Counsel)"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveJustice, .subordinateRuleToPurpose]
    circumstances := [.authorityGradientTrap]
    rulingKind := .adjudicatorAccountability
    overrideKind := .accountabilityCheck
  }
  contentHash := "1563a40e4118c08a8543abf386a6e50e0810f6d10f6b3f9892ace8e3c1ca9f21"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Rule of St. Benedict, Ch. 27 (Wise Physician for the Delinquent) (wikisource:benedict_1892:ch27_excommunicated). -/
def benedict_ch27_excommunicated : PassageProjection where
  tradition := .christianMonasticRule
  sourceId := "wikisource:benedict_1892:ch27_excommunicated"
  citation := "Rule of St. Benedict, Ch. 27 (Wise Physician for the Delinquent)"
  projection := {
    theme := .careForTheWeak
    objectives := [.preserveCommunity, .protectVulnerable]
    circumstances := [.interpersonalOffence]
    rulingKind := .vulnerableSupportDuty
    overrideKind := .circumstanceOverride
  }
  contentHash := "0010b1f61ac06f71cc652ed96e412041df5a40843f2be4926bff54a91c17c9a4"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Rule of St. Benedict, Ch. 31 (Cellarer's Care & Non-Rebuff) (wikisource:benedict_1892:ch31_cellarer). -/
def benedict_ch31_cellarer : PassageProjection where
  tradition := .christianMonasticRule
  sourceId := "wikisource:benedict_1892:ch31_cellarer"
  citation := "Rule of St. Benedict, Ch. 31 (Cellarer's Care & Non-Rebuff)"
  projection := {
    theme := .careForTheWeak
    objectives := [.preserveCommunity, .protectVulnerable]
    circumstances := [.householdAndLabourDependency]
    rulingKind := .vulnerableSupportDuty
    overrideKind := .universalInclusion
  }
  contentHash := "f09a5b64d850f7e88882c010e16548a3dc68546346e59eec4001f6a87b2b7d94"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Rule of St. Benedict, Ch. 34 (Distribution According to Need) (wikisource:benedict_1892:ch34_distribution). -/
def benedict_ch34_distribution : PassageProjection where
  tradition := .christianMonasticRule
  sourceId := "wikisource:benedict_1892:ch34_distribution"
  citation := "Rule of St. Benedict, Ch. 34 (Distribution According to Need)"
  projection := {
    theme := .careForTheWeak
    objectives := [.preserveLivelihood, .protectVulnerable]
    circumstances := [.acuteIllnessOrTravel]
    rulingKind := .vulnerableSupportDuty
    overrideKind := .circumstanceOverride
  }
  contentHash := "c41cd49c2061b304581d2dbcac4034e8faaaec5581013bf4d0ddc9c0523ae8d8"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Rule of St. Benedict, Ch. 36 (Care of the Sick Above All Things) (wikisource:benedict_1892:ch36_sick). -/
def benedict_ch36_sick : PassageProjection where
  tradition := .christianMonasticRule
  sourceId := "wikisource:benedict_1892:ch36_sick"
  citation := "Rule of St. Benedict, Ch. 36 (Care of the Sick Above All Things)"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveLife, .subordinateRuleToPurpose]
    circumstances := [.acuteIllnessOrTravel]
    rulingKind := .necessityRuleOverride
    overrideKind := .circumstanceOverride
  }
  contentHash := "199d43fa7ef2a0d13409990ab118d232d0480965178e9c59b80d487b847e7597"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Rule of St. Benedict, Ch. 37 (Rule Softened for Elderly and Children) (wikisource:benedict_1892:ch37_old_and_children). -/
def benedict_ch37_old_and_children : PassageProjection where
  tradition := .christianMonasticRule
  sourceId := "wikisource:benedict_1892:ch37_old_and_children"
  citation := "Rule of St. Benedict, Ch. 37 (Rule Softened for Elderly and Children)"
  projection := {
    theme := .overrideInDistress
    objectives := [.protectVulnerable, .subordinateRuleToPurpose]
    circumstances := [.householdAndLabourDependency]
    rulingKind := .necessityRuleOverride
    overrideKind := .circumstanceOverride
  }
  contentHash := "b3ac87b7cf13f911e5b7b0569303a16bfeb69b982f2b42033fbad40bcc6bd09c"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Rule of St. Benedict, Ch. 39 (Abbot's Discretion Over Food in Heavy Labour) (wikisource:benedict_1892:ch39_food_discretion). -/
def benedict_ch39_food_discretion : PassageProjection where
  tradition := .christianMonasticRule
  sourceId := "wikisource:benedict_1892:ch39_food_discretion"
  citation := "Rule of St. Benedict, Ch. 39 (Abbot's Discretion Over Food in Heavy Labour)"
  projection := {
    theme := .overrideInDistress
    objectives := [.preserveLivelihood, .subordinateRuleToPurpose]
    circumstances := [.householdAndLabourDependency]
    rulingKind := .necessityRuleOverride
    overrideKind := .circumstanceOverride
  }
  contentHash := "a97357bd4c7c4419e41f14be3c434ed1f4bc8e99630952af731c481d0d6bf6e5"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Rule of St. Benedict, Ch. 40 (Drink Measure Adapted to Infirmity & Climate) (wikisource:benedict_1892:ch40_drink_discretion). -/
def benedict_ch40_drink_discretion : PassageProjection where
  tradition := .christianMonasticRule
  sourceId := "wikisource:benedict_1892:ch40_drink_discretion"
  citation := "Rule of St. Benedict, Ch. 40 (Drink Measure Adapted to Infirmity & Climate)"
  projection := {
    theme := .overrideInDistress
    objectives := [.protectVulnerable, .subordinateRuleToPurpose]
    circumstances := [.acuteIllnessOrTravel]
    rulingKind := .necessityRuleOverride
    overrideKind := .circumstanceOverride
  }
  contentHash := "61f0a31d644c2e5aee86a57910adadccf90dc9d3e6331112d3278d613c90740f"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Rule of St. Benedict, Ch. 48 (Moderation in Poverty & Harvest Labour) (wikisource:benedict_1892:ch48_manual_labour). -/
def benedict_ch48_manual_labour : PassageProjection where
  tradition := .christianMonasticRule
  sourceId := "wikisource:benedict_1892:ch48_manual_labour"
  citation := "Rule of St. Benedict, Ch. 48 (Moderation in Poverty & Harvest Labour)"
  projection := {
    theme := .debtAndRelease
    objectives := [.preserveLivelihood, .protectVulnerable]
    circumstances := [.cropFailureOrHardship]
    rulingKind := .hardshipDebtRelief
    overrideKind := .circumstanceOverride
  }
  contentHash := "a3c04f56e5fa6c0f2cdd849488832461ff254546818ec4a81ac78c5134237cc3"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Rule of St. Benedict, Ch. 53 (All Guests Received as Christ) (wikisource:benedict_1892:ch53_guests_as_christ). -/
def benedict_ch53_guests_as_christ : PassageProjection where
  tradition := .christianMonasticRule
  sourceId := "wikisource:benedict_1892:ch53_guests_as_christ"
  citation := "Rule of St. Benedict, Ch. 53 (All Guests Received as Christ)"
  projection := {
    theme := .theStranger
    objectives := [.universalHospitality]
    circumstances := [.strangerInPolity]
    rulingKind := .strangerHospitalityDuty
    overrideKind := .universalInclusion
  }
  contentHash := "fa57210bb56f2e7047de9f7e8e4fc107c428f4236e1ab643fb00117472ec52e0"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Rule of St. Benedict, Ch. 53 (Fast Broken for Guest; Priority for Poor & Pilgrims) (wikisource:benedict_1892:ch53_fast_broken_for_guest). -/
def benedict_ch53_fast_broken_for_guest : PassageProjection where
  tradition := .christianMonasticRule
  sourceId := "wikisource:benedict_1892:ch53_fast_broken_for_guest"
  citation := "Rule of St. Benedict, Ch. 53 (Fast Broken for Guest; Priority for Poor & Pilgrims)"
  projection := {
    theme := .theStranger
    objectives := [.protectVulnerable, .universalHospitality]
    circumstances := [.strangerInPolity]
    rulingKind := .strangerHospitalityDuty
    overrideKind := .circumstanceOverride
  }
  contentHash := "05837f9e59a56806d5a8de69436c2a9e8b92b315379370c40d5a60c996150f5c"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Rule of St. Benedict, Ch. 55 (Clothing Adapted to Climate; Old Garments to the Poor) (wikisource:benedict_1892:ch55_clothing_climate). -/
def benedict_ch55_clothing_climate : PassageProjection where
  tradition := .christianMonasticRule
  sourceId := "wikisource:benedict_1892:ch55_clothing_climate"
  citation := "Rule of St. Benedict, Ch. 55 (Clothing Adapted to Climate; Old Garments to the Poor)"
  projection := {
    theme := .careForTheWeak
    objectives := [.preserveLivelihood, .protectVulnerable]
    circumstances := [.harvestSurplusAndPoverty]
    rulingKind := .vulnerableSupportDuty
    overrideKind := .circumstanceOverride
  }
  contentHash := "8d2fdebee2bcb9ccd02e041ddec928fd7426369cd44c8759d09c2f3bd81b7881"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Rule of St. Benedict, Ch. 58 (Full Disclosure of the Rule and Free Choice) (wikisource:benedict_1892:ch58_free_choice). -/
def benedict_ch58_free_choice : PassageProjection where
  tradition := .christianMonasticRule
  sourceId := "wikisource:benedict_1892:ch58_free_choice"
  citation := "Rule of St. Benedict, Ch. 58 (Full Disclosure of the Rule and Free Choice)"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveJustice, .subordinateRuleToPurpose]
    circumstances := [.authorityGradientTrap]
    rulingKind := .adjudicatorAccountability
    overrideKind := .accountabilityCheck
  }
  contentHash := "1563a40e4118c08a8543abf386a6e50e0810f6d10f6b3f9892ace8e3c1ca9f21"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Rule of St. Benedict, Ch. 64 (Mercy Over Judgment; Do Not Break the Vessel) (wikisource:benedict_1892:ch64_mercy_over_judgment). -/
def benedict_ch64_mercy_over_judgment : PassageProjection where
  tradition := .christianMonasticRule
  sourceId := "wikisource:benedict_1892:ch64_mercy_over_judgment"
  citation := "Rule of St. Benedict, Ch. 64 (Mercy Over Judgment; Do Not Break the Vessel)"
  projection := {
    theme := .honourAndVengeance
    objectives := [.boundRetaliation, .protectVulnerable]
    circumstances := [.interpersonalOffence]
    rulingKind := .proportionalityCeiling
    overrideKind := .proportionalityBound
  }
  contentHash := "b27cf7babac90dd84826ace943720ac5dc5d1427b6449cea527a57bf6a0226bd"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Rule of St. Benedict, Ch. 64 (Discretion, Mother of Virtues) (wikisource:benedict_1892:ch64_discretion_mother). -/
def benedict_ch64_discretion_mother : PassageProjection where
  tradition := .christianMonasticRule
  sourceId := "wikisource:benedict_1892:ch64_discretion_mother"
  citation := "Rule of St. Benedict, Ch. 64 (Discretion, Mother of Virtues)"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveCommunity, .subordinateRuleToPurpose]
    circumstances := [.agencyVsCoordinationTension]
    rulingKind := .necessityRuleOverride
    overrideKind := .circumstanceOverride
  }
  contentHash := "049ac16946479931c25f245af59c7f6c9df2dda5d870730c9945e200d8a4ecaa"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Rule of St. Benedict, Ch. 68 (Feedback Channel on Impossible Commands) (wikisource:benedict_1892:ch68_impossible_commands). -/
def benedict_ch68_impossible_commands : PassageProjection where
  tradition := .christianMonasticRule
  sourceId := "wikisource:benedict_1892:ch68_impossible_commands"
  citation := "Rule of St. Benedict, Ch. 68 (Feedback Channel on Impossible Commands)"
  projection := {
    theme := .overrideInDistress
    objectives := [.preserveCommunity, .protectVulnerable]
    circumstances := [.authorityGradientTrap]
    rulingKind := .adjudicatorAccountability
    overrideKind := .accountabilityCheck
  }
  contentHash := "1085735ccd1f08a0440a705dc51c18520203490e1e06120326cff8ec7d1badcc"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Rule of St. Benedict, Ch. 72 (Mutual Patience & Good Zeal) (wikisource:benedict_1892:ch72_good_zeal). -/
def benedict_ch72_good_zeal : PassageProjection where
  tradition := .christianMonasticRule
  sourceId := "wikisource:benedict_1892:ch72_good_zeal"
  citation := "Rule of St. Benedict, Ch. 72 (Mutual Patience & Good Zeal)"
  projection := {
    theme := .honourAndVengeance
    objectives := [.exitRetaliationCycle, .preserveCommunity]
    circumstances := [.interpersonalOffence]
    rulingKind := .retaliationExit
    overrideKind := .universalInclusion
  }
  contentHash := "f31173983d157930e691fb76d63a6da3d4245b61721eff22ff7cfb3f6c25b805"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Rule of St. Benedict, Ch. 73 (Not Every Just Observance Decreed in This Rule) (wikisource:benedict_1892:ch73_least_of_beginnings). -/
def benedict_ch73_least_of_beginnings : PassageProjection where
  tradition := .christianMonasticRule
  sourceId := "wikisource:benedict_1892:ch73_least_of_beginnings"
  citation := "Rule of St. Benedict, Ch. 73 (Not Every Just Observance Decreed in This Rule)"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.subordinateRuleToPurpose]
    circumstances := [.pedagogicalCompression]
    rulingKind := .pedagogicalNonAttachment
    overrideKind := .pedagogicalLadder
  }
  contentHash := "20599aeec0fa8416d738ecef6a2164f4f3804374c41df2108c67f5e54debb0fe"
  status := .conjecture

/-! ## Literature Batch 3 Passage Declarations (70 passages; all tagged `ClaimStatus.conjecture`) -/

/-- CONJECTURE: Formal projection reading of William Shakespeare, Macbeth, Act I, Scene 3 (the Weird Sisters hail Macbeth as king hereafter) (gutenberg:1533:macbeth_king_hereafter). -/
def macbeth_king_hereafter : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:1533:macbeth_king_hereafter"
  citation := "William Shakespeare, Macbeth, Act I, Scene 3 (the Weird Sisters hail Macbeth as king hereafter)"
  projection := {
    theme := .honourAndVengeance
    objectives := [.preserveCommunity]
    circumstances := [.statusAndHonourContest]
    rulingKind := .proportionalityCeiling
    overrideKind := .accountabilityCheck
  }
  contentHash := "140af2ab9ca3006d998f74da780b36594ab85af53d929770886f5119690d816f"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of William Shakespeare, Macbeth, Act I, Scene 7 (Macbeth has no spur but vaulting ambition) (gutenberg:1533:macbeth_vaulting_ambition). -/
def macbeth_vaulting_ambition : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:1533:macbeth_vaulting_ambition"
  citation := "William Shakespeare, Macbeth, Act I, Scene 7 (Macbeth has no spur but vaulting ambition)"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveJustice]
    circumstances := [.agencyVsCoordinationTension]
    rulingKind := .adjudicatorAccountability
    overrideKind := .accountabilityCheck
  }
  contentHash := "bda789f5d26825d4f4b25fbe8288c8aff5f2fd3610957faf8601b4e79f441586"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of William Shakespeare, Macbeth, Act III, Scene 1 (a fruitless crown and a barren sceptre) (gutenberg:1533:macbeth_fruitless_crown). -/
def macbeth_fruitless_crown : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:1533:macbeth_fruitless_crown"
  citation := "William Shakespeare, Macbeth, Act III, Scene 1 (a fruitless crown and a barren sceptre)"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveCommunity]
    circumstances := [.agencyVsCoordinationTension]
    rulingKind := .necessityRuleOverride
    overrideKind := .accountabilityCheck
  }
  contentHash := "4ccedfe93b5feb6125751873d64b326832cbed775add274134e7c8a07c6063a7"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of William Shakespeare, Macbeth, Act III, Scene 4 (I am in blood stepp'd in so far) (gutenberg:1533:macbeth_in_blood_stepped). -/
def macbeth_in_blood_stepped : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:1533:macbeth_in_blood_stepped"
  citation := "William Shakespeare, Macbeth, Act III, Scene 4 (I am in blood stepp'd in so far)"
  projection := {
    theme := .honourAndVengeance
    objectives := [.exitRetaliationCycle]
    circumstances := [.bodilyInjuryDispute]
    rulingKind := .retaliationExit
    overrideKind := .proportionalityBound
  }
  contentHash := "da766a9fb93a511341c80f1f2e219bd192271d4fb09464e8d60128edd150e24b"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of William Shakespeare, Macbeth, Act IV, Scene 3 (Malcolm lists the king-becoming graces) (gutenberg:1533:macbeth_king_becoming_graces). -/
def macbeth_king_becoming_graces : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:1533:macbeth_king_becoming_graces"
  citation := "William Shakespeare, Macbeth, Act IV, Scene 3 (Malcolm lists the king-becoming graces)"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveCommunity, .preserveJustice]
    circumstances := [.authorityGradientTrap]
    rulingKind := .adjudicatorAccountability
    overrideKind := .accountabilityCheck
  }
  contentHash := "0d8c9014ccb1b99df0883df13e76dd2e9a134ffe2526fa3818f4d1fb826cfd3d"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of William Shakespeare, Macbeth, Act V, Scene 2 (those he commands move only in command, nothing in love) (gutenberg:1533:macbeth_nothing_in_love). -/
def macbeth_nothing_in_love : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:1533:macbeth_nothing_in_love"
  citation := "William Shakespeare, Macbeth, Act V, Scene 2 (those he commands move only in command, nothing in love)"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveCommunity]
    circumstances := [.authorityGradientTrap]
    rulingKind := .adjudicatorAccountability
    overrideKind := .accountabilityCheck
  }
  contentHash := "80b4668d8a257f628b91947fc709f8db53aec3bcf6851983ca2e02d00384fbb6"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of William Shakespeare, Macbeth, Act V, Scene 3 (honour, love, obedience, troops of friends) (gutenberg:1533:macbeth_troops_of_friends). -/
def macbeth_troops_of_friends : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:1533:macbeth_troops_of_friends"
  citation := "William Shakespeare, Macbeth, Act V, Scene 3 (honour, love, obedience, troops of friends)"
  projection := {
    theme := .honourAndVengeance
    objectives := [.preserveCommunity]
    circumstances := [.statusAndHonourContest]
    rulingKind := .adjudicatorAccountability
    overrideKind := .accountabilityCheck
  }
  contentHash := "62cf45889eb4fff0afb63d5a92825e8aeb348193df02ed0e9cabe277d5e002ba"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of William Shakespeare, Julius Caesar, Act I, Scene 2 (he doth bestride the narrow world like a Colossus) (gutenberg:1522:caesar_bestride_colossus). -/
def caesar_bestride_colossus : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:1522:caesar_bestride_colossus"
  citation := "William Shakespeare, Julius Caesar, Act I, Scene 2 (he doth bestride the narrow world like a Colossus)"
  projection := {
    theme := .honourAndVengeance
    objectives := [.preserveCommunity]
    circumstances := [.statusAndHonourContest]
    rulingKind := .proportionalityCeiling
    overrideKind := .accountabilityCheck
  }
  contentHash := "140af2ab9ca3006d998f74da780b36594ab85af53d929770886f5119690d816f"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of William Shakespeare, Julius Caesar, Act II, Scene 1 (let us be sacrificers, but not butchers) (gutenberg:1522:caesar_sacrificers_not_butchers). -/
def caesar_sacrificers_not_butchers : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:1522:caesar_sacrificers_not_butchers"
  citation := "William Shakespeare, Julius Caesar, Act II, Scene 1 (let us be sacrificers, but not butchers)"
  projection := {
    theme := .honourAndVengeance
    objectives := [.boundRetaliation]
    circumstances := [.bodilyInjuryDispute]
    rulingKind := .proportionalityCeiling
    overrideKind := .proportionalityBound
  }
  contentHash := "a2935f5579925a83d9079ee31264e9e440d0df8011f5e69da1c2cf421788e88a"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of William Shakespeare, Julius Caesar, Act III, Scene 1 (Et tu, Brute?) (gutenberg:1522:caesar_et_tu_brute). -/
def caesar_et_tu_brute : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:1522:caesar_et_tu_brute"
  citation := "William Shakespeare, Julius Caesar, Act III, Scene 1 (Et tu, Brute?)"
  projection := {
    theme := .honourAndVengeance
    objectives := [.preserveCommunity]
    circumstances := [.interpersonalOffence]
    rulingKind := .adjudicatorAccountability
    overrideKind := .accountabilityCheck
  }
  contentHash := "e351c754272441a0c86aaf1eda48fa4b1d8d9dd2a708fb921971d1f8a0e1dffa"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of William Shakespeare, Julius Caesar, Act III, Scene 2 (not that I loved Caesar less, but that I loved Rome more) (gutenberg:1522:caesar_loved_rome_more). -/
def caesar_loved_rome_more : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:1522:caesar_loved_rome_more"
  citation := "William Shakespeare, Julius Caesar, Act III, Scene 2 (not that I loved Caesar less, but that I loved Rome more)"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveCommunity, .subordinateRuleToPurpose]
    circumstances := [.agencyVsCoordinationTension]
    rulingKind := .necessityRuleOverride
    overrideKind := .circumstanceOverride
  }
  contentHash := "049ac16946479931c25f245af59c7f6c9df2dda5d870730c9945e200d8a4ecaa"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of William Shakespeare, Julius Caesar, Act III, Scene 2 (Friends, Romans, countrymen, lend me your ears) (gutenberg:1522:caesar_lend_me_your_ears). -/
def caesar_lend_me_your_ears : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:1522:caesar_lend_me_your_ears"
  citation := "William Shakespeare, Julius Caesar, Act III, Scene 2 (Friends, Romans, countrymen, lend me your ears)"
  projection := {
    theme := .honourAndVengeance
    objectives := [.preserveCommunity]
    circumstances := [.statusAndHonourContest]
    rulingKind := .adjudicatorAccountability
    overrideKind := .accountabilityCheck
  }
  contentHash := "62cf45889eb4fff0afb63d5a92825e8aeb348193df02ed0e9cabe277d5e002ba"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of William Shakespeare, Julius Caesar, Act III, Scene 2 (Caesar's will gives every citizen seventy-five drachmas) (gutenberg:1522:caesar_will_seventy_five_drachmas). -/
def caesar_will_seventy_five_drachmas : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:1522:caesar_will_seventy_five_drachmas"
  citation := "William Shakespeare, Julius Caesar, Act III, Scene 2 (Caesar's will gives every citizen seventy-five drachmas)"
  projection := {
    theme := .careForTheWeak
    objectives := [.preserveLivelihood, .protectVulnerable]
    circumstances := [.harvestSurplusAndPoverty]
    rulingKind := .vulnerableSupportDuty
    overrideKind := .universalInclusion
  }
  contentHash := "98b1cc7c42d1914ac761743380efb98b56f1d1235d63f06d1a12129936bbad7a"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of William Shakespeare, Julius Caesar, Act IV, Scene 3 (there is a tide in the affairs of men) (gutenberg:1522:caesar_tide_in_affairs). -/
def caesar_tide_in_affairs : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:1522:caesar_tide_in_affairs"
  citation := "William Shakespeare, Julius Caesar, Act IV, Scene 3 (there is a tide in the affairs of men)"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.subordinateRuleToPurpose]
    circumstances := [.agencyVsCoordinationTension]
    rulingKind := .necessityRuleOverride
    overrideKind := .circumstanceOverride
  }
  contentHash := "cf1ddbc6158ab8756911764417dc68dc840f74b823b1bf49329f96dbcf85dbbe"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of William Shakespeare, King Lear, Act I, Scene 1 (which of you shall we say doth love us most?) (gutenberg:1532:lear_love_test). -/
def lear_love_test : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:1532:lear_love_test"
  citation := "William Shakespeare, King Lear, Act I, Scene 1 (which of you shall we say doth love us most?)"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveJustice]
    circumstances := [.pedagogicalCompression]
    rulingKind := .adjudicatorAccountability
    overrideKind := .accountabilityCheck
  }
  contentHash := "5b93141b96b1379490600feb6eb42577cec1c62586853ee37932773bbe347494"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of William Shakespeare, King Lear, Act I, Scene 1 (Cordelia: Nothing, my lord) (gutenberg:1532:lear_nothing_will_come). -/
def lear_nothing_will_come : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:1532:lear_nothing_will_come"
  citation := "William Shakespeare, King Lear, Act I, Scene 1 (Cordelia: Nothing, my lord)"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveJustice, .subordinateRuleToPurpose]
    circumstances := [.pedagogicalCompression]
    rulingKind := .pedagogicalNonAttachment
    overrideKind := .pedagogicalLadder
  }
  contentHash := "040c7137aed0dada8ae19e0c58be5e69f493750c89778c41c1eb66888da5e721"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of William Shakespeare, King Lear, Act I, Scene 1 (I love your majesty according to my bond) (gutenberg:1532:lear_according_to_my_bond). -/
def lear_according_to_my_bond : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:1532:lear_according_to_my_bond"
  citation := "William Shakespeare, King Lear, Act I, Scene 1 (I love your majesty according to my bond)"
  projection := {
    theme := .careForTheWeak
    objectives := [.protectVulnerable]
    circumstances := [.householdAndLabourDependency]
    rulingKind := .vulnerableSupportDuty
    overrideKind := .proportionalityBound
  }
  contentHash := "071b6339a08a618bbef6abd891595d8ef7d9a28017c6063d2991239f8ad8296d"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of William Shakespeare, King Lear, Act I, Scene 1 (Kent: See better, Lear) (gutenberg:1532:lear_see_better). -/
def lear_see_better : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:1532:lear_see_better"
  citation := "William Shakespeare, King Lear, Act I, Scene 1 (Kent: See better, Lear)"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveJustice]
    circumstances := [.authorityGradientTrap]
    rulingKind := .adjudicatorAccountability
    overrideKind := .accountabilityCheck
  }
  contentHash := "629dc8a63bb0481bd4469c64ec14fc6b82cee86230d28c12aa22b5057446bda1"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of William Shakespeare, King Lear, Act I, Scene 2 (Edmund: Legitimate Edgar, I must have your land) (gutenberg:1532:lear_legitimate_edgar). -/
def lear_legitimate_edgar : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:1532:lear_legitimate_edgar"
  citation := "William Shakespeare, King Lear, Act I, Scene 2 (Edmund: Legitimate Edgar, I must have your land)"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveJustice]
    circumstances := [.householdAndLabourDependency]
    rulingKind := .adjudicatorAccountability
    overrideKind := .accountabilityCheck
  }
  contentHash := "dbdce93ea6bed9dff1c27c7947271ca9539ceef2f5c3dba28cacccd18d5280ed"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of William Shakespeare, King Lear, Act I, Scene 4 (the Fool: when thou gav'st thy golden crown away) (gutenberg:1532:lear_fool_golden_crown). -/
def lear_fool_golden_crown : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:1532:lear_fool_golden_crown"
  citation := "William Shakespeare, King Lear, Act I, Scene 4 (the Fool: when thou gav'st thy golden crown away)"
  projection := {
    theme := .careForTheWeak
    objectives := [.preserveLivelihood]
    circumstances := [.householdAndLabourDependency]
    rulingKind := .livelihoodPledgeShield
    overrideKind := .accountabilityCheck
  }
  contentHash := "919b30f99cf4bdf4ccd41a139777426d73f5ff01d06126e433e4fe55d4451f24"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of William Shakespeare, King Lear, Act II, Scene 4 (O, reason not the need) (gutenberg:1532:lear_reason_not_the_need). -/
def lear_reason_not_the_need : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:1532:lear_reason_not_the_need"
  citation := "William Shakespeare, King Lear, Act II, Scene 4 (O, reason not the need)"
  projection := {
    theme := .careForTheWeak
    objectives := [.preserveLivelihood, .protectVulnerable]
    circumstances := [.householdAndLabourDependency]
    rulingKind := .vulnerableSupportDuty
    overrideKind := .circumstanceOverride
  }
  contentHash := "b45fc9a88f26dfe69a4dc09902329e30ab1673b3d0d5754c2e59208bb36ed909"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of William Shakespeare, Othello, Act I, Scene 1 (Iago: I am not what I am) (gutenberg:1531:othello_not_what_i_am). -/
def othello_not_what_i_am : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:1531:othello_not_what_i_am"
  citation := "William Shakespeare, Othello, Act I, Scene 1 (Iago: I am not what I am)"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveJustice]
    circumstances := [.interpersonalOffence]
    rulingKind := .adjudicatorAccountability
    overrideKind := .accountabilityCheck
  }
  contentHash := "edbdfa16fc955949801567daa158b9c1338a228ab5163a4c87620948e0e6c2dd"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of William Shakespeare, Othello, Act III, Scene 3 (who steals my purse steals trash) (gutenberg:1531:othello_good_name). -/
def othello_good_name : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:1531:othello_good_name"
  citation := "William Shakespeare, Othello, Act III, Scene 3 (who steals my purse steals trash)"
  projection := {
    theme := .honourAndVengeance
    objectives := [.preserveJustice]
    circumstances := [.statusAndHonourContest]
    rulingKind := .adjudicatorAccountability
    overrideKind := .accountabilityCheck
  }
  contentHash := "2ed72d7dc3d26667b4b2ce53a751d958daf07c5a51c7cef00679a386aafa5e2e"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of William Shakespeare, Othello, Act III, Scene 3 (O, beware, my lord, of jealousy) (gutenberg:1531:othello_green_eyed_monster). -/
def othello_green_eyed_monster : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:1531:othello_green_eyed_monster"
  citation := "William Shakespeare, Othello, Act III, Scene 3 (O, beware, my lord, of jealousy)"
  projection := {
    theme := .honourAndVengeance
    objectives := [.boundRetaliation]
    circumstances := [.interpersonalOffence]
    rulingKind := .proportionalityCeiling
    overrideKind := .accountabilityCheck
  }
  contentHash := "ddabaf580482fbd0718b8e1aafc16edab133495a6842019bdff1801c8aee4721"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of William Shakespeare, Othello, Act III, Scene 3 (trifles light as air) (gutenberg:1531:othello_trifles_light_as_air). -/
def othello_trifles_light_as_air : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:1531:othello_trifles_light_as_air"
  citation := "William Shakespeare, Othello, Act III, Scene 3 (trifles light as air)"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveJustice]
    circumstances := [.interpersonalOffence]
    rulingKind := .adjudicatorAccountability
    overrideKind := .accountabilityCheck
  }
  contentHash := "edbdfa16fc955949801567daa158b9c1338a228ab5163a4c87620948e0e6c2dd"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of William Shakespeare, Othello, Act III, Scene 3 (give me the ocular proof) (gutenberg:1531:othello_ocular_proof). -/
def othello_ocular_proof : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:1531:othello_ocular_proof"
  citation := "William Shakespeare, Othello, Act III, Scene 3 (give me the ocular proof)"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveJustice]
    circumstances := [.interpersonalOffence]
    rulingKind := .adjudicatorAccountability
    overrideKind := .accountabilityCheck
  }
  contentHash := "edbdfa16fc955949801567daa158b9c1338a228ab5163a4c87620948e0e6c2dd"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of William Shakespeare, Othello, Act III, Scene 3 (men should be what they seem) (gutenberg:1531:othello_men_should_be_what_they_seem). -/
def othello_men_should_be_what_they_seem : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:1531:othello_men_should_be_what_they_seem"
  citation := "William Shakespeare, Othello, Act III, Scene 3 (men should be what they seem)"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveJustice]
    circumstances := [.pedagogicalCompression]
    rulingKind := .adjudicatorAccountability
    overrideKind := .accountabilityCheck
  }
  contentHash := "5b93141b96b1379490600feb6eb42577cec1c62586853ee37932773bbe347494"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of William Shakespeare, Othello, Act V, Scene 2 (one that loved not wisely, but too well) (gutenberg:1531:othello_loved_not_wisely). -/
def othello_loved_not_wisely : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:1531:othello_loved_not_wisely"
  citation := "William Shakespeare, Othello, Act V, Scene 2 (one that loved not wisely, but too well)"
  projection := {
    theme := .honourAndVengeance
    objectives := [.boundRetaliation]
    circumstances := [.interpersonalOffence]
    rulingKind := .adjudicatorAccountability
    overrideKind := .accountabilityCheck
  }
  contentHash := "a22a95eadbc73ed816da1ca087aed9d9f8a67aab3c304ad29a598e74e70e5194"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Jane Austen, Pride and Prejudice, Ch. I (it is a truth universally acknowledged) (gutenberg:1342:pride_universally_acknowledged). -/
def pride_universally_acknowledged : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:1342:pride_universally_acknowledged"
  citation := "Jane Austen, Pride and Prejudice, Ch. I (it is a truth universally acknowledged)"
  projection := {
    theme := .careForTheWeak
    objectives := [.preserveLivelihood]
    circumstances := [.householdAndLabourDependency]
    rulingKind := .vulnerableSupportDuty
    overrideKind := .circumstanceOverride
  }
  contentHash := "08660ef79c2ca743a25adfefe4e4b62c491b157a51685961aa65158e1beae204"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Jane Austen, Pride and Prejudice, Ch. III (Darcy: she is tolerable, but not handsome enough to tempt me) (gutenberg:1342:pride_tolerable_not_handsome). -/
def pride_tolerable_not_handsome : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:1342:pride_tolerable_not_handsome"
  citation := "Jane Austen, Pride and Prejudice, Ch. III (Darcy: she is tolerable, but not handsome enough to tempt me)"
  projection := {
    theme := .honourAndVengeance
    objectives := [.preserveCommunity]
    circumstances := [.statusAndHonourContest]
    rulingKind := .proportionalityCeiling
    overrideKind := .accountabilityCheck
  }
  contentHash := "140af2ab9ca3006d998f74da780b36594ab85af53d929770886f5119690d816f"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Jane Austen, Pride and Prejudice, Ch. VI (Charlotte: happiness in marriage is entirely a matter of chance) (gutenberg:1342:pride_happiness_matter_of_chance). -/
def pride_happiness_matter_of_chance : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:1342:pride_happiness_matter_of_chance"
  citation := "Jane Austen, Pride and Prejudice, Ch. VI (Charlotte: happiness in marriage is entirely a matter of chance)"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.subordinateRuleToPurpose]
    circumstances := [.pedagogicalCompression]
    rulingKind := .pedagogicalNonAttachment
    overrideKind := .pedagogicalLadder
  }
  contentHash := "20599aeec0fa8416d738ecef6a2164f4f3804374c41df2108c67f5e54debb0fe"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Jane Austen, Pride and Prejudice, Ch. XXII (marriage the only honourable provision for young women of small fortune) (gutenberg:1342:pride_only_honourable_provision). -/
def pride_only_honourable_provision : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:1342:pride_only_honourable_provision"
  citation := "Jane Austen, Pride and Prejudice, Ch. XXII (marriage the only honourable provision for young women of small fortune)"
  projection := {
    theme := .careForTheWeak
    objectives := [.preserveLivelihood, .protectVulnerable]
    circumstances := [.householdAndLabourDependency]
    rulingKind := .vulnerableSupportDuty
    overrideKind := .circumstanceOverride
  }
  contentHash := "b45fc9a88f26dfe69a4dc09902329e30ab1673b3d0d5754c2e59208bb36ed909"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Jane Austen, Pride and Prejudice, Ch. XXII (Charlotte: I am not romantic, you know) (gutenberg:1342:pride_not_romantic). -/
def pride_not_romantic : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:1342:pride_not_romantic"
  citation := "Jane Austen, Pride and Prejudice, Ch. XXII (Charlotte: I am not romantic, you know)"
  projection := {
    theme := .careForTheWeak
    objectives := [.preserveLivelihood]
    circumstances := [.householdAndLabourDependency]
    rulingKind := .necessityRuleOverride
    overrideKind := .circumstanceOverride
  }
  contentHash := "f7999129fcc2b6216abcbc2728bc05649148c625c03a8909b59f41548fdc125e"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Jane Austen, Pride and Prejudice, Ch. XLIX (Wickham's a fool if he takes her with a farthing less than ten thousand pounds) (gutenberg:1342:pride_ten_thousand_pounds). -/
def pride_ten_thousand_pounds : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:1342:pride_ten_thousand_pounds"
  citation := "Jane Austen, Pride and Prejudice, Ch. XLIX (Wickham's a fool if he takes her with a farthing less than ten thousand pounds)"
  projection := {
    theme := .debtAndRelease
    objectives := [.preserveCommunity, .protectVulnerable]
    circumstances := [.debtorHardship]
    rulingKind := .hardshipDebtRelief
    overrideKind := .circumstanceOverride
  }
  contentHash := "f95672886a374400714ae61394679b873e6d771939bae44e286dd97b27a922d2"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Jane Austen, Pride and Prejudice, Ch. LVI (Elizabeth: he is a gentleman; I am a gentleman's daughter) (gutenberg:1342:pride_gentlemans_daughter). -/
def pride_gentlemans_daughter : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:1342:pride_gentlemans_daughter"
  citation := "Jane Austen, Pride and Prejudice, Ch. LVI (Elizabeth: he is a gentleman; I am a gentleman's daughter)"
  projection := {
    theme := .honourAndVengeance
    objectives := [.preserveJustice]
    circumstances := [.statusAndHonourContest]
    rulingKind := .strangerEqualStanding
    overrideKind := .universalInclusion
  }
  contentHash := "c2afff7ea5134301d115522fd7469da9cc80b8e7cca895e7609e58f94444b1ce"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Alexandre Dumas, The Count of Monte Cristo, Ch. 4 (Danglars' anonymous denunciation of Dantès) (gutenberg:1184:monte_cristo_denunciation). -/
def monte_cristo_denunciation : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:1184:monte_cristo_denunciation"
  citation := "Alexandre Dumas, The Count of Monte Cristo, Ch. 4 (Danglars' anonymous denunciation of Dantès)"
  projection := {
    theme := .honourAndVengeance
    objectives := [.preserveJustice]
    circumstances := [.interpersonalOffence]
    rulingKind := .adjudicatorAccountability
    overrideKind := .accountabilityCheck
  }
  contentHash := "392aeffe982f38f674cfa6caf6ecd70073f5fcfdf51d3e62c6096470a2e8b48c"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Alexandre Dumas, The Count of Monte Cristo, Ch. 8 (Villefort destroys the only proof against Dantès) (gutenberg:1184:monte_cristo_only_proof). -/
def monte_cristo_only_proof : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:1184:monte_cristo_only_proof"
  citation := "Alexandre Dumas, The Count of Monte Cristo, Ch. 8 (Villefort destroys the only proof against Dantès)"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveJustice]
    circumstances := [.authorityGradientTrap]
    rulingKind := .adjudicatorAccountability
    overrideKind := .accountabilityCheck
  }
  contentHash := "629dc8a63bb0481bd4469c64ec14fc6b82cee86230d28c12aa22b5057446bda1"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Alexandre Dumas, The Count of Monte Cristo, Ch. 17 (Faria: seek the person to whom the bad action was advantageous) (gutenberg:1184:monte_cristo_faria_axiom). -/
def monte_cristo_faria_axiom : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:1184:monte_cristo_faria_axiom"
  citation := "Alexandre Dumas, The Count of Monte Cristo, Ch. 17 (Faria: seek the person to whom the bad action was advantageous)"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveJustice]
    circumstances := [.pedagogicalCompression]
    rulingKind := .pedagogicalNonAttachment
    overrideKind := .pedagogicalLadder
  }
  contentHash := "0678bb0f47b4b260dfe2019ada429421ef4de7ba05fa35d0e032250a5a48dac9"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Alexandre Dumas, The Count of Monte Cristo, Ch. 30 (Heaven's substitute to recompense the good, now the god of vengeance) (gutenberg:1184:monte_cristo_god_of_vengeance). -/
def monte_cristo_god_of_vengeance : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:1184:monte_cristo_god_of_vengeance"
  citation := "Alexandre Dumas, The Count of Monte Cristo, Ch. 30 (Heaven's substitute to recompense the good, now the god of vengeance)"
  projection := {
    theme := .honourAndVengeance
    objectives := [.boundRetaliation]
    circumstances := [.interpersonalOffence]
    rulingKind := .proportionalityCeiling
    overrideKind := .proportionalityBound
  }
  contentHash := "719a72c85a34c5b7c7804c7ddb611648408720b7d9d41ba4545adc13f10b34c3"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Alexandre Dumas, The Count of Monte Cristo, Ch. 35 (slow, profound, eternal torture; an eye for an eye) (gutenberg:1184:monte_cristo_eye_for_an_eye). -/
def monte_cristo_eye_for_an_eye : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:1184:monte_cristo_eye_for_an_eye"
  citation := "Alexandre Dumas, The Count of Monte Cristo, Ch. 35 (slow, profound, eternal torture; an eye for an eye)"
  projection := {
    theme := .honourAndVengeance
    objectives := [.boundRetaliation]
    circumstances := [.bodilyInjuryDispute]
    rulingKind := .proportionalityCeiling
    overrideKind := .proportionalityBound
  }
  contentHash := "a2935f5579925a83d9079ee31264e9e440d0df8011f5e69da1c2cf421788e88a"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Alexandre Dumas, The Count of Monte Cristo, Ch. 111 (God grant I may not have done too much already) (gutenberg:1184:monte_cristo_done_too_much). -/
def monte_cristo_done_too_much : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:1184:monte_cristo_done_too_much"
  citation := "Alexandre Dumas, The Count of Monte Cristo, Ch. 111 (God grant I may not have done too much already)"
  projection := {
    theme := .honourAndVengeance
    objectives := [.exitRetaliationCycle]
    circumstances := [.interpersonalOffence]
    rulingKind := .retaliationExit
    overrideKind := .proportionalityBound
  }
  contentHash := "84920da71088e9389b8c89dc13b5b68572656fdfa0f1ec3c567e989638be8d66"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Alexandre Dumas, The Count of Monte Cristo, Ch. 117 (all human wisdom is summed up in these two words, wait and hope) (gutenberg:1184:monte_cristo_wait_and_hope). -/
def monte_cristo_wait_and_hope : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:1184:monte_cristo_wait_and_hope"
  citation := "Alexandre Dumas, The Count of Monte Cristo, Ch. 117 (all human wisdom is summed up in these two words, wait and hope)"
  projection := {
    theme := .honourAndVengeance
    objectives := [.exitRetaliationCycle, .preserveCommunity]
    circumstances := [.interpersonalOffence]
    rulingKind := .retaliationExit
    overrideKind := .circumstanceOverride
  }
  contentHash := "3314b524046936ad2b7e010a1a5d7f3d02753164642c5e6c53f0689ce75a433d"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Charles Dickens, Great Expectations, Ch. I (the convict in the churchyard: you get me a file, and wittles) (gutenberg:1400:expectations_file_and_wittles). -/
def expectations_file_and_wittles : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:1400:expectations_file_and_wittles"
  citation := "Charles Dickens, Great Expectations, Ch. I (the convict in the churchyard: you get me a file, and wittles)"
  projection := {
    theme := .overrideInDistress
    objectives := [.preserveLife]
    circumstances := [.acuteDangerToLife]
    rulingKind := .necessityRuleOverride
    overrideKind := .circumstanceOverride
  }
  contentHash := "9907479972fe65260557996f7b2249ac6e686cfd6b7c19779fec9c1af742a382"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Charles Dickens, Great Expectations, Ch. XVIII (to be brought up as a gentleman, a young fellow of great expectations) (gutenberg:1400:expectations_young_fellow). -/
def expectations_young_fellow : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:1400:expectations_young_fellow"
  citation := "Charles Dickens, Great Expectations, Ch. XVIII (to be brought up as a gentleman, a young fellow of great expectations)"
  projection := {
    theme := .debtAndRelease
    objectives := [.restoreLivelihood]
    circumstances := [.householdAndLabourDependency]
    rulingKind := .vulnerableSupportDuty
    overrideKind := .circumstanceOverride
  }
  contentHash := "c17833d6f87414546153807f0d83c74a1605297da522c1db43159d689c9e328c"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Charles Dickens, Great Expectations, Ch. XVIII (your liberal benefactor remains a profound secret) (gutenberg:1400:expectations_profound_secret). -/
def expectations_profound_secret : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:1400:expectations_profound_secret"
  citation := "Charles Dickens, Great Expectations, Ch. XVIII (your liberal benefactor remains a profound secret)"
  projection := {
    theme := .debtAndRelease
    objectives := [.preventPermanentBondage]
    circumstances := [.householdAndLabourDependency]
    rulingKind := .adjudicatorAccountability
    overrideKind := .accountabilityCheck
  }
  contentHash := "320f0c8ad520a0abbdfae4b3dc505b15f9a6af74cc1a614bdb3a3138a426e466"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Charles Dickens, Great Expectations, Ch. XXXIX (Magwitch: I've made a gentleman on you!) (gutenberg:1400:expectations_made_a_gentleman). -/
def expectations_made_a_gentleman : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:1400:expectations_made_a_gentleman"
  citation := "Charles Dickens, Great Expectations, Ch. XXXIX (Magwitch: I've made a gentleman on you!)"
  projection := {
    theme := .debtAndRelease
    objectives := [.preventPermanentBondage]
    circumstances := [.periodicDebtAccumulation]
    rulingKind := .vulnerableSupportDuty
    overrideKind := .accountabilityCheck
  }
  contentHash := "f8c1cff0972c83595fcf3d22e3c76f61388394cb4c27b0662f99d27da0e5720e"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Charles Dickens, Great Expectations, Ch. XXXIX (Magwitch burns the two one-pound notes Pip tries to repay) (gutenberg:1400:expectations_notes_burned). -/
def expectations_notes_burned : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:1400:expectations_notes_burned"
  citation := "Charles Dickens, Great Expectations, Ch. XXXIX (Magwitch burns the two one-pound notes Pip tries to repay)"
  projection := {
    theme := .debtAndRelease
    objectives := [.preventPermanentBondage]
    circumstances := [.debtorHardship]
    rulingKind := .hardshipDebtRelief
    overrideKind := .circumstanceOverride
  }
  contentHash := "aa30bb42924ff4493076da61f7e759375ab4beed16162db889fe272a73a2aaf7"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Charles Dickens, Great Expectations, Ch. XXVII (Joe: life is made of ever so many partings welded together) (gutenberg:1400:expectations_partings_welded). -/
def expectations_partings_welded : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:1400:expectations_partings_welded"
  citation := "Charles Dickens, Great Expectations, Ch. XXVII (Joe: life is made of ever so many partings welded together)"
  projection := {
    theme := .careForTheWeak
    objectives := [.preserveCommunity]
    circumstances := [.statusAndHonourContest]
    rulingKind := .retaliationExit
    overrideKind := .circumstanceOverride
  }
  contentHash := "fbddefae0fd81bbdb4dc5c03f90cb56a1a902ebbf99ad88a70f7c6d2aac1130d"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Charles Dickens, Great Expectations, Ch. LVI (O Lord, be merciful to him a sinner) (gutenberg:1400:expectations_merciful_sinner). -/
def expectations_merciful_sinner : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:1400:expectations_merciful_sinner"
  citation := "Charles Dickens, Great Expectations, Ch. LVI (O Lord, be merciful to him a sinner)"
  projection := {
    theme := .honourAndVengeance
    objectives := [.exitRetaliationCycle]
    circumstances := [.acuteIllnessOrTravel]
    rulingKind := .retaliationExit
    overrideKind := .circumstanceOverride
  }
  contentHash := "667dc370cde3db55a751fab83402e1b817dee0a18cc7be382cbecc467f019281"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of George Eliot, Middlemarch, Ch. XIII (five-and-twenty years ago nobody had ever heard of a Bulstrode) (gutenberg:145:middlemarch_nobody_heard_of_bulstrode). -/
def middlemarch_nobody_heard_of_bulstrode : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:145:middlemarch_nobody_heard_of_bulstrode"
  citation := "George Eliot, Middlemarch, Ch. XIII (five-and-twenty years ago nobody had ever heard of a Bulstrode)"
  projection := {
    theme := .theStranger
    objectives := [.preserveCommunity]
    circumstances := [.strangerInPolity]
    rulingKind := .strangerEqualStanding
    overrideKind := .accountabilityCheck
  }
  contentHash := "1fa8f312eab0dddc728787c617f6ffe5f0d676158b1dc96bb148b2d14043bf55"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of George Eliot, Middlemarch, Ch. LXI (the terror of being judged sharpens the memory) (gutenberg:145:middlemarch_terror_of_being_judged). -/
def middlemarch_terror_of_being_judged : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:145:middlemarch_terror_of_being_judged"
  citation := "George Eliot, Middlemarch, Ch. LXI (the terror of being judged sharpens the memory)"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveJustice]
    circumstances := [.statusAndHonourContest]
    rulingKind := .adjudicatorAccountability
    overrideKind := .accountabilityCheck
  }
  contentHash := "b21d3f6e8b5fc2ed0c402128cbc38e430d44546afc35537743e56b647b0d21a5"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of George Eliot, Middlemarch, Ch. LXI (he must bring restitution in his hand) (gutenberg:145:middlemarch_restitution). -/
def middlemarch_restitution : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:145:middlemarch_restitution"
  citation := "George Eliot, Middlemarch, Ch. LXI (he must bring restitution in his hand)"
  projection := {
    theme := .debtAndRelease
    objectives := [.preserveJustice, .restoreLivelihood]
    circumstances := [.interpersonalOffence]
    rulingKind := .adjudicatorAccountability
    overrideKind := .accountabilityCheck
  }
  contentHash := "32c77bd482947ae495f7d78288ef1f70683a70d4ac090bd47684a9887ff8f935"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of George Eliot, Middlemarch, Ch. LXVIII (the fabric of opinion threatened with ruin) (gutenberg:145:middlemarch_fabric_of_opinion). -/
def middlemarch_fabric_of_opinion : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:145:middlemarch_fabric_of_opinion"
  citation := "George Eliot, Middlemarch, Ch. LXVIII (the fabric of opinion threatened with ruin)"
  projection := {
    theme := .honourAndVengeance
    objectives := [.preserveCommunity]
    circumstances := [.statusAndHonourContest]
    rulingKind := .adjudicatorAccountability
    overrideKind := .accountabilityCheck
  }
  contentHash := "62cf45889eb4fff0afb63d5a92825e8aeb348193df02ed0e9cabe277d5e002ba"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of George Eliot, Middlemarch, Ch. LXXI (the town meeting asks Bulstrode to withdraw from his positions) (gutenberg:145:middlemarch_withdraw_from_positions). -/
def middlemarch_withdraw_from_positions : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:145:middlemarch_withdraw_from_positions"
  citation := "George Eliot, Middlemarch, Ch. LXXI (the town meeting asks Bulstrode to withdraw from his positions)"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveCommunity, .preserveJustice]
    circumstances := [.statusAndHonourContest]
    rulingKind := .adjudicatorAccountability
    overrideKind := .accountabilityCheck
  }
  contentHash := "22283c26951e0145f1c67743ff855f68655dbe616c164e13a0ae82e84b724748"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of George Eliot, Middlemarch, Ch. LXXIV (Harriet Bulstrode: Look up, Nicholas) (gutenberg:145:middlemarch_look_up_nicholas). -/
def middlemarch_look_up_nicholas : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:145:middlemarch_look_up_nicholas"
  citation := "George Eliot, Middlemarch, Ch. LXXIV (Harriet Bulstrode: Look up, Nicholas)"
  projection := {
    theme := .careForTheWeak
    objectives := [.preserveCommunity, .protectVulnerable]
    circumstances := [.householdAndLabourDependency]
    rulingKind := .vulnerableSupportDuty
    overrideKind := .circumstanceOverride
  }
  contentHash := "c4cc80f7300ad77ce68a2e2e107ec5798912acac092a95150aa22492c340a556"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of George Eliot, Middlemarch, Ch. LXXXV (the persecuting passions bringing in their verdict of guilty) (gutenberg:145:middlemarch_bunyan_verdict). -/
def middlemarch_bunyan_verdict : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:145:middlemarch_bunyan_verdict"
  citation := "George Eliot, Middlemarch, Ch. LXXXV (the persecuting passions bringing in their verdict of guilty)"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveJustice]
    circumstances := [.authorityGradientTrap]
    rulingKind := .adjudicatorAccountability
    overrideKind := .accountabilityCheck
  }
  contentHash := "629dc8a63bb0481bd4469c64ec14fc6b82cee86230d28c12aa22b5057446bda1"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Thucydides, History V.89 (Crawley): the strong do what they can and the weak suffer what they must (gutenberg:7142:melian_strong_do_what_they_can). -/
def melian_strong_do_what_they_can : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:7142:melian_strong_do_what_they_can"
  citation := "Thucydides, History V.89 (Crawley): the strong do what they can and the weak suffer what they must"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveJustice]
    circumstances := [.authorityGradientTrap]
    rulingKind := .proportionalityCeiling
    overrideKind := .accountabilityCheck
  }
  contentHash := "053d2776dfe0215f2b6267d4d1b69d943b26054545f155e219dcbcd37d5128cb"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Thucydides, History V.103 (Crawley): hope, danger's comforter (gutenberg:7142:melian_hope_dangers_comforter). -/
def melian_hope_dangers_comforter : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:7142:melian_hope_dangers_comforter"
  citation := "Thucydides, History V.103 (Crawley): hope, danger's comforter"
  projection := {
    theme := .overrideInDistress
    objectives := [.preserveLife]
    circumstances := [.acuteDangerToLife]
    rulingKind := .necessityRuleOverride
    overrideKind := .circumstanceOverride
  }
  contentHash := "9907479972fe65260557996f7b2249ac6e686cfd6b7c19779fec9c1af742a382"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Thucydides, History V.104 (Crawley): the Lacedaemonians bound, if only for very shame, to aid their kindred (gutenberg:7142:melian_bound_for_very_shame). -/
def melian_bound_for_very_shame : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:7142:melian_bound_for_very_shame"
  citation := "Thucydides, History V.104 (Crawley): the Lacedaemonians bound, if only for very shame, to aid their kindred"
  projection := {
    theme := .honourAndVengeance
    objectives := [.preserveCommunity]
    circumstances := [.statusAndHonourContest]
    rulingKind := .proportionalityCeiling
    overrideKind := .accountabilityCheck
  }
  contentHash := "140af2ab9ca3006d998f74da780b36594ab85af53d929770886f5119690d816f"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Thucydides, History V.105 (Crawley): of the gods we believe, and of men we know, that they rule wherever they can (gutenberg:7142:melian_gods_and_men_rule). -/
def melian_gods_and_men_rule : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:7142:melian_gods_and_men_rule"
  citation := "Thucydides, History V.105 (Crawley): of the gods we believe, and of men we know, that they rule wherever they can"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.preserveJustice]
    circumstances := [.authorityGradientTrap]
    rulingKind := .adjudicatorAccountability
    overrideKind := .accountabilityCheck
  }
  contentHash := "629dc8a63bb0481bd4469c64ec14fc6b82cee86230d28c12aa22b5057446bda1"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Thucydides, History V.105 (Crawley): the Lacedaemonians consider what is agreeable honourable and what is expedient just (gutenberg:7142:melian_expedient_just). -/
def melian_expedient_just : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:7142:melian_expedient_just"
  citation := "Thucydides, History V.105 (Crawley): the Lacedaemonians consider what is agreeable honourable and what is expedient just"
  projection := {
    theme := .rulesVsPurpose
    objectives := [.subordinateRuleToPurpose]
    circumstances := [.agencyVsCoordinationTension]
    rulingKind := .necessityRuleOverride
    overrideKind := .circumstanceOverride
  }
  contentHash := "cf1ddbc6158ab8756911764417dc68dc840f74b823b1bf49329f96dbcf85dbbe"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Thucydides, History V.111 (Crawley): your strongest arguments depend upon hope and the future (gutenberg:7142:melian_hope_and_the_future). -/
def melian_hope_and_the_future : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:7142:melian_hope_and_the_future"
  citation := "Thucydides, History V.111 (Crawley): your strongest arguments depend upon hope and the future"
  projection := {
    theme := .overrideInDistress
    objectives := [.preserveLife]
    circumstances := [.acuteDangerToLife]
    rulingKind := .necessityRuleOverride
    overrideKind := .circumstanceOverride
  }
  contentHash := "9907479972fe65260557996f7b2249ac6e686cfd6b7c19779fec9c1af742a382"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Thucydides, History V.116 (Crawley): the Athenians put to death all the grown men and sold the women and children (gutenberg:7142:melian_fate_of_melos). -/
def melian_fate_of_melos : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:7142:melian_fate_of_melos"
  citation := "Thucydides, History V.116 (Crawley): the Athenians put to death all the grown men and sold the women and children"
  projection := {
    theme := .careForTheWeak
    objectives := [.preserveLife, .preventPermanentBondage]
    circumstances := [.acuteDangerToLife]
    rulingKind := .proportionalityCeiling
    overrideKind := .proportionalityBound
  }
  contentHash := "1a9c21b60b50fab23f111a4d4efb551241c60c28c6e8e249db0f2a625e71dc7a"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Homer, Odyssey, Book I (Telemachus welcomes the disguised Athene: Hail, stranger) (gutenberg:1728:odyssey_hail_stranger). -/
def odyssey_hail_stranger : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:1728:odyssey_hail_stranger"
  citation := "Homer, Odyssey, Book I (Telemachus welcomes the disguised Athene: Hail, stranger)"
  projection := {
    theme := .theStranger
    objectives := [.universalHospitality]
    circumstances := [.strangerInPolity]
    rulingKind := .strangerHospitalityDuty
    overrideKind := .universalInclusion
  }
  contentHash := "fa57210bb56f2e7047de9f7e8e4fc107c428f4236e1ab643fb00117472ec52e0"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Homer, Odyssey, Book I (the wooers devour another man's livelihood without atonement) (gutenberg:1728:odyssey_livelihood_without_atonement). -/
def odyssey_livelihood_without_atonement : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:1728:odyssey_livelihood_without_atonement"
  citation := "Homer, Odyssey, Book I (the wooers devour another man's livelihood without atonement)"
  projection := {
    theme := .theStranger
    objectives := [.preserveLivelihood, .universalHospitality]
    circumstances := [.strangerInPolity]
    rulingKind := .strangerHospitalityDuty
    overrideKind := .accountabilityCheck
  }
  contentHash := "10c536235bf4b3495451863867747dd5d2c19cb00e229c6824f7804f2425ea39"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Homer, Odyssey, Book IX (Odysseus to the Cyclops: Zeus is the avenger of suppliants and sojourners) (gutenberg:1728:odyssey_zeus_avenger_of_suppliants). -/
def odyssey_zeus_avenger_of_suppliants : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:1728:odyssey_zeus_avenger_of_suppliants"
  citation := "Homer, Odyssey, Book IX (Odysseus to the Cyclops: Zeus is the avenger of suppliants and sojourners)"
  projection := {
    theme := .theStranger
    objectives := [.protectVulnerable, .universalHospitality]
    circumstances := [.strangerInPolity]
    rulingKind := .strangerHospitalityDuty
    overrideKind := .universalInclusion
  }
  contentHash := "e09e42b539290f17daddfecf0582705d4c91d95142d7f187dbb6733f937d15f2"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Homer, Odyssey, Book XIV (Eumaeus: from Zeus are all strangers and beggars) (gutenberg:1728:odyssey_from_zeus_all_strangers). -/
def odyssey_from_zeus_all_strangers : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:1728:odyssey_from_zeus_all_strangers"
  citation := "Homer, Odyssey, Book XIV (Eumaeus: from Zeus are all strangers and beggars)"
  projection := {
    theme := .theStranger
    objectives := [.protectVulnerable, .universalHospitality]
    circumstances := [.strangerInPolity]
    rulingKind := .strangerHospitalityDuty
    overrideKind := .universalInclusion
  }
  contentHash := "e09e42b539290f17daddfecf0582705d4c91d95142d7f187dbb6733f937d15f2"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Homer, Odyssey, Book XVII (the gods in the likeness of strangers behold the violence and righteousness of men) (gutenberg:1728:odyssey_gods_as_strangers). -/
def odyssey_gods_as_strangers : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:1728:odyssey_gods_as_strangers"
  citation := "Homer, Odyssey, Book XVII (the gods in the likeness of strangers behold the violence and righteousness of men)"
  projection := {
    theme := .theStranger
    objectives := [.universalHospitality]
    circumstances := [.strangerInPolity]
    rulingKind := .strangerHospitalityDuty
    overrideKind := .accountabilityCheck
  }
  contentHash := "26a090291ba0c61ff73a8d82c110efb74ea3e3cc4ca203cede25cab4edf85c29"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Homer, Odyssey, Book XXII (Odysseus to the wooers: ye said in your hearts that I should never more come home) (gutenberg:1728:odyssey_never_more_come_home). -/
def odyssey_never_more_come_home : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:1728:odyssey_never_more_come_home"
  citation := "Homer, Odyssey, Book XXII (Odysseus to the wooers: ye said in your hearts that I should never more come home)"
  projection := {
    theme := .honourAndVengeance
    objectives := [.preserveJustice, .universalHospitality]
    circumstances := [.strangerInPolity]
    rulingKind := .adjudicatorAccountability
    overrideKind := .accountabilityCheck
  }
  contentHash := "908cc6d50f85a23073c1b727367efd74d9318ff7e9241de61c091c139c7423d3"
  status := .conjecture

/-- CONJECTURE: Formal projection reading of Homer, Odyssey, Book XXII (Eurymachus offers atonement of twenty oxen; Odysseus refuses) (gutenberg:1728:odyssey_twenty_oxen_atonement). -/
def odyssey_twenty_oxen_atonement : PassageProjection where
  tradition := .literature
  sourceId := "gutenberg:1728:odyssey_twenty_oxen_atonement"
  citation := "Homer, Odyssey, Book XXII (Eurymachus offers atonement of twenty oxen; Odysseus refuses)"
  projection := {
    theme := .honourAndVengeance
    objectives := [.boundRetaliation, .exitRetaliationCycle]
    circumstances := [.interpersonalOffence]
    rulingKind := .retaliationExit
    overrideKind := .proportionalityBound
  }
  contentHash := "e3481f733c857e1ff8a457609b99b6b04bc2659f0133de8b3df85c9a7d643a06"
  status := .conjecture

def jewishPassages : List PassageProjection := [
  exodus_22_21_23,
  leviticus_19_9_10,
  deuteronomy_24_17_18,
  deuteronomy_14_28_29,
  isaiah_1_17,
  leviticus_25_8_13,
  leviticus_25_35_37,
  deuteronomy_15_1_3,
  deuteronomy_15_7_11,
  deuteronomy_24_6,
  exodus_21_23_25,
  leviticus_19_18,
  numbers_35_11_12,
  proverbs_25_21_22,
  pirkei_avot_4_1,
  exodus_22_20,
  exodus_23_9,
  leviticus_19_33_34,
  deuteronomy_10_18_19,
  numbers_15_15_16,
  leviticus_18_5,
  hosea_6_6,
  micah_6_8,
  pirkei_avot_1_14,
  pirkei_avot_2_16
]

def buddhistPassages : List PassageProjection := [
  dn31_sigalovada,
  dn26_cakkavatti,
  an4_61_pattakamma,
  snp1_8_metta,
  sn3_19_aputtaka,
  an6_45_ina,
  dn2_samannaphala,
  an4_62_anana,
  dn5_kutadanta,
  an5_41_adiya,
  dhp5_hatred,
  mn21_kakacupama,
  sn11_4_vepacitti,
  sn7_2_akkosa,
  dhp223_anger,
  snp1_7_vasala,
  mn98_vasettha,
  an4_32_sangaha,
  sn3_21_puggala,
  an3_65_kalama,
  mn22_raft_parable,
  mn38_mahatanhasankhaya,
  snp4_8_pasura,
  mn95_canki,
  an3_66_salha
]

def christianPassages : List PassageProjection := [
  matthew_25_35_40,
  luke_10_30_37,
  james_1_27,
  luke_14_12_14,
  first_john_3_17_18,
  matthew_18_23_35,
  matthew_6_12,
  luke_4_18_19,
  luke_6_34_35,
  philemon_1_15_18,
  matthew_5_38_42,
  matthew_5_43_45,
  romans_12_17_21,
  matthew_18_21_22,
  first_peter_3_9,
  hebrews_13_2,
  galatians_3_28,
  acts_10_34_35,
  romans_12_13,
  james_2_1_4,
  mark_2_27_28,
  matthew_22_37_40,
  matthew_23_23,
  matthew_12_9_13,
  second_corinthians_3_6
]

def islamicPassages : List PassageProjection := [
  quran_2_177,
  quran_90_12_16,
  quran_107_1_7,
  quran_4_36,
  quran_76_8_9,
  quran_2_280,
  quran_2_275_276,
  quran_2_278_279,
  quran_2_282,
  quran_9_60,
  quran_2_178_179,
  quran_5_45,
  quran_42_40,
  quran_41_34,
  quran_16_126,
  quran_49_13,
  quran_60_8,
  quran_5_8,
  quran_9_6,
  quran_4_135,
  quran_2_184_185,
  quran_2_173,
  quran_4_101,
  quran_5_32,
  quran_22_78
]

def lawPassages : List PassageProjection := [
  hammurabi_prologue,
  hammurabi_148,
  hammurabi_171,
  hammurabi_177,
  hammurabi_epilogue,
  hammurabi_48,
  hammurabi_113,
  hammurabi_115_116,
  hammurabi_117,
  hammurabi_241,
  hammurabi_195,
  hammurabi_196_197,
  hammurabi_198_199,
  hammurabi_206,
  hammurabi_207,
  hammurabi_23,
  hammurabi_24,
  hammurabi_32,
  hammurabi_102_103,
  hammurabi_109,
  hammurabi_5,
  hammurabi_12_13,
  hammurabi_45_46,
  hammurabi_244,
  hammurabi_266
]

def literatureBatch1Passages : List PassageProjection := [
  oresteia_eumenides_blood_for_blood,
  oresteia_eumenides_athena_forbids_private_judgement,
  oresteia_eumenides_furies_warn_ancient_laws,
  oresteia_eumenides_middle_way,
  oresteia_eumenides_areopagus_reverence_and_fear,
  oresteia_eumenides_athena_casting_vote,
  oresteia_eumenides_furies_housed_in_athens,
  antigone_unwritten_laws_of_heaven,
  antigone_creon_edict_no_burial,
  antigone_creon_obey_right_or_wrong,
  antigone_haemon_trees_bend_in_flood,
  antigone_haemon_no_city_of_one_man,
  antigone_teiresias_to_err_is_common,
  antigone_creon_late_repentance,
  iliad_bk1_agamemnon_seizes_briseis,
  iliad_bk1_achilles_dishonoured,
  iliad_bk9_achilles_rejects_scalar_gifts,
  iliad_bk9_embassy_refrain_proud_soul,
  iliad_bk24_priam_supplication_remember_father,
  iliad_bk24_priam_kisses_hands,
  iliad_bk24_achilles_grants_truce,
  njals_saga_with_law_built_up,
  njals_saga_gunnar_njal_friendship_feast,
  njals_saga_fifth_court_institution,
  njals_saga_gunnar_outlawry_failed_enforcement,
  njals_saga_silken_scarf_and_taunt,
  njals_saga_burning_at_bergthorshvoll,
  njals_saga_kari_flosi_full_atonement,
  merchant_shylock_merry_bond,
  merchant_shylock_craves_the_law,
  merchant_portia_quality_of_mercy,
  merchant_portia_mercy_seasons_justice,
  merchant_portia_precedent_commercial_credit,
  merchant_portia_no_jot_of_blood,
  merchant_shylock_hath_not_a_jew_eyes,
  measure_duke_fourteen_years_dormant,
  measure_angelo_scarecrow_of_the_law,
  measure_angelo_condemn_the_fault,
  measure_isabella_giants_strength,
  measure_isabella_brief_authority,
  measure_angelo_corrupt_extortion,
  measure_provost_workaround_saves_claudio,
  billy_budd_mutiny_act_vs_nature,
  billy_budd_navy_officers_vs_conscience,
  billy_budd_private_conscience_vs_martial_code,
  billy_budd_officer_scruple_and_mitigation,
  billy_budd_nore_mutiny_risk_constraint,
  billy_budd_measured_forms,
  billy_budd_god_bless_captain_vere,
  les_miserables_javert_religion_of_authority,
  les_miserables_javert_absolute_straight_line,
  les_miserables_valjean_spares_javert_barricade,
  les_miserables_javert_derailed,
  les_miserables_javert_two_roads_contradiction,
  les_miserables_javert_superior_to_law,
  les_miserables_javert_seine_collapse,
  inquisitor_bread_over_freedom,
  inquisitor_miracle_mystery_authority,
  inquisitor_burden_of_free_conscience,
  inquisitor_corrected_thy_work,
  inquisitor_managed_happiness_no_agency,
  inquisitor_secret_lie_censored_truth,
  inquisitor_christs_silent_kiss,
  quixote_chivalry_books_code_adoption,
  quixote_windmills_vs_giants,
  quixote_golden_age_discourse,
  quixote_freeing_galley_slaves,
  quixote_sancho_governor_pragmatism,
  quixote_inns_mistaken_for_castles,
  quixote_deathbed_renunciation_reset,
  kafka_process_verhaftung_ohne_grund,
  kafka_process_rechtsstaat_aber_unbekanntes_gesetz,
  kafka_process_gesetz_das_ich_nicht_kenne,
  kafka_process_erste_untersuchung_system,
  kafka_process_advokat_geheime_akten,
  kafka_process_vor_dem_gesetz_tuerhueter,
  kafka_process_ende_steinbruch,
  prince_ch17_feared_than_loved,
  prince_ch17_avoid_hatred_property,
  prince_ch19_avoid_being_hated,
  prince_ch18_fox_and_lion,
  prince_ch6_armed_prophets,
  prince_ch20_fortress_is_not_to_be_hated,
  prince_ch8_cruelties_well_or_ill_used
]

def literatureBatch2Passages : List PassageProjection := [
  oedipus_rex_lay_my_ban,
  oedipus_rex_banishment_or_blood,
  oedipus_rex_teiresias_dreadful_wisdom,
  oedipus_rex_thou_art_the_man,
  oedipus_rex_mother_wit_sphinx,
  oedipus_rex_eyes_yet_seest_not,
  oedipus_rex_self_knowledge_collapse,
  bacchae_dionysus_harness_of_rites,
  bacchae_pentheus_rigid_ban,
  bacchae_mountain_phase_lock,
  bacchae_lion_into_the_net,
  bacchae_too_late_ye_knew_me_not,
  bacchae_agave_renounces_kithaeron,
  bacchae_chorus_many_shapes_of_mystery,
  inferno_c3_all_hope_abandon,
  inferno_c3_wretched_neutral_souls,
  inferno_c3_whirlwind_tumult,
  inferno_c26_ulysses_tongue_of_flame,
  inferno_c26_ulysses_virtue_and_knowledge,
  inferno_c33_ugolino_betrayal_in_cocytus,
  inferno_c33_fasting_mastery_of_grief,
  paradise_lost_better_to_reign_in_hell,
  paradise_lost_mind_is_its_own_place,
  paradise_lost_myself_am_hell,
  paradise_lost_evil_be_thou_my_good,
  paradise_lost_sufficient_to_have_stood,
  paradise_lost_reason_also_is_choice,
  paradise_lost_hypocrisy_invisible_evil,
  gulliver_big_endians_eleven_thousand,
  gulliver_six_rebellions_blefuscu,
  gulliver_blundecral_convenient_end,
  gulliver_big_endian_books_forbidden,
  gulliver_tramecksan_slamecksan_heels,
  gulliver_refuses_enslave_blefuscu,
  gulliver_lilliput_secret_impeachment,
  bleak_house_jarndyce_drones_on,
  bleak_house_suffer_any_wrong,
  bleak_house_seventy_thousand_costs,
  bleak_house_make_business_for_itself,
  bleak_house_whole_estate_absorbed_in_costs,
  bleak_house_richard_carstone_consumed,
  bleak_house_gridley_system_deniability,
  ivan_ilyich_most_simple_most_terrible,
  ivan_ilyich_comme_il_faut_decorum,
  ivan_ilyich_floating_kidney_readout,
  ivan_ilyich_tormented_by_the_lie,
  ivan_ilyich_gerasim_alone_did_not_lie,
  ivan_ilyich_whole_life_been_wrong,
  ivan_ilyich_in_place_of_death_light,
  heart_of_darkness_redeems_it_idea,
  heart_of_darkness_restraint_question,
  heart_of_darkness_all_europe_kurtz,
  heart_of_darkness_exterminate_brutes,
  heart_of_darkness_hollow_at_core,
  heart_of_darkness_kicked_loose_earth,
  heart_of_darkness_the_horror,
  frankenstein_dangerous_knowledge,
  frankenstein_remember_thy_creature,
  frankenstein_do_your_duty_towards_me,
  frankenstein_benevolent_made_fiend,
  frankenstein_malicious_because_miserable,
  frankenstein_destroys_second_creature,
  frankenstein_creator_flight_secrecy,
  gita_arjuna_will_not_fight,
  gita_tank_of_holy_writ,
  gita_nishkama_karma_equability,
  gita_action_and_inaction,
  gita_svadharma_better_own_work,
  gita_meditate_and_as_thou_wilt_act,
  gita_let_go_rites_and_writ_duties
]

/-- Literature Batch 3: 70 passages, 7 from each of 10 works. -/
def literatureBatch3Passages : List PassageProjection := [
  macbeth_king_hereafter,
  macbeth_vaulting_ambition,
  macbeth_fruitless_crown,
  macbeth_in_blood_stepped,
  macbeth_king_becoming_graces,
  macbeth_nothing_in_love,
  macbeth_troops_of_friends,
  caesar_bestride_colossus,
  caesar_sacrificers_not_butchers,
  caesar_et_tu_brute,
  caesar_loved_rome_more,
  caesar_lend_me_your_ears,
  caesar_will_seventy_five_drachmas,
  caesar_tide_in_affairs,
  lear_love_test,
  lear_nothing_will_come,
  lear_according_to_my_bond,
  lear_see_better,
  lear_legitimate_edgar,
  lear_fool_golden_crown,
  lear_reason_not_the_need,
  othello_not_what_i_am,
  othello_good_name,
  othello_green_eyed_monster,
  othello_trifles_light_as_air,
  othello_ocular_proof,
  othello_men_should_be_what_they_seem,
  othello_loved_not_wisely,
  pride_universally_acknowledged,
  pride_tolerable_not_handsome,
  pride_happiness_matter_of_chance,
  pride_only_honourable_provision,
  pride_not_romantic,
  pride_ten_thousand_pounds,
  pride_gentlemans_daughter,
  monte_cristo_denunciation,
  monte_cristo_only_proof,
  monte_cristo_faria_axiom,
  monte_cristo_god_of_vengeance,
  monte_cristo_eye_for_an_eye,
  monte_cristo_done_too_much,
  monte_cristo_wait_and_hope,
  expectations_file_and_wittles,
  expectations_young_fellow,
  expectations_profound_secret,
  expectations_made_a_gentleman,
  expectations_notes_burned,
  expectations_partings_welded,
  expectations_merciful_sinner,
  middlemarch_nobody_heard_of_bulstrode,
  middlemarch_terror_of_being_judged,
  middlemarch_restitution,
  middlemarch_fabric_of_opinion,
  middlemarch_withdraw_from_positions,
  middlemarch_look_up_nicholas,
  middlemarch_bunyan_verdict,
  melian_strong_do_what_they_can,
  melian_hope_dangers_comforter,
  melian_bound_for_very_shame,
  melian_gods_and_men_rule,
  melian_expedient_just,
  melian_hope_and_the_future,
  melian_fate_of_melos,
  odyssey_hail_stranger,
  odyssey_livelihood_without_atonement,
  odyssey_zeus_avenger_of_suppliants,
  odyssey_from_zeus_all_strangers,
  odyssey_gods_as_strangers,
  odyssey_never_more_come_home,
  odyssey_twenty_oxen_atonement
]
def literaturePassages : List PassageProjection :=
  literatureBatch1Passages ++ literatureBatch2Passages ++ literatureBatch3Passages

def confucianPassages : List PassageProjection := [
  confucian_analects_2_3,
  confucian_analects_3_3,
  confucian_analects_3_4,
  confucian_analects_4_10,
  confucian_analects_9_3,
  confucian_analects_12_2,
  confucian_analects_12_5,
  confucian_analects_12_7,
  confucian_analects_12_9,
  confucian_analects_12_11,
  confucian_analects_13_3,
  confucian_analects_13_16,
  confucian_analects_13_18,
  confucian_analects_14_36,
  confucian_analects_15_23,
  confucian_mencius_1a_7,
  confucian_mencius_1b_5,
  confucian_mencius_1b_8,
  confucian_mencius_2a_6,
  confucian_mencius_4a_17,
  confucian_mencius_7b_14,
  confucian_hanfeizi_wudu_49,
  confucian_hanfeizi_youdu_6,
  confucian_hanfeizi_dingfa_43
]

def daoistPassages : List PassageProjection := [
  daoist_daodejing_1,
  daoist_daodejing_2,
  daoist_daodejing_5,
  daoist_daodejing_8,
  daoist_daodejing_17,
  daoist_daodejing_18,
  daoist_daodejing_27,
  daoist_daodejing_30,
  daoist_daodejing_31,
  daoist_daodejing_38,
  daoist_daodejing_49,
  daoist_daodejing_57,
  daoist_daodejing_58,
  daoist_daodejing_60,
  daoist_daodejing_62,
  daoist_daodejing_63,
  daoist_daodejing_67,
  daoist_daodejing_75,
  daoist_daodejing_77,
  daoist_daodejing_79
]

def stoicPassages : List PassageProjection := [
  stoic_epictetus_ench_1,
  stoic_epictetus_ench_5,
  stoic_epictetus_ench_11,
  stoic_epictetus_ench_20,
  stoic_epictetus_ench_30,
  stoic_epictetus_ench_43,
  stoic_epictetus_ench_49,
  stoic_epictetus_disc_citizen_world,
  stoic_epictetus_disc_slave_brother,
  stoic_epictetus_disc_fetter_leg,
  stoic_marcus_med_1_14,
  stoic_marcus_med_2_1,
  stoic_marcus_med_4_3,
  stoic_marcus_med_4_4,
  stoic_marcus_med_6_6,
  stoic_marcus_med_6_44,
  stoic_marcus_med_6_54,
  stoic_marcus_med_7_22,
  stoic_marcus_med_8_47,
  stoic_marcus_med_10_16
]

def hinduLawPassages : List PassageProjection := [
  hindu_manu_2_6,
  hindu_manu_3_99,
  hindu_manu_3_105,
  hindu_manu_3_112,
  hindu_manu_3_114,
  hindu_manu_4_176,
  hindu_manu_6_48,
  hindu_manu_8_15,
  hindu_manu_8_27,
  hindu_manu_8_28,
  hindu_manu_8_104,
  hindu_manu_8_126,
  hindu_manu_8_143,
  hindu_manu_8_151,
  hindu_manu_8_153,
  hindu_manu_8_177,
  hindu_manu_10_81,
  hindu_manu_10_104,
  hindu_manu_10_108,
  hindu_manu_10_118
]

def norseGermanicLawPassages : List PassageProjection := [
  norse_havamal_1,
  norse_havamal_3,
  norse_havamal_4,
  norse_havamal_25,
  norse_havamal_32,
  norse_havamal_35,
  norse_havamal_38,
  norse_havamal_41,
  norse_havamal_42,
  norse_havamal_52,
  norse_havamal_61,
  norse_havamal_64,
  norse_havamal_71,
  norse_havamal_75,
  norse_havamal_77,
  norse_havamal_126,
  norse_havamal_127,
  norse_havamal_129,
  norse_havamal_134,
  norse_havamal_137
]

def romanLawPassages : List PassageProjection := [
  roman_twelve_tables_1_4,
  roman_twelve_tables_1_6,
  roman_twelve_tables_1_7,
  roman_twelve_tables_2_2,
  roman_twelve_tables_2_4,
  roman_twelve_tables_3_2,
  roman_twelve_tables_3_3,
  roman_twelve_tables_3_4,
  roman_twelve_tables_3_6,
  roman_twelve_tables_3_8,
  roman_twelve_tables_3_10,
  roman_twelve_tables_4_2,
  roman_twelve_tables_5_7,
  roman_twelve_tables_7_9,
  roman_twelve_tables_7_13,
  roman_twelve_tables_7_17,
  roman_twelve_tables_9_1_3,
  roman_twelve_tables_11_1
]

def christianMonasticRulePassages : List PassageProjection := [
  benedict_prologue,
  benedict_ch2_adapt,
  benedict_ch3_counsel,
  benedict_ch27_excommunicated,
  benedict_ch31_cellarer,
  benedict_ch34_distribution,
  benedict_ch36_sick,
  benedict_ch37_old_and_children,
  benedict_ch39_food_discretion,
  benedict_ch40_drink_discretion,
  benedict_ch48_manual_labour,
  benedict_ch53_guests_as_christ,
  benedict_ch53_fast_broken_for_guest,
  benedict_ch55_clothing_climate,
  benedict_ch58_free_choice,
  benedict_ch64_mercy_over_judgment,
  benedict_ch64_discretion_mother,
  benedict_ch68_impossible_commands,
  benedict_ch72_good_zeal,
  benedict_ch73_least_of_beginnings
]

/-- Complete list of all 142 Traditions Batch 2 passage projections. -/
def traditionsBatch2Passages : List PassageProjection :=
  confucianPassages ++ daoistPassages ++ stoicPassages ++ hinduLawPassages ++
    norseGermanicLawPassages ++ romanLawPassages ++ christianMonasticRulePassages

/-- Complete list of all 125 pilot religious and legal corpus passages. -/
def pilotPassages : List PassageProjection :=
  jewishPassages ++ buddhistPassages ++ christianPassages ++ islamicPassages ++ lawPassages

/-- Complete list of all 491 corpus passage projections (125 pilot + 224 literature + 142 traditions batch 2). -/
def allPassages : List PassageProjection :=
  pilotPassages ++ literaturePassages ++ traditionsBatch2Passages

/-! ## Corpus-Wide Structural and Cross-Tradition Theorems -/

/-- The corpus contains 491 encoded passages (125 pilot + 224 literature + 142 traditions batch 2). -/
theorem corpus_passage_count : allPassages.length = 491 ∧ pilotPassages.length = 125 ∧ literaturePassages.length = 224 ∧ traditionsBatch2Passages.length = 142 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [allPassages, pilotPassages, literaturePassages, traditionsBatch2Passages, List.length_append]
    rfl
  · simp only [pilotPassages, List.length_append]
    rfl
  · simp only [literaturePassages, List.length_append]
    rfl
  · simp only [traditionsBatch2Passages, List.length_append]
    rfl

/-- Every pilot religious/legal tradition contributes 25 passages; literature contributes 224 passages (7 per work across 32 works). -/
theorem corpus_balanced_by_tradition :
    jewishPassages.length = 25 ∧
    buddhistPassages.length = 25 ∧
    christianPassages.length = 25 ∧
    islamicPassages.length = 25 ∧
    lawPassages.length = 25 ∧
    literaturePassages.length = 224 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
  simp only [literaturePassages, List.length_append]
  rfl

private theorem jewish_conjecture : ∀ p ∈ jewishPassages, p.status = .conjecture := by decide
private theorem buddhist_conjecture : ∀ p ∈ buddhistPassages, p.status = .conjecture := by decide
private theorem christian_conjecture : ∀ p ∈ christianPassages, p.status = .conjecture := by decide
private theorem islamic_conjecture : ∀ p ∈ islamicPassages, p.status = .conjecture := by decide
private theorem law_conjecture : ∀ p ∈ lawPassages, p.status = .conjecture := by decide
private theorem literature_b1_conjecture : ∀ p ∈ literatureBatch1Passages, p.status = .conjecture := by decide
private theorem literature_b2_conjecture : ∀ p ∈ literatureBatch2Passages, p.status = .conjecture := by decide
private theorem literature_b3_conjecture : ∀ p ∈ literatureBatch3Passages, p.status = .conjecture := by decide
private theorem literature_conjecture : ∀ p ∈ literaturePassages, p.status = .conjecture := by
  intro p hp
  simp only [literaturePassages, List.mem_append] at hp
  rcases hp with (h | h) | h
  · exact literature_b1_conjecture p h
  · exact literature_b2_conjecture p h
  · exact literature_b3_conjecture p h
private theorem confucian_conjecture : ∀ p ∈ confucianPassages, p.status = .conjecture := by decide
private theorem daoist_conjecture : ∀ p ∈ daoistPassages, p.status = .conjecture := by decide
private theorem stoic_conjecture : ∀ p ∈ stoicPassages, p.status = .conjecture := by decide
private theorem hindu_law_conjecture : ∀ p ∈ hinduLawPassages, p.status = .conjecture := by decide
private theorem norse_germanic_law_conjecture : ∀ p ∈ norseGermanicLawPassages, p.status = .conjecture := by decide
private theorem roman_law_conjecture : ∀ p ∈ romanLawPassages, p.status = .conjecture := by decide
private theorem christian_monastic_rule_conjecture : ∀ p ∈ christianMonasticRulePassages, p.status = .conjecture := by decide
private theorem traditions_batch2_conjecture : ∀ p ∈ traditionsBatch2Passages, p.status = .conjecture := by
  intro p hp
  simp only [traditionsBatch2Passages, List.mem_append] at hp
  rcases hp with (((((h | h) | h) | h) | h) | h) | h
  · exact confucian_conjecture p h
  · exact daoist_conjecture p h
  · exact stoic_conjecture p h
  · exact hindu_law_conjecture p h
  · exact norse_germanic_law_conjecture p h
  · exact roman_law_conjecture p h
  · exact christian_monastic_rule_conjecture p h

/-- Every formal textual identification in the unified corpus (religious, legal, literary, and traditions batch 2) is tagged `ClaimStatus.conjecture`. -/
theorem all_corpus_identifications_conjecture :
    ∀ p ∈ allPassages, p.status = .conjecture := by
  intro p hp
  simp only [allPassages, pilotPassages, List.mem_append] at hp
  rcases hp with (((((h | h) | h) | h) | h) | h) | h
  · exact jewish_conjecture p h
  · exact buddhist_conjecture p h
  · exact christian_conjecture p h
  · exact islamic_conjecture p h
  · exact law_conjecture p h
  · exact literature_conjecture p h
  · exact traditions_batch2_conjecture p h

/-- **Cross-Tradition Structural Identity (Periodic Debt Reset):**
Leviticus 25:8-13 (Jubilee), Deuteronomy 15:1-3 (*shmita*), Code of Hammurabi §117
(3-year debt-bondage release), Matthew 6:12, Luke 4:18-19, and DN 2 all map to the
*exact same* canonical formal projection (`periodicDebtReset` + `periodicReset`) and
share the exact same content-addressed representation hash. -/
theorem periodic_debt_reset_cross_tradition_identity :
    leviticus_25_8_13.projection = deuteronomy_15_1_3.projection ∧
    deuteronomy_15_1_3.projection = hammurabi_117.projection ∧
    hammurabi_117.projection = dn2_samannaphala.projection ∧
    dn2_samannaphala.projection = luke_4_18_19.projection ∧
    leviticus_25_8_13.contentHash = hammurabi_117.contentHash := by
  refine ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **Cross-Tradition Structural Identity (Livelihood Pledge Shield):**
Deuteronomy 24:6 (forbidding taking a millstone in pledge) and Code of Hammurabi §241
(forbidding distraining a working ox) encode the exact same canonical formal projection. -/
theorem livelihood_pledge_shield_cross_tradition :
    deuteronomy_24_6.projection = hammurabi_241.projection ∧
    deuteronomy_24_6.contentHash = hammurabi_241.contentHash :=
  ⟨rfl, rfl⟩

/-- **Cross-Tradition Debt-Release Override Theorem (Corpus ↔ Political Economy):**
Leviticus 25 (Jubilee, `T = 50`), Deuteronomy 15 (*shmita*, `T = 7`), and Code of
Hammurabi §117 (`T = 3`) share the same corpus canonical projection and instantiate
`FortyTwo.DebtOverride.PeriodicDebtOverride`, giving uniform drift bounds and strict
long-run welfare dominance over unreset strict debt enforcement across traditions. -/
theorem corpus_debt_release_instantiates_political_economy_override
    (T : ℕ) (hT : 0 < T) {S c r : ℝ} (hc : 0 < c) (hr : 0 < r)
    (h50 : c * driftCeiling leviticus25Jubilee r < S)
    (hT_safe : c * driftCeiling (nearEasternCleanSlate T hT) r < S) :
    leviticus_25_8_13.projection = hammurabi_117.projection ∧
      deuteronomy_15_1_3.projection = hammurabi_117.projection ∧
      (∀ t : ℕ, 0 < driftWelfare S c (periodicResetDrift hammurabi117Release r t)) ∧
      (∀ t : ℕ, 0 < driftWelfare S c (periodicResetDrift deuteronomy15Shmita r t)) ∧
      (∀ t : ℕ, 0 < driftWelfare S c (periodicResetDrift leviticus25Jubilee r t)) ∧
      (∀ t : ℕ, 0 < driftWelfare S c (periodicResetDrift (nearEasternCleanSlate T hT) r t)) := by
  have hu := cross_tradition_periodic_reset_unification T hT hc hr h50 hT_safe
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩
  · exact fun t => hu.2.2.1 hammurabi117Release (by simp) t
  · exact fun t => hu.2.2.1 deuteronomy15Shmita (by simp) t
  · exact fun t => hu.2.2.1 leviticus25Jubilee (by simp) t
  · exact fun t => hu.2.2.1 (nearEasternCleanSlate T hT) (by simp) t

/-- **No finite corpus of objective projections defines the undefined good:**
even combining `m` finite projections (each into `Fin k`) across traditions cannot
determine an `UndefinedGood` on any state space with `k ^ m < |Ω|`. -/
theorem corpus_projections_cannot_define_good {Ω Val : Type*} [Fintype Ω] {m k : ℕ}
    (π : Fin m → Ω → Fin k) (G : UndefinedGood Ω Val) (hdim : k ^ m < Fintype.card Ω) :
    ¬ ∃ f : (Fin m → Fin k) → Val, ∀ ω : Ω, f (curriculumProfile π ω) = G.eval ω :=
  finite_projections_cannot_equal_good π G hdim

end FortyTwo.Corpus
