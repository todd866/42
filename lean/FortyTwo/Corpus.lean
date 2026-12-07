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
  deriving DecidableEq, Repr

/-- Parallel thematic axis across traditions. -/
inductive Theme : Type
  | careForTheWeak
  | debtAndRelease
  | honourAndVengeance
  | theStranger
  | rulesVsPurpose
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

def literaturePassages : List PassageProjection := [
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

/-- Complete list of all 125 pilot religious and legal corpus passages. -/
def pilotPassages : List PassageProjection :=
  jewishPassages ++ buddhistPassages ++ christianPassages ++ islamicPassages ++ lawPassages

/-- Complete list of all 209 corpus passage projections (125 pilot + 84 literature). -/
def allPassages : List PassageProjection :=
  pilotPassages ++ literaturePassages

/-! ## Corpus-Wide Structural and Cross-Tradition Theorems -/

/-- The corpus contains 209 encoded passages (125 pilot religious/legal + 84 literature). -/
theorem corpus_passage_count : allPassages.length = 209 ∧ pilotPassages.length = 125 ∧ literaturePassages.length = 84 := by
  refine ⟨?_, ?_, rfl⟩
  · simp only [allPassages, pilotPassages, List.length_append]
    rfl
  · simp only [pilotPassages, List.length_append]
    rfl

/-- Every pilot religious/legal tradition contributes 25 passages; literature contributes 84 passages (7 per work across 12 works). -/
theorem corpus_balanced_by_tradition :
    jewishPassages.length = 25 ∧
    buddhistPassages.length = 25 ∧
    christianPassages.length = 25 ∧
    islamicPassages.length = 25 ∧
    lawPassages.length = 25 ∧
    literaturePassages.length = 84 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem jewish_conjecture : ∀ p ∈ jewishPassages, p.status = .conjecture := by decide
private theorem buddhist_conjecture : ∀ p ∈ buddhistPassages, p.status = .conjecture := by decide
private theorem christian_conjecture : ∀ p ∈ christianPassages, p.status = .conjecture := by decide
private theorem islamic_conjecture : ∀ p ∈ islamicPassages, p.status = .conjecture := by decide
private theorem law_conjecture : ∀ p ∈ lawPassages, p.status = .conjecture := by decide
private theorem literature_conjecture : ∀ p ∈ literaturePassages, p.status = .conjecture := by decide

/-- Every formal textual identification in the unified corpus (religious, legal, and literary) is tagged `ClaimStatus.conjecture`. -/
theorem all_corpus_identifications_conjecture :
    ∀ p ∈ allPassages, p.status = .conjecture := by
  intro p hp
  simp only [allPassages, pilotPassages, List.mem_append] at hp
  rcases hp with ((((h | h) | h) | h) | h) | h
  · exact jewish_conjecture p h
  · exact buddhist_conjecture p h
  · exact christian_conjecture p h
  · exact islamic_conjecture p h
  · exact law_conjecture p h
  · exact literature_conjecture p h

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
