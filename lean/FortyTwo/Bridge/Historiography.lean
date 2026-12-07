/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import FortyTwo.Bridge.Schema

/-!
# Bridge Instance 4: Historiography, Preservation Bias, and Performative Codes

Instantiates `FortyTwo.Bridge.WholeWithReadouts` for historiography and archival inference:

* **Whole (`State`)**: the full historical past (`PastState`) combining what leaves durable
  monumental/written traces with perishable, oral, or submerged coastal worlds.
* **Low-dimensional readouts**: surviving archives and chronicles as low-dimensional cuts of the
  past, filtered by a **Preservation Operator** (`PreservationOperator`, cf. the drowned-coast
  operator: what survives is *not* missing at random).
* **Override / judge**: critical historiographical & taphonomic reconstruction (`historianJudge`)
  that accounts for preservation bias, cross-examines multiple cuts under shallow authority
  gradient (`FortyTwo.PoliticalEconomy.shallow_gradient_recovers_structure`), and tracks
  institutional rule-lifecycle drift (`FortyTwo.PoliticalEconomy.ruleDriftGap`).
* **Escalation structure**: irreversible destruction or falsification of unique primary archives
  satisfies the exact four-axis escalation contract.

## Attribution to `nine-fourths`

Minimal definitions and theorems in Sections 2 and 3 below are ported with attribution from
`nine-fourths` (`v2026.12.07-42`, `lean/mathlib`):
* `PublicationSystem`, `IsCamera`, `IsEngine`, `isEngine_iff_not_isCamera`,
  `camera_not_both_selfFulfilling`, and `engine_of_two_selfFulfilling` from
  `Unification/Engine/Performativity.lean` — formalizing Donald MacKenzie (2006),
  *An Engine, Not a Camera* (MIT Press, doi `10.7551/mitpress/9780262134606.001.0001`).
* `Season`, `RuleSet`, `InstitutionalRegime`, and `single_season_archive_underdetermines_menu`
  from `Unification/Engine/GameChoice.lean`.

## Epistemic Status

All theorems below are machine-checked (`ClaimStatus.proved`). All empirical identifications
with archaeological coastal submergence, historical archives, and financial/economic
performativity are explicitly tagged `ClaimStatus.conjecture`.
-/

namespace FortyTwo.Bridge.Historiography

noncomputable section

open Finset
open FortyTwo.Primitives
open FortyTwo.Guardrails
open FortyTwo.PoliticalEconomy
open FortyTwo.Bridge

/-! ## Section 1: The Archive as a Biased Readout (The Drowned-Coast Preservation Operator) -/

/-- Two contrasting preservation strata in the historical/archaeological record:
durable highland/stone/monumental traces versus drowned-coast/perishable organic traces. -/
inductive PreservationStratum : Type
  | inlandMonument
  | drownedCoastPerishable
  deriving DecidableEq, Repr

/-- A **Preservation Operator** (cf. the drowned-coast operator) filters true historical counts
`trueCount s > 0` by stratum-dependent physical survival probability `survivalProb s ∈ [0, 1]`.
Because `survivalProb` depends on the stratum itself, missingness is *not* missing at random
(MNAR). -/
structure PreservationOperator where
  /-- True historical abundance of each stratum (`> 0`). -/
  trueInland : ℝ
  trueCoastal : ℝ
  trueInland_pos : 0 < trueInland
  trueCoastal_pos : 0 < trueCoastal
  /-- Survival probability of inland/monumental records (`∈ [0, 1]`). -/
  survInland : ℝ
  /-- Survival probability of drowned-coast/perishable records (`∈ [0, 1]`). -/
  survCoastal : ℝ
  survInland_nonneg : 0 ≤ survInland
  survCoastal_nonneg : 0 ≤ survCoastal

namespace PreservationOperator

/-- True historical share of inland/monumental sites in the past. -/
def trueInlandShare (P : PreservationOperator) : ℝ :=
  P.trueInland / (P.trueInland + P.trueCoastal)

/-- Surviving archival count of inland/monumental sites at sampling effort `effort > 0`. -/
def archivedInland (P : PreservationOperator) (effort : ℝ := 1) : ℝ :=
  effort * P.trueInland * P.survInland

/-- Surviving archival count of coastal/perishable sites at sampling effort `effort > 0`. -/
def archivedCoastal (P : PreservationOperator) (effort : ℝ := 1) : ℝ :=
  effort * P.trueCoastal * P.survCoastal

/-- Observed share of inland/monumental sites in the surviving archive. -/
def archivedInlandShare (P : PreservationOperator) (effort : ℝ := 1) : ℝ :=
  P.archivedInland effort / (P.archivedInland effort + P.archivedCoastal effort)

/-- **Not Missing At Random (Drowned-Coast Preservation Bias):**
whenever inland/monumental sites survive at a strictly higher rate than coastal/perishable
sites (`survCoastal < survInland`), the archive's observed inland share strictly over-estimates
the true historical inland share (`trueInlandShare < archivedInlandShare`). -/
theorem drowned_coast_preservation_bias (P : PreservationOperator)
    (hbias : P.survCoastal < P.survInland) :
    P.trueInlandShare < P.archivedInlandShare 1 := by
  have hI : 0 < P.trueInland := P.trueInland_pos
  have hC : 0 < P.trueCoastal := P.trueCoastal_pos
  have hsI : 0 < P.survInland := lt_of_le_of_lt P.survCoastal_nonneg hbias
  have hdenTrue : 0 < P.trueInland + P.trueCoastal := by linarith
  have hdenArch : 0 < 1 * P.trueInland * P.survInland + 1 * P.trueCoastal * P.survCoastal := by
    have h1 : 0 < 1 * P.trueInland * P.survInland := by nlinarith
    have h2 : 0 ≤ 1 * P.trueCoastal * P.survCoastal := by nlinarith [P.survCoastal_nonneg]
    linarith
  unfold trueInlandShare archivedInlandShare archivedInland archivedCoastal
  rw [div_lt_div_iff₀ hdenTrue hdenArch]
  have hdiff :
      1 * P.trueInland * P.survInland * (P.trueInland + P.trueCoastal) -
        P.trueInland * (1 * P.trueInland * P.survInland + 1 * P.trueCoastal * P.survCoastal) =
      P.trueInland * P.trueCoastal * (P.survInland - P.survCoastal) := by
    ring
  have hpos : 0 < P.trueInland * P.trueCoastal * (P.survInland - P.survCoastal) :=
    mul_pos (mul_pos hI hC) (sub_pos.mpr hbias)
  linarith

/-- **Complete Drowned-Coast Erasure:**
when coastal/perishable survival drops to `0` (`survCoastal = 0 < survInland`), the archive
reports `100%` inland monumental culture (`archivedInlandShare = 1`) even though the true
inland share is strictly less than `1` (regardless of how large the vanished coastal population
was). -/
theorem archive_as_whole_erases_drowned_coast (P : PreservationOperator)
    (hdrowned : P.survCoastal = 0) (hsI : 0 < P.survInland) :
    P.trueInlandShare < 1 ∧ P.archivedInlandShare 1 = 1 := by
  have hI : 0 < P.trueInland := P.trueInland_pos
  have hC : 0 < P.trueCoastal := P.trueCoastal_pos
  have hdenTrue : 0 < P.trueInland + P.trueCoastal := by linarith
  refine ⟨?_, ?_⟩
  · unfold trueInlandShare
    rw [div_lt_one hdenTrue]
    linarith
  · unfold archivedInlandShare archivedInland archivedCoastal
    rw [hdrowned, mul_zero, add_zero]
    have hne : 1 * P.trueInland * P.survInland ≠ 0 := by positivity
    exact div_self hne

/-- **Sampling harder within a biased archive never removes preservation bias:**
scaling archival excavation/digitization effort by any `effort > 0` leaves
`archivedInlandShare` identically unchanged; recovering the past requires an explicit
taphonomic/preservation override. -/
theorem archive_bias_invariant_under_sampling_effort (P : PreservationOperator)
    {effort : ℝ} (heff : 0 < effort) :
    P.archivedInlandShare effort = P.archivedInlandShare 1 := by
  unfold archivedInlandShare archivedInland archivedCoastal
  have heff_ne : effort ≠ 0 := heff.ne'
  have hnum : effort * P.trueInland * P.survInland = effort * (1 * P.trueInland * P.survInland) := by ring
  have hden : effort * P.trueInland * P.survInland + effort * P.trueCoastal * P.survCoastal =
      effort * (1 * P.trueInland * P.survInland + 1 * P.trueCoastal * P.survCoastal) := by ring
  rw [hden, hnum, mul_div_mul_left _ _ heff_ne]

end PreservationOperator

/-! ## Section 2: MacKenzie's *An Engine, Not a Camera* (2006)
(Ported with attribution from `nine-fourths/Unification/Engine/Performativity.lean`) -/

section PerformativityPort

/-- A publication / codification system pairing what each published historical/economic theory
predicts with what outcome is actually realized once agents observe it.
(Attributed to `nine-fourths/lean/mathlib/Unification/Engine/Performativity.lean`,
formalizing MacKenzie 2006, *An Engine, Not a Camera*, MIT Press.) -/
structure PublicationSystem (Theory Outcome : Type) where
  predict : Theory → Outcome
  realize : Theory → Outcome

namespace PublicationSystem

variable {Theory Outcome : Type}

/-- **Camera model (MacKenzie 2006):** the realized outcome does not depend on which theory
is published or codified. -/
def IsCamera (S : PublicationSystem Theory Outcome) : Prop :=
  ∀ T₁ T₂ : Theory, S.realize T₁ = S.realize T₂

/-- **Engine model (MacKenzie 2006):** the realized outcome depends on which theory is
published (performativity). -/
def IsEngine (S : PublicationSystem Theory Outcome) : Prop :=
  ∃ T₁ T₂ : Theory, S.realize T₁ ≠ S.realize T₂

/-- Camera and engine partition all publication systems.
(Attributed to `nine-fourths/lean/mathlib/Unification/Engine/Performativity.lean`.) -/
theorem isEngine_iff_not_isCamera (S : PublicationSystem Theory Outcome) :
    S.IsEngine ↔ ¬ S.IsCamera := by
  unfold IsEngine IsCamera
  constructor
  · rintro ⟨T₁, T₂, hne⟩ hcam
    exact hne (hcam T₁ T₂)
  · intro hnot
    by_contra hall
    apply hnot
    intro T₁ T₂
    by_contra hne
    exact hall ⟨T₁, T₂, hne⟩

def IsSelfFulfilling (S : PublicationSystem Theory Outcome) (T : Theory) : Prop :=
  S.realize T = S.predict T

def Incompatible (S : PublicationSystem Theory Outcome) (T₁ T₂ : Theory) : Prop :=
  S.predict T₁ ≠ S.predict T₂

/-- In a camera model, two incompatible theories cannot both be self-fulfilling.
(Attributed to `nine-fourths/lean/mathlib/Unification/Engine/Performativity.lean`.) -/
theorem camera_not_both_selfFulfilling (S : PublicationSystem Theory Outcome)
    (hcam : S.IsCamera) {T₁ T₂ : Theory} (hincomp : S.Incompatible T₁ T₂) :
    ¬ (S.IsSelfFulfilling T₁ ∧ S.IsSelfFulfilling T₂) := by
  rintro ⟨h₁, h₂⟩
  apply hincomp
  rw [← h₁, ← h₂]
  exact hcam T₁ T₂

/-- Conversely, whenever two incompatible theories are each self-fulfilling, the system is
necessarily an **engine**, never a camera.
(Attributed to `nine-fourths/lean/mathlib/Unification/Engine/Performativity.lean`.) -/
theorem engine_of_two_selfFulfilling (S : PublicationSystem Theory Outcome)
    {T₁ T₂ : Theory} (hincomp : S.Incompatible T₁ T₂)
    (h₁ : S.IsSelfFulfilling T₁) (h₂ : S.IsSelfFulfilling T₂) :
    S.IsEngine :=
  ⟨T₁, T₂, by rw [h₁, h₂]; exact hincomp⟩

end PublicationSystem

end PerformativityPort

/-! ## Section 3: Single-Season Archive Underdetermination
(Ported with attribution from `nine-fourths/Unification/Engine/GameChoice.lean`) -/

section GameChoicePort

/-- Two ecological seasons (`aggregation` vs `dispersal`).
(Attributed to `nine-fourths/lean/mathlib/Unification/Engine/GameChoice.lean`.) -/
inductive Season : Type
  | aggregation
  | dispersal
  deriving DecidableEq, Repr

/-- Two institutional rule sets (`hierarchical` vs `egalitarian`).
(Attributed to `nine-fourths/lean/mathlib/Unification/Engine/GameChoice.lean`.) -/
inductive RuleSet : Type
  | hierarchical
  | egalitarian
  deriving DecidableEq, Repr

/-- An institutional regime with a menu of known rule sets and a seasonal activation policy.
(Attributed to `nine-fourths/lean/mathlib/Unification/Engine/GameChoice.lean`.) -/
structure InstitutionalRegime where
  menu : Finset RuleSet
  policy : Season → RuleSet
  policy_mem : ∀ s, policy s ∈ menu

def fixedHierarchicalRegime : InstitutionalRegime where
  menu := {.hierarchical}
  policy := fun _ => .hierarchical
  policy_mem := fun _ => by simp

def switchingRegime : InstitutionalRegime where
  menu := {.hierarchical, .egalitarian}
  policy := fun | .aggregation => .hierarchical | .dispersal => .egalitarian
  policy_mem := fun s => by cases s <;> simp

/-- **Single-season archival cut underdetermines the institutional menu:**
when only the aggregation-season monumental site survives in the archive, a fixed-hierarchy
society and a seasonally switching society leave the exact same single-season trace despite
having strictly distinct institutional menus.
(Attributed to `nine-fourths/lean/mathlib/Unification/Engine/GameChoice.lean`.) -/
theorem single_season_archive_underdetermines_menu :
    fixedHierarchicalRegime.menu ≠ switchingRegime.menu ∧
      fixedHierarchicalRegime.policy .aggregation = switchingRegime.policy .aggregation := by
  refine ⟨?_, rfl⟩
  intro h
  have hmem : RuleSet.egalitarian ∈ fixedHierarchicalRegime.menu := by
    rw [h]; simp [switchingRegime]
  simp [fixedHierarchicalRegime] at hmem

end GameChoicePort

/-! ## Section 4: Dynamic Historiography — Rule-Lifecycle Drift and Authority-Gradient Stack -/

/-- **Dynamic Historiographical Drift & Chronicle Stack Theorem:**
reuses `FortyTwo.PoliticalEconomy`'s rule-lifecycle and layered-stack modules as the dynamic
instance of historiography:
1. A founding institutional code frozen at historical condition `θ₀` incurs strictly growing
   quadratic drift gap `ruleDriftGap B k θ₀ θ` as the society moves away from `θ₀`
   (`|θ₁ - θ₀| < |θ₂ - θ₀|`).
2. Cross-examining `m` archival cuts under a shallow authority gradient (`g = 0`) recovers the
   balanced historical structure (`authorityTarget y 0 = balancedMean y`), whereas steepening
   the official chronicle's authority gradient `g` strictly increases structural historiographical
   bias whenever the official chronicle disagrees with the balanced record (`y 0 ≠ balancedMean y`).
3. A layered evidentiary architecture (uncensored primary-source layer + high-D synthesis)
   strictly dominates both censoring inconvenient primary sources and trusting a single low-D
   chronicle cut (`layeredStack_strictly_dominates_both`). -/
theorem historiography_dynamic_lifecycle_and_stack
    {B k θ₀ θ₁ θ₂ g₁ g₂ withinVar betweenVar q cFP cFN eLow eHigh lam : ℝ} {m : ℕ}
    (hB : 0 < B) (hk : 0 < k) (hdrift : |θ₁ - θ₀| < |θ₂ - θ₀|)
    (hm : 0 < m) (y : Fin m → ℝ) (hg₁ : 0 ≤ g₁) (hg : g₁ < g₂)
    (hbias : y ⟨0, hm⟩ ≠ balancedMean y)
    (hbetween : 0 < betweenVar) (hlam : 0 < lam) (herr : eHigh < eLow)
    (hcost : 0 < (1 - q) * cFP + q * cFN) :
    ruleDriftGap B k θ₀ θ₁ < ruleDriftGap B k θ₀ θ₂ ∧
      authorityTarget y 0 = balancedMean y ∧
      |authorityTarget y g₁ - balancedMean y| < |authorityTarget y g₂ - balancedMean y| ∧
      combinedSystemLoss lam withinVar (verdictLoss q cFP cFN eHigh) <
        combinedSystemLoss lam (withinVar + betweenVar) (verdictLoss q cFP cFN eHigh) ∧
      combinedSystemLoss lam withinVar (verdictLoss q cFP cFN eHigh) <
        combinedSystemLoss lam withinVar (verdictLoss q cFP cFN eLow) := by
  have hstack := layeredStack_strictly_dominates_both (withinVar := withinVar) hbetween hlam herr hcost
  exact ⟨ruleDriftGap_strictMono_drift hB hk hdrift,
    shallow_gradient_recovers_structure hm y,
    bias_error_strictMono_gradient hm y hg₁ hg hbias,
    hstack.1, hstack.2⟩

/-! ## Section 5: `WholeWithReadouts` Instantiation for Historiography -/

/-- Underlying historical state pairing what survives in durable stone/written archives with
what is lost to coastal submergence, decay, or unrecorded oral/informal practice. -/
structure PastState where
  /-- What survives in the durable monumental/written archive (visible to the archive readout). -/
  survivingMonumentalTrace : RuleSet
  /-- Whether an extensive submerged coastal / perishable settlement existed alongside it. -/
  drownedCoastPresent : Bool
  /-- Whether seasonal or informal institutions existed outside the official chronicle. -/
  unrecordedSeasonalPractice : Bool
  deriving DecidableEq, Repr

/-- Historiographical reconstruction output. -/
inductive HistoricalReconstruction : Type
  | monocultureHierarchy
  | dualCoastalAndSeasonalWorld
  | egalitarianSettlement
  deriving DecidableEq, Repr

/-- The surviving archive as a low-dimensional readout: sees only `survivingMonumentalTrace`. -/
def archiveReadout (_ : Unit) (p : PastState) : RuleSet :=
  p.survivingMonumentalTrace

/-- High-dimensional historian / taphonomic judge accounting for both surviving monuments and
vanished coastal / seasonal strata. -/
def historianJudge (p : PastState) : HistoricalReconstruction :=
  if p.drownedCoastPresent = true ∨ p.unrecordedSeasonalPractice = true then
    .dualCoastalAndSeasonalWorld
  else match p.survivingMonumentalTrace with
    | .hierarchical => .monocultureHierarchy
    | .egalitarian => .egalitarianSettlement

/-- Past with only inland hierarchical monuments and no drowned coast. -/
def inlandOnlyPast : PastState :=
  ⟨.hierarchical, false, false⟩

/-- Past with identical inland hierarchical monuments PLUS a drowned coastal/seasonal world. -/
def drownedCoastPast : PastState :=
  ⟨.hierarchical, true, true⟩

theorem archive_readout_merges_drowned_coast_past :
    inlandOnlyPast ≠ drownedCoastPast ∧
      (∀ u : Unit, archiveReadout u inlandOnlyPast = archiveReadout u drownedCoastPast) ∧
      historianJudge inlandOnlyPast = .monocultureHierarchy ∧
      historianJudge drownedCoastPast = .dualCoastalAndSeasonalWorld ∧
      historianJudge inlandOnlyPast ≠ historianJudge drownedCoastPast := by
  refine ⟨by decide, fun _ => rfl, rfl, rfl, by decide⟩

/-- Historiographical / archival governance cases evaluated under the escalation contract. -/
inductive HistoriographyCase : Type
  /-- Silent, catastrophic, low-dimensional, irreversible destruction or tampering of a unique
  primary archive (breaking `AppendOnlyLog` preservation). -/
  | uniquePrimaryArchiveDestruction
  /-- Contested high-dimensional causal interpretation of an era (`lowDimensional = false`). -/
  | contestedCausalSynthesis
  /-- Minor chronological dating adjustment (`catastrophic = false`). -/
  | minorChronologyRevision
  /-- Publicly debated retraction with preserved copies (`silent = false`). -/
  | publicDebatedRetraction
  /-- Reversible catalogue reclassification (`irreversible = false`). -/
  | reversibleCatalogReclassification
  deriving DecidableEq, Repr

instance : Fintype HistoriographyCase where
  elems := {.uniquePrimaryArchiveDestruction, .contestedCausalSynthesis,
    .minorChronologyRevision, .publicDebatedRetraction, .reversibleCatalogReclassification}
  complete c := by cases c <;> simp

/-- Four-axis escalation profile of each archival/historiographical case. -/
def historiographyCaseProfile : HistoriographyCase → EscalationProfile
  | .uniquePrimaryArchiveDestruction   => ⟨true, true, true, true⟩
  | .contestedCausalSynthesis          => ⟨true, true, false, true⟩
  | .minorChronologyRevision           => ⟨true, false, true, false⟩
  | .publicDebatedRetraction           => ⟨false, true, true, true⟩
  | .reversibleCatalogReclassification => ⟨true, false, true, false⟩

/-- **CONJECTURE:** Empirical/historiographical identification of archaeological coastal
preservation bias, MacKenzie performativity, and rule-lifecycle drift with `historiographySystem`. -/
def historiographyEmpiricalStatus : ClaimStatus := .conjecture

/-- The Historiography instance of `WholeWithReadouts`. -/
def historiographySystem : WholeWithReadouts where
  domainName := "Historiography and Archives"
  State := PastState
  WholeVal := PastState
  wholeEval := id
  wholeEval_inj := Function.injective_id
  ReadoutIdx := Unit
  ReadoutVal := RuleSet
  readout := archiveReadout
  Outcome := HistoricalReconstruction
  judge := historianJudge
  blindSpot := by
    have h := archive_readout_merges_drowned_coast_past
    exact ⟨inlandOnlyPast, drownedCoastPast, h.1, h.2.1, h.2.2.2.2⟩
  anchorBudget := 1
  anchorBudget_pos := by norm_num
  driftSensitivity := 1
  driftSensitivity_pos := by norm_num
  Case := HistoriographyCase
  caseProfile := historiographyCaseProfile

/-- **Historiography Schema Theorem:** `historiographySystem` satisfies the full four-part
unified schema, selecting `.uniquePrimaryArchiveDestruction` as the sole justified hard
escalation (`1 < 5`). -/
theorem historiography_satisfies_unified_schema :
    (¬ ∃ f : (historiographySystem.ReadoutIdx → historiographySystem.ReadoutVal) →
          historiographySystem.WholeVal,
        ∀ s : historiographySystem.State,
          f (historiographySystem.profile s) = historiographySystem.wholeEval s) ∧
    (∀ strictPolicy : (historiographySystem.ReadoutIdx → historiographySystem.ReadoutVal) →
          historiographySystem.Outcome,
        ∃ x y : historiographySystem.State,
          x ≠ y ∧
          strictPolicy (historiographySystem.profile x) =
            strictPolicy (historiographySystem.profile y) ∧
          (strictPolicy (historiographySystem.profile x) ≠ historiographySystem.judge x ∨
           strictPolicy (historiographySystem.profile y) ≠ historiographySystem.judge y)) ∧
    (∀ θ : ℝ, 0 < θ → θ < 1 → historiographySystem.operatingWelfare θ 0 < 0) ∧
    (∀ θ a : ℝ, 0 < historiographySystem.operatingWelfare θ a →
        0 < a ∧ a < historiographySystem.anchorBudget) ∧
    (∀ c : HistoriographyCase,
        historiographySystem.IsJustifiedEscalation c ↔ c = .uniquePrimaryArchiveDestruction) := by
  have h := historiographySystem.satisfies_unified_schema
  refine ⟨h.1, h.2.1.1, h.2.1.2, h.2.2.1.1, ?_⟩
  intro c
  cases c <;> simp [WholeWithReadouts.IsJustifiedEscalation, historiographySystem,
    historiographyCaseProfile, EscalationContract]

end

end FortyTwo.Bridge.Historiography
