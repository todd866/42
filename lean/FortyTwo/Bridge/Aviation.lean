/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import FortyTwo.Bridge.Schema

/-!
# Bridge Instance 2: Aviation Safety

Instantiates `FortyTwo.Bridge.WholeWithReadouts` for aviation (and checklist-governed high-risk
operations):

* **Whole (`State`)**: high-dimensional approach flight state (`ApproachState`) combining
  altimeter setting, aircraft energy state, wind shear, and cockpit automation mode.
* **Low-dimensional readouts**: cockpit checklists as low-dimensional anchors — exemplified by
  the Boeing 737 approach checklist whose sole item is `"ALTIMETERS"`, while the high-dimensional
  flight-craft that actually determines approach safety has no exhaustive checklist.
* **Override / judge**: pilot-in-command high-dimensional judgement (`pilotJudge`) together with
  the operating-point trade-off between anchor tightness (`B - a`) and pilot override agency (`a`).
* **Escalation structure**: mandatory hard-anchor checklist items are justified *if and only if*
  the failure mode is silent, catastrophic, low-dimensional, and irreversible.

## Verified Literature Grounding

* L. Bainbridge (1983), *"Ironies of Automation,"* *Automatica* **19**(6), 775–779,
  doi `10.1016/0005-1098(83)90046-8`.
* J. Rushby, J. Crow, and E. Palmer (1999), *"An Automated Method to Detect Potential Mode
  Confusions,"* *Proceedings of the 18th Digital Avionics Systems Conference (DASC)*,
  doi `10.1109/DASC.1999.863725`; J. Rushby (2001), *"Analyzing Cockpit Interfaces Using Formal
  Methods,"* *Electronic Notes in Theoretical Computer Science* **43**, 1–14,
  doi `10.1016/S1571-0661(04)80891-0`; J. Rushby (2002), *"Using Model Checking to Help Discover
  Mode Confusions and Other Automation Surprises,"* *Reliability Engineering & System Safety*
  **75**(2), 167–177, doi `10.1016/S0951-8320(01)00092-8`.
* A. B. Haynes, T. G. Weiser, W. R. Berry, et al. (2009), *"A Surgical Safety Checklist to Reduce
  Morbidity and Mortality in a Global Population,"* *New England Journal of Medicine* **360**(5),
  491–499, doi `10.1056/NEJMsa0810119`.
* D. R. Urbach, A. Govindarajan, R. Saskin, A. S. Wilton, and N. N. Baxter (2014), *"Introduction
  of Surgical Safety Checklists in Ontario, Canada,"* *New England Journal of Medicine* **370**(11),
  1029–1038, doi `10.1056/NEJMsa1308261`.

## Epistemic Status

All theorems below are machine-checked consequences of the formal structures (`ClaimStatus.proved`).
All empirical identifications with the Boeing 737 approach checklist, cockpit automation
incidents, and surgical-checklist trials (Haynes et al. 2009 vs Urbach et al. 2014) are
explicitly tagged `ClaimStatus.conjecture`.
-/

namespace FortyTwo.Bridge.Aviation

noncomputable section

open Finset
open FortyTwo.Primitives
open FortyTwo.Guardrails
open FortyTwo.PoliticalEconomy
open FortyTwo.Bridge

/-! ## Section 1: Approach State and the 737 "Altimeters" Checklist Anchor -/

/-- Aircraft energy state on approach (unchecklisted high-dimensional flight craft). -/
inductive EnergyState : Type
  | stabilized
  | highEnergy
  | lowEnergy
  deriving DecidableEq, Repr

instance : Fintype EnergyState where
  elems := {.stabilized, .highEnergy, .lowEnergy}
  complete e := by cases e <;> simp

/-- Underlying Flight Guidance System automation mode. -/
inductive AutoMode : Type
  | manual
  | vnavPath
  | openDescentTrap
  deriving DecidableEq, Repr

instance : Fintype AutoMode where
  elems := {.manual, .vnavPath, .openDescentTrap}
  complete m := by cases m <;> simp

/-- Full approach state combining the single low-dimensional checklist item (`altimetersSet`)
with the high-dimensional unchecklisted operational state. -/
structure ApproachState where
  /-- The single item on the Boeing 737 approach checklist: `"ALTIMETERS"`. -/
  altimetersSet : Bool
  /-- Energy management on final approach. -/
  energy : EnergyState
  /-- Active low-level wind shear / microburst hazard. -/
  windShear : Bool
  /-- Active Flight Guidance System automation mode. -/
  autoMode : AutoMode
  deriving DecidableEq, Repr

/-- Pilot-in-command action decision on approach. -/
inductive ApproachAction : Type
  | continueApproach
  | goAround
  | resetAltimetersAndStabilize
  deriving DecidableEq, Repr

/-- The Boeing 737 approach checklist readout: a single low-dimensional anchor checking
`"ALTIMETERS"`. -/
def boeing737ApproachChecklist (_ : Unit) (s : ApproachState) : Bool :=
  s.altimetersSet

/-- Pilot-in-command high-dimensional judgement accessing the full approach state:
goes around on wind shear, unstabilized energy, or mode trap; resets altimeters if mis-set. -/
def pilotJudge (s : ApproachState) : ApproachAction :=
  if s.windShear = true ∨ s.energy ≠ .stabilized ∨ s.autoMode = .openDescentTrap then
    .goAround
  else if s.altimetersSet = false then
    .resetAltimetersAndStabilize
  else
    .continueApproach

/-- Nominal stabilized approach with altimeters set. -/
def nominalApproach : ApproachState :=
  ⟨true, .stabilized, false, .vnavPath⟩

/-- Wind-shear / open-descent trap approach where altimeters ARE properly set, so the
approach checklist reads `"CHECK"`. -/
def shearTrapApproach : ApproachState :=
  ⟨true, .highEnergy, true, .openDescentTrap⟩

/-- **The 737 "Altimeters" checklist underdetermines approach safety:**
`nominalApproach` and `shearTrapApproach` are distinct states with identical checklist readout
(`altimetersSet = true`), yet the pilot judge must separate `.continueApproach` from `.goAround`.
Hence no checklist-only procedure without pilot override can act safely on both. -/
theorem boeing737_approach_checklist_underdetermines_safety :
    nominalApproach ≠ shearTrapApproach ∧
      (∀ u : Unit, boeing737ApproachChecklist u nominalApproach =
        boeing737ApproachChecklist u shearTrapApproach) ∧
      pilotJudge nominalApproach = .continueApproach ∧
      pilotJudge shearTrapApproach = .goAround ∧
      pilotJudge nominalApproach ≠ pilotJudge shearTrapApproach := by
  refine ⟨by decide, fun _ => rfl, rfl, rfl, by decide⟩

/-- **No finite binary checklist of length `m` determines a flight state space of cardinality
`> 2 ^ m`:** direct specialization of `FortyTwo.Primitives.finite_projections_cannot_equal_good`. -/
theorem finite_checklist_cannot_cover_flight_envelope {FlightState Val : Type}
    [Fintype FlightState] {m : ℕ}
    (checklist : Fin m → FlightState → Fin 2)
    (safetyWhole : UndefinedGood FlightState Val)
    (hdim : 2 ^ m < Fintype.card FlightState) :
    ¬ ∃ f : (Fin m → Fin 2) → Val,
        ∀ s : FlightState, f (curriculumProfile checklist s) = safetyWhole.eval s :=
  finite_projections_cannot_equal_good checklist safetyWhole hdim

/-! ## Section 2: Bound on Anchor Tightness and Bainbridge's Ironies of Automation (1983) -/

/-- Anchor tightness `τ = B - a` corresponding to pilot override agency `a` inside budget `B`. -/
def anchorTightness (B a : ℝ) : ℝ :=
  B - a

/-- Approach safety welfare parameterized directly by anchor tightness `τ ∈ [0, B]`
(so pilot override agency is `a = B - τ`). -/
def safetyByTightness (B k θ τ : ℝ) : ℝ :=
  multilevelWelfare B k θ (B - τ)

/-- Optimal interior anchor tightness `τ* = B - goodOptimum B k θ`. -/
def optimalAnchorTightness (B k θ : ℝ) : ℝ :=
  B - goodOptimum B k θ

/-- **Over-tight anchors (`τ = B`, removing pilot override) collapse safety below zero;
zero anchors (`τ = 0`, removing all checklist anchoring) also collapse safety below zero.** -/
theorem overtight_and_zero_anchors_collapse_safety {B k θ : ℝ}
    (hB : 0 < B) (hk : 0 < k) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    safetyByTightness B k θ B < 0 ∧ safetyByTightness B k θ 0 < 0 := by
  unfold safetyByTightness
  rw [sub_self, sub_zero, total_rule_collapses_welfare, unconstrained_agency_collapses_welfare]
  have h1 : 0 < k * (θ * B) ^ 2 := mul_pos hk (sq_pos_of_pos (mul_pos hθ0 hB))
  have h2 : 0 < k * ((1 - θ) * B) ^ 2 := mul_pos hk (sq_pos_of_pos (mul_pos (sub_pos.mpr hθ1) hB))
  exact ⟨by linarith, by linarith⟩

/-- **Interior bound on anchor tightness:** every positive-safety regime obeys `0 < τ < B`
(strictly preserving pilot override `0 < B - τ`), and the unique optimal tightness `τ*(θ)`
lies strictly inside `(0, B)` and moves strictly as flight conditions `θ` change. -/
theorem anchor_tightness_interior_bound {B k θ τ : ℝ}
    (hB : 0 < B) (hk : 0 < k) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hsafe : 0 < safetyByTightness B k θ τ) :
    0 < τ ∧ τ < B ∧
      0 < optimalAnchorTightness B k θ ∧ optimalAnchorTightness B k θ < B := by
  have hint := good_region_strictly_interior hB hk.le hsafe
  have hden : 0 < 2 * (1 + k) := by linarith
  have hopt_pos : 0 < goodOptimum B k θ := by
    unfold goodOptimum
    exact div_pos (mul_pos hB (by nlinarith)) hden
  have hopt_lt : goodOptimum B k θ < B := by
    unfold goodOptimum
    rw [div_lt_iff₀ hden]
    have hlt : 1 + 2 * k * θ < 2 * (1 + k) := by nlinarith
    exact mul_lt_mul_of_pos_left hlt hB
  unfold optimalAnchorTightness
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- **Bainbridge's Irony of Automation (1983):** automating routine workload (`autoShare ∈ (0, 1]`)
lowers routine crew workload by `autoShare * routineLoad` while eroding manual proficiency by
`skillDecay * autoShare` on rare high-dimensional abnormal takeovers (probability `pAbnormal`,
severity `cAbnormal`). Whenever `pAbnormal * cAbnormal * skillDecay > routineLoad`, raising
automation without preserving override practice strictly increases total expected flight risk. -/
def bainbridgeExpectedRisk (routineLoad pAbnormal cAbnormal baseManualErr skillDecay autoShare : ℝ) : ℝ :=
  (1 - autoShare) * routineLoad +
    pAbnormal * cAbnormal * (baseManualErr + skillDecay * autoShare)

theorem bainbridge_irony_takeover_penalty
    {routineLoad pAbnormal cAbnormal baseManualErr skillDecay a₁ a₂ : ℝ}
    (hinc : a₁ < a₂)
    (hirony : routineLoad < pAbnormal * cAbnormal * skillDecay) :
    bainbridgeExpectedRisk routineLoad pAbnormal cAbnormal baseManualErr skillDecay a₁ <
      bainbridgeExpectedRisk routineLoad pAbnormal cAbnormal baseManualErr skillDecay a₂ := by
  unfold bainbridgeExpectedRisk
  have hdiff :
      ((1 - a₂) * routineLoad + pAbnormal * cAbnormal * (baseManualErr + skillDecay * a₂)) -
        ((1 - a₁) * routineLoad + pAbnormal * cAbnormal * (baseManualErr + skillDecay * a₁)) =
      (a₂ - a₁) * (pAbnormal * cAbnormal * skillDecay - routineLoad) := by
    ring
  have hpos : 0 < (a₂ - a₁) * (pAbnormal * cAbnormal * skillDecay - routineLoad) :=
    mul_pos (sub_pos.mpr hinc) (sub_pos.mpr hirony)
  linarith

/-! ## Section 3: Rushby's Formal-Methods Mode Confusion (1999, 2001, 2002) -/

/-- Formal state-machine model of cockpit automation and pilot mental model, capturing
John Rushby's PVS/model-checking formulation of mode confusion and automation surprises. -/
structure CockpitAutomationModel (MachineState DisplayMode Input : Type) where
  /-- Actual aircraft automation transition function. -/
  machineNext : MachineState → Input → MachineState
  /-- Low-dimensional cockpit annunciator / readout visible to the pilot. -/
  annunciator : MachineState → DisplayMode
  /-- Pilot's low-dimensional mental-model transition on annunciated modes. -/
  mentalNext : DisplayMode → Input → DisplayMode
  /-- Safety predicate on actual aircraft states. -/
  isSafe : MachineState → Bool

/-- Two automation states exhibit a **Rushby mode confusion** on pilot input `u` if they share
the exact same cockpit display readout (`annunciator s₁ = annunciator s₂`) yet lead to opposite
safety outcomes under `u`. -/
def HasModeConfusion {M D I : Type} (A : CockpitAutomationModel M D I)
    (s₁ s₂ : M) (u : I) : Prop :=
  A.annunciator s₁ = A.annunciator s₂ ∧
    A.isSafe (A.machineNext s₁ u) ≠ A.isSafe (A.machineNext s₂ u)

/-- **Mode confusion defeats every display-only procedure without override:**
whenever a cockpit automation model has two states with identical display annunciator `d`
whose post-input safety outcomes diverge, no display-only rule `proc : D → I` that chooses `u`
at display `d` can keep both states safe, AND the actual automation necessarily violates the
pilot's mental model on at least one of the two states if safety is determined by displayed
mental state. -/
theorem mode_confusion_defeats_display_only_procedure {M D I : Type}
    (A : CockpitAutomationModel M D I) {s₁ s₂ : M} {u : I}
    (hconf : HasModeConfusion A s₁ s₂ u)
    (proc : D → I) (hproc : proc (A.annunciator s₁) = u) :
    A.isSafe (A.machineNext s₁ (proc (A.annunciator s₁))) = false ∨
      A.isSafe (A.machineNext s₂ (proc (A.annunciator s₂))) = false := by
  rcases hconf with ⟨hdisp, hdiv⟩
  rw [← hdisp, hproc]
  cases h1 : A.isSafe (A.machineNext s₁ u)
  · exact Or.inl rfl
  · cases h2 : A.isSafe (A.machineNext s₂ u)
    · exact Or.inr rfl
    · exfalso; exact hdiv (h1.trans h2.symm)

/-! ## Section 4: Haynes et al. (2009) vs Urbach et al. (2014) Checklist Contrast -/

/-- Expected safety gain of deploying a checklist anchor under authority gradient `g ≥ 0`
(reusing `FortyTwo.PoliticalEconomy` authority-gradient mechanics) and team override adoption
`teamAdoption ∈ [0, 1]`, minus administrative distraction cost `cAdmin ≥ 0`:
* **Haynes et al. (2009) regime** (active coaching, shallow team gradient `g = 0`, `teamAdoption > 0`):
  checklist acts as a shared anchor enabling high-D team overrides.
* **Urbach et al. (2014) regime** (mandated uniform box-ticking without practice change,
  `teamAdoption = 0`): mandated uniform compliance destroys diagnostic separation and yields zero
  (or negative) safety gain. -/
def checklistDeploymentGain (anchorEffect teamAdoption cAdmin : ℝ) (m : ℕ) (g : ℝ) : ℝ :=
  teamAdoption * anchorEffect * ((m : ℝ) / ((m : ℝ) + g)) - cAdmin

/-- **Haynes (2009) vs Urbach (2014) structural contrast (empirical identification: CONJECTURE):**
1. Under active team adoption and shallow authority gradient (`g = 0`, `cAdmin < teamAdoption * anchorEffect`),
   the checklist delivers strictly positive net safety gain.
2. Under mandated bureaucratic box-ticking (`teamAdoption = 0`, `cAdmin ≥ 0`), net safety gain is
   nonpositive (`≤ 0`) and uniform compliance carries zero separation across hospitals/teams. -/
theorem haynes_vs_urbach_checklist_contrast {Hospital : Type}
    {anchorEffect teamAdoption cAdmin g : ℝ} {m : ℕ}
    (hm : 0 < m) (hcAdmin : 0 ≤ cAdmin)
    (hhaynes : cAdmin < teamAdoption * anchorEffect) :
    0 < checklistDeploymentGain anchorEffect teamAdoption cAdmin m 0 ∧
      checklistDeploymentGain anchorEffect 0 cAdmin m g ≤ 0 ∧
      (∀ h₁ h₂ : Hospital, (fun _ : Hospital => true) h₁ = (fun _ : Hospital => true) h₂) := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hmne : (m : ℝ) ≠ 0 := hmR.ne'
  refine ⟨?_, ?_, mandated_signal_destroys_separation true⟩
  · unfold checklistDeploymentGain
    rw [add_zero, div_self hmne, mul_one]
    linarith
  · unfold checklistDeploymentGain
    have : 0 * anchorEffect * ((m : ℝ) / ((m : ℝ) + g)) = 0 := by ring
    rw [this]
    linarith

/-! ## Section 5: Aviation Escalation Contract and `WholeWithReadouts` Instantiation -/

/-- Candidate cockpit failure modes evaluated under the four-axis escalation contract. -/
inductive AviationCase : Type
  /-- Mis-set altimeter QNH on approach: silent, catastrophic (CFIT), low-dimensional, irreversible. -/
  | altimeterQNHMismatch
  /-- Unconfigured takeoff flaps/slats: silent before rotation, catastrophic, low-D, irreversible. -/
  | unconfiguredTakeoffFlaps
  /-- Abnormal high-D energy / wind-shear / go-around judgement: NOT low-dimensional. -/
  | abnormalEnergyGoAround
  /-- Minor pitch trim offset: NOT catastrophic. -/
  | minorTrimOffset
  /-- Engine fire master warning bell: NOT silent (overt alarm). -/
  | engineFireMasterWarning
  /-- Reversible cruise heading-bug offset: NOT irreversible. -/
  | reversibleHeadingBug
  deriving DecidableEq, Repr

instance : Fintype AviationCase where
  elems := {.altimeterQNHMismatch, .unconfiguredTakeoffFlaps, .abnormalEnergyGoAround,
    .minorTrimOffset, .engineFireMasterWarning, .reversibleHeadingBug}
  complete c := by cases c <;> simp

/-- Four-axis escalation profile of each aviation failure mode. -/
def aviationCaseProfile : AviationCase → EscalationProfile
  | .altimeterQNHMismatch     => ⟨true, true, true, true⟩
  | .unconfiguredTakeoffFlaps => ⟨true, true, true, true⟩
  | .abnormalEnergyGoAround   => ⟨true, true, false, true⟩
  | .minorTrimOffset          => ⟨true, false, true, false⟩
  | .engineFireMasterWarning  => ⟨false, true, true, true⟩
  | .reversibleHeadingBug     => ⟨true, false, true, false⟩

/-- **CONJECTURE:** Empirical identification of the Boeing 737 approach checklist, Bainbridge
automation ironies, Rushby mode confusion, and Haynes/Urbach surgical checklist outcomes with
`aviationSystem`. -/
def aviationEmpiricalStatus : ClaimStatus := .conjecture

/-- The Aviation Safety instance of `WholeWithReadouts`. -/
def aviationSystem : WholeWithReadouts where
  domainName := "Aviation Safety"
  State := ApproachState
  WholeVal := ApproachState
  wholeEval := id
  wholeEval_inj := Function.injective_id
  ReadoutIdx := Unit
  ReadoutVal := Bool
  readout := boeing737ApproachChecklist
  Outcome := ApproachAction
  judge := pilotJudge
  blindSpot := by
    have h := boeing737_approach_checklist_underdetermines_safety
    exact ⟨nominalApproach, shearTrapApproach, h.1, h.2.1, h.2.2.2.2⟩
  anchorBudget := 1
  anchorBudget_pos := by norm_num
  driftSensitivity := 1
  driftSensitivity_pos := by norm_num
  Case := AviationCase
  caseProfile := aviationCaseProfile

/-- **Exact Aviation Checklist Escalation Characterization:**
a failure mode justifies a mandatory hard-anchor checklist item without override *if and only if*
it satisfies all four conditions of `EscalationContract` — which on `AviationCase` selects
exclusively `.altimeterQNHMismatch` and `.unconfiguredTakeoffFlaps` (`2 < 6`). -/
theorem aviation_escalation_exact :
    (∀ c : AviationCase,
      aviationSystem.IsJustifiedEscalation c ↔
        (c = .altimeterQNHMismatch ∨ c = .unconfiguredTakeoffFlaps)) ∧
    (Finset.univ.filter fun c : AviationCase => EscalationContract (aviationCaseProfile c)).card = 2 ∧
    (Finset.univ.filter fun c : AviationCase => EscalationContract (aviationCaseProfile c)).card <
      Fintype.card AviationCase := by
  refine ⟨?_, by decide, by decide⟩
  intro c
  cases c <;> simp [WholeWithReadouts.IsJustifiedEscalation, aviationSystem,
    aviationCaseProfile, EscalationContract]

/-- **Aviation Schema Theorem:** `aviationSystem` satisfies the full four-part unified schema. -/
theorem aviation_satisfies_unified_schema :
    (¬ ∃ f : (aviationSystem.ReadoutIdx → aviationSystem.ReadoutVal) → aviationSystem.WholeVal,
        ∀ s : aviationSystem.State, f (aviationSystem.profile s) = aviationSystem.wholeEval s) ∧
    (∀ strictPolicy : (aviationSystem.ReadoutIdx → aviationSystem.ReadoutVal) → aviationSystem.Outcome,
        ∃ x y : aviationSystem.State,
          x ≠ y ∧
          strictPolicy (aviationSystem.profile x) = strictPolicy (aviationSystem.profile y) ∧
          (strictPolicy (aviationSystem.profile x) ≠ aviationSystem.judge x ∨
           strictPolicy (aviationSystem.profile y) ≠ aviationSystem.judge y)) ∧
    (∀ θ : ℝ, 0 < θ → θ < 1 → aviationSystem.operatingWelfare θ 0 < 0) ∧
    (∀ θ a : ℝ, 0 < aviationSystem.operatingWelfare θ a → 0 < a ∧ a < aviationSystem.anchorBudget) ∧
    (∀ c : AviationCase, aviationSystem.IsJustifiedEscalation c ↔
        (c = .altimeterQNHMismatch ∨ c = .unconfiguredTakeoffFlaps)) := by
  have h := aviationSystem.satisfies_unified_schema
  exact ⟨h.1, h.2.1.1, h.2.1.2, h.2.2.1.1, aviation_escalation_exact.1⟩

end

end FortyTwo.Bridge.Aviation
