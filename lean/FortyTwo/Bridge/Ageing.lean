/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import FortyTwo.Bridge.Schema
import FortyTwo.Bridge.Immune

/-!
# Bridge Instance 6: Complex-Systems Ageing, Lagging Biomarkers, and Immunosenescence

Instantiates `FortyTwo.Bridge.WholeWithReadouts` for the complex-systems biology of ageing:

* **Whole (`State`)**: organismal physiological whole (`OrganismState`) characterized by
  multi-scale complexity across coupled timescales, physiological interaction networks, and
  homeostatic resilience reserve (Cohen et al. 2022; Lipsitz & Goldberger 1992; Costa,
  Goldberger & Peng 2002).
* **Low-dimensional readouts**: standard clinical biomarkers and single-scale physiological
  snapshots (`biomarkerReadout`), which act as buffered, **lagging readouts** of the underlying
  multi-scale whole.
* **Override / judge**: systems-geriatric / longitudinal functional assessment
  (`systemsGeriatricJudge`) integrating multi-scale variability and network resilience rather
  than relying solely on static biomarker thresholds.
* **Escalation structure**: silent, catastrophic, low-dimensional, irreversible organ-cascade
  tipping points satisfy the exact four-axis escalation contract.

## Main Results

1. **Multi-scale complexity vs. single-scale marker blindness**:
   * `single_scale_marker_misses_multiscale_loss`: two physiological profiles (a healthy
     multi-scale profile and a degraded coarse-scale profile, mirroring Costa et al. 2002's
     contrast between healthy physiological dynamics and white noise) share the exact same
     fine-scale marker at scale `0` while differing strictly in total multi-scale complexity.
2. **Lagging biomarker dynamics (`bufferedMarker`)**:
   * `lagging_marker_overestimates_declining_whole`: whenever true organismal complexity `C`
     declines strictly over time (`∀ t, C (t + 1) < C t`), any exponentially buffered clinical
     biomarker `M (t + 1) = (1 - α) * M t + α * C (t + 1)` (`0 < α < 1`, `M 0 = C 0`) strictly
     overestimates true health (`C t < M t`) at every step `t ≥ 1`.
   * `lagging_marker_false_reassurance_at_threshold`: constructs explicit threshold-crossing
     regimes where the true whole has already crossed into fragility (`C t < θ_crit`) while
     the lagging biomarker still reads in the normal range (`θ_crit ≤ M t`).
   * `treating_marker_at_expense_of_resilience_worsens_whole`: intervening strictly to push a
     lagging marker toward a reference target at the expense of coupled network resilience
     improves the marker readout while strictly reducing true multi-scale health.
3. **Link to the Immune Addendum — Immunosenescence on Both Sides of the Synapse (CONJECTURE)**:
   * `immunosenescence_two_sided_degradation`: models an ageing immune synapse where *both*
     the effector T cell's readout dimension (`dEffector`) and the healthy target cell's
     multi-scale complexity (`dHealthy`) decline; proves simultaneous worsening of the
     uncensored discrimination error floor (`FortyTwo.Primitives.readoutErrorFloor`) and
     shrinking of the complexity separation margin (`dHealthy - dMalignant`).
4. **Full `WholeWithReadouts` instantiation (`ageingSystem`, `ageing_satisfies_unified_schema`)**,
   with non-unit physiological reserve budget `anchorBudget = 2` (enabling a genuinely
   non-trivial rescaling morphism into `historiographySystem`).

## Verified Literature Grounding

* A. A. Cohen, L. Ferrucci, T. Fülöp, D. Gravel, N. Hao, A. Kriete, M. E. Levine,
  L. A. Lipsitz, M. G. M. Olde Rikkert, A. D. Rutenberg, N. Stroustrup, and R. Varadhan
  (2022), *"A complex systems approach to aging biology,"* *Nature Aging* **2**(7), 580–591,
  doi `10.1038/s43587-022-00252-6`.
* L. A. Lipsitz and A. L. Goldberger (1992), *"Loss of 'complexity' and aging: potential
  applications of fractals and chaos theory to senescence,"* *JAMA* **267**(13), 1806–1809,
  doi `10.1001/jama.1992.03480130122036`.
* M. Costa, A. L. Goldberger, and C.-K. Peng (2002), *"Multiscale Entropy Analysis of Complex
  Physiologic Time Series,"* *Physical Review Letters* **89**(6), 068102,
  doi `10.1103/PhysRevLett.89.068102`.

## Epistemic Status

All mathematical theorems below are machine-checked (`ClaimStatus.proved`). Identifying
physiological ageing with multi-scale complexity loss, standard clinical biomarkers with
`bufferedMarker`, and immunosenescence with simultaneous complexity loss on both sides of the
immunological synapse are explicitly tagged `ClaimStatus.conjecture`.
-/

namespace FortyTwo.Bridge.Ageing

noncomputable section

open Finset BigOperators
open FortyTwo.Primitives
open FortyTwo.Guardrails
open FortyTwo.Bridge
open FortyTwo.Bridge.Immune

/-! ## Section 1: Multi-Scale Complexity of the Whole vs. Single-Scale Markers -/

/-- A multi-scale physiological complexity profile across `S` timescales
(cf. Costa, Goldberger & Peng 2002 multiscale entropy). -/
abbrev MultiScaleProfile (S : ℕ) := Fin S → ℝ

/-- Aggregate multi-scale complexity of the organismal whole: sum of complexity across all
coupled timescales. -/
def multiScaleComplexity {S : ℕ} (p : MultiScaleProfile S) : ℝ :=
  ∑ s : Fin S, p s

/-- A single-scale clinical readout inspects only the finest timescale `0` (or a single baseline
snapshot). -/
def singleScaleMarker {S : ℕ} (hS : 0 < S) (p : MultiScaleProfile S) : ℝ :=
  p ⟨0, hS⟩

/-- Healthy 3-scale physiological profile: sustained complexity across fine, intermediate, and
coarse timescales. -/
def healthyMultiScaleProfile : MultiScaleProfile 3
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 1

/-- Degraded / aged 3-scale physiological profile (cf. Costa et al. 2002 white-noise vs healthy
signal): matches the fine-scale marker at scale `0`, but loses complexity at coarser timescales. -/
def degradedMultiScaleProfile : MultiScaleProfile 3
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => (1 : ℝ) / 4
  | ⟨2, _⟩ => (1 : ℝ) / 8

/-- **Single-scale biomarker misses multi-scale complexity loss:**
`healthyMultiScaleProfile` and `degradedMultiScaleProfile` yield the exact same single-scale
marker at scale `0`, yet their multi-scale complexity differs strictly. More generally, for any
number of scales `S ≥ 2`, two profiles can agree identically on scale `0` while differing in
total multi-scale complexity by any prescribed loss `Δ > 0`. -/
theorem single_scale_marker_misses_multiscale_loss :
    singleScaleMarker (by decide : 0 < 3) healthyMultiScaleProfile =
      singleScaleMarker (by decide : 0 < 3) degradedMultiScaleProfile ∧
    multiScaleComplexity degradedMultiScaleProfile <
      multiScaleComplexity healthyMultiScaleProfile ∧
    (∀ {S : ℕ} (hS : 2 ≤ S) (p : MultiScaleProfile S) {Δ : ℝ}, 0 < Δ →
      ∃ q : MultiScaleProfile S,
        singleScaleMarker (by omega : 0 < S) q = singleScaleMarker (by omega : 0 < S) p ∧
        multiScaleComplexity q = multiScaleComplexity p - Δ) := by
  refine ⟨rfl, ?_, ?_⟩
  · unfold multiScaleComplexity
    apply Finset.sum_lt_sum
    · intro s _
      match s with
      | ⟨0, _⟩ => simp [healthyMultiScaleProfile, degradedMultiScaleProfile]
      | ⟨1, _⟩ => simp [healthyMultiScaleProfile, degradedMultiScaleProfile]; norm_num
      | ⟨2, _⟩ => simp [healthyMultiScaleProfile, degradedMultiScaleProfile]; norm_num
    · refine ⟨⟨1, by decide⟩, Finset.mem_univ _, ?_⟩
      simp [healthyMultiScaleProfile, degradedMultiScaleProfile]
      norm_num
  · intro S hS p Δ _hΔ
    let idx1 : Fin S := ⟨1, by omega⟩
    let q : MultiScaleProfile S := Function.update p idx1 (p idx1 - Δ)
    refine ⟨q, ?_, ?_⟩
    · unfold singleScaleMarker
      have hne : (⟨0, by omega⟩ : Fin S) ≠ idx1 := by
        intro h
        have := congrArg Fin.val h
        simp [idx1] at this
      exact Function.update_of_ne hne (p idx1 - Δ) p
    · unfold multiScaleComplexity
      have hsum := Finset.sum_update_of_mem (s := (Finset.univ : Finset (Fin S)))
        (f := p) (i := idx1) (b := p idx1 - Δ) (Finset.mem_univ idx1)
      rw [Finset.sdiff_singleton_eq_erase] at hsum
      have hsplit : ∑ x ∈ Finset.univ.erase idx1, p x + p idx1 = ∑ x : Fin S, p x :=
        Finset.sum_erase_add Finset.univ p (Finset.mem_univ idx1)
      dsimp only [q]
      rw [hsum]
      linarith

/-! ## Section 2: Clinical Biomarkers as Lagging Readouts of a Declining Whole -/

/-- An exponentially buffered clinical biomarker `M` tracking true organismal complexity `C`
with response rate `α ∈ (0, 1)`:
`M 0 = C 0`, and `M (t + 1) = (1 - α) * M t + α * C (t + 1)`.
Smaller `α` represents heavier physiological buffering / greater readout lag. -/
def bufferedMarker (C : ℕ → ℝ) (α : ℝ) : ℕ → ℝ
  | 0 => C 0
  | t + 1 => (1 - α) * bufferedMarker C α t + α * C (t + 1)

/-- Helper monotonicity bound: along any non-increasing complexity trajectory `C`, the buffered
marker never underestimates true complexity (`C t ≤ bufferedMarker C α t`). -/
theorem bufferedMarker_ge_of_antitone (C : ℕ → ℝ) {α : ℝ} (_hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hdec : ∀ t, C (t + 1) ≤ C t) :
    ∀ t, C t ≤ bufferedMarker C α t := by
  intro t
  induction t with
  | zero => simp [bufferedMarker]
  | succ t ih =>
    unfold bufferedMarker
    have hstep : C (t + 1) ≤ C t := hdec t
    have hle : C (t + 1) ≤ bufferedMarker C α t := le_trans hstep ih
    nlinarith

/-- **Markers Lag Behind Declining Whole Complexity:**
Whenever true organismal complexity `C` declines strictly (`∀ t, C (t + 1) < C t`) and the
biomarker is buffered (`0 < α < 1`), the clinical biomarker strictly overestimates true health
at *every* positive time `t ≥ 1`: `C t < bufferedMarker C α t`. -/
theorem lagging_marker_overestimates_declining_whole (C : ℕ → ℝ) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hdec : ∀ t, C (t + 1) < C t) :
    ∀ t : ℕ, 1 ≤ t → C t < bufferedMarker C α t := by
  intro t ht
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  unfold bufferedMarker
  have hge : C k ≤ bufferedMarker C α k :=
    bufferedMarker_ge_of_antitone C hα0.le hα1.le (fun s => (hdec s).le) k
  have hlt : C (k + 1) < bufferedMarker C α k := lt_of_lt_of_le (hdec k) hge
  have h1α : 0 < 1 - α := by linarith
  nlinarith

/-- **False Reassurance at a Clinical Fragility Threshold:**
Along a strictly declining trajectory `C` with buffered marker `M = bufferedMarker C α`
(`0 < α < 1`), at any time `t ≥ 1` there exists a clinical fragility threshold `θ_crit`
(for example the midpoint `(C t + M t) / 2`) that the true organismal whole has ALREADY crossed
(`C t < θ_crit`) while the lagging clinical biomarker still reads healthy (`θ_crit < M t`). -/
theorem lagging_marker_false_reassurance_at_threshold (C : ℕ → ℝ) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hdec : ∀ t, C (t + 1) < C t) {t : ℕ} (ht : 1 ≤ t) :
    ∃ θCrit : ℝ, C t < θCrit ∧ θCrit < bufferedMarker C α t := by
  have hgap := lagging_marker_overestimates_declining_whole C hα0 hα1 hdec t ht
  exact ⟨(C t + bufferedMarker C α t) / 2, by linarith, by linarith⟩

/-- **Treating the Lagging Marker Alone Can Worsen the Whole (Iatrogenic / Polypharmacy Mode):**
Suppose true whole health is `wholeHealth = markerFit + couplingWeight * networkResilience`
with `couplingWeight > 0`. An intervention that improves `markerFit` by `δMarker > 0` while
eroding `networkResilience` by `δRes > δMarker / couplingWeight` strictly improves the marker
readout yet strictly lowers true whole health. -/
theorem treating_marker_at_expense_of_resilience_worsens_whole
    {markerFit resilience couplingWeight δMarker δRes : ℝ}
    (_hc : 0 < couplingWeight) (hδM : 0 < δMarker)
    (hnet : δMarker < couplingWeight * δRes) :
    markerFit < markerFit + δMarker ∧
      (markerFit + δMarker) + couplingWeight * (resilience - δRes) <
        markerFit + couplingWeight * resilience := by
  constructor <;> linarith

/-! ## Section 3: Link to the Immune Addendum — Two-Sided Immunosenescence (CONJECTURE) -/

/-- Two-sided immunological synapse state pairing effector T-cell sensing capacity
(`dEffector`: number of independent biophysical/co-signalling channels integrated by the
synapse) with target-cell complexity on both healthy (`dHealthy`) and malignant/low-dimensional
(`dMalignant`) populations. -/
structure SynapseAgeingState where
  /-- Effective readout dimension of the effector T-cell synapse. -/
  dEffector : ℕ
  /-- Multi-scale complexity of healthy self target cells. -/
  dHealthy : ℝ
  /-- Low-dimensional complexity of malignant / single-axis aberrant target cells. -/
  dMalignant : ℝ

/-- Separation margin between healthy target cells and aberrant low-dimensional target cells. -/
def SynapseAgeingState.complexityGap (s : SynapseAgeingState) : ℝ :=
  s.dHealthy - s.dMalignant

/-- **CONJECTURE:** Prediction that immunosenescence tracks loss of complexity on *both* sides
of the immunological synapse — reduced multi-channel sensing capacity on aged T cells and
reduced cellular complexity on ageing host target cells. -/
def immunosenescenceTwoSidedStatus : ClaimStatus := .conjecture

/-- **Two-Sided Immunosenescence Degradation Theorem:**
When ageing degrades *both* sides of the synapse — lowering effector readout dimension
(`aged.dEffector ≤ young.dEffector`) and lowering healthy target-cell complexity
(`aged.dHealthy < young.dHealthy`, with comparable aberrant target floor
`young.dMalignant ≤ aged.dMalignant`) — the synapse suffers simultaneously on both margins:
1. Effector-side uncensored discrimination error floor weakly worsens
   (`readoutErrorFloor D young.dEffector σy ρ ≤ readoutErrorFloor D aged.dEffector σy ρ`).
2. Target-side healthy-vs-aberrant complexity gap strictly shrinks
   (`aged.complexityGap < young.complexityGap`).
3. If effector sensing drops strictly across an informative feature channel (`banNoticingPenalty`
   analogy) or below the minimum dimension needed for healthy self-discrimination, false-alarm
   and missed-clearance risk both rise. -/
theorem immunosenescence_two_sided_degradation (young aged : SynapseAgeingState)
    {D : ℕ} (hD : 0 < D) {σy ρ : ℝ} (hρ : ρ ^ 2 ≤ 1)
    (heff : aged.dEffector ≤ young.dEffector)
    (htarget : aged.dHealthy < young.dHealthy)
    (hmal : young.dMalignant ≤ aged.dMalignant) :
    readoutErrorFloor D young.dEffector σy ρ ≤ readoutErrorFloor D aged.dEffector σy ρ ∧
      aged.complexityGap < young.complexityGap := by
  refine ⟨readout_error_antitone_in_d hD hρ heff, ?_⟩
  unfold SynapseAgeingState.complexityGap
  linarith

/-! ## Section 4: `WholeWithReadouts` Instantiation for Complex-Systems Ageing -/

/-- Low-dimensional clinical biomarker panel readout. -/
inductive BiomarkerStatus : Type
  /-- Standard clinical panel falls within nominal reference intervals. -/
  | normalPanel
  /-- Standard clinical panel is overtly abnormal. -/
  | abnormalPanel
  deriving DecidableEq, Repr

instance : Fintype BiomarkerStatus where
  elems := {.normalPanel, .abnormalPanel}
  complete b := by cases b <;> simp

/-- Full organismal state pairing a lagging low-dimensional biomarker panel with the true
multi-scale physiological complexity and network resilience reserve. -/
structure OrganismState where
  /-- Standard lagging biomarker panel (visible to the low-dimensional clinical readout). -/
  biomarkerPanel : BiomarkerStatus
  /-- Whether multi-scale complexity across coupled timescales is intact. -/
  multiscaleIntact : Bool
  /-- Whether compensatory interaction-network resilience reserve is intact. -/
  networkResilienceIntact : Bool
  deriving DecidableEq, Repr

/-- Systems-geriatric clinical judgement. -/
inductive ClinicalVerdict : Type
  /-- Organism is genuinely robust; maintain homeostasis without aggressive intervention. -/
  | maintainHomeostasis
  /-- Subclinical complexity/resilience loss detected despite lagging markers; intervene on
  systemic resilience. -/
  | interveneResilience
  /-- Overt biomarker abnormality with preserved reserve; targeted acute support. -/
  | acuteOrganSupport
  deriving DecidableEq, Repr

/-- Low-dimensional clinical readout: sees only the lagging `biomarkerPanel`. -/
def biomarkerReadout (_ : Unit) (o : OrganismState) : BiomarkerStatus :=
  o.biomarkerPanel

/-- High-dimensional systems-geriatric judge: flags loss of multi-scale complexity or network
resilience even when the lagging biomarker panel still reads `.normalPanel`. -/
def systemsGeriatricJudge (o : OrganismState) : ClinicalVerdict :=
  if o.multiscaleIntact = false ∨ o.networkResilienceIntact = false then
    .interveneResilience
  else match o.biomarkerPanel with
    | .normalPanel => .maintainHomeostasis
    | .abnormalPanel => .acuteOrganSupport

/-- Youthful / robust organism with intact multi-scale complexity and normal biomarkers. -/
def youthfulRobustOrganism : OrganismState :=
  ⟨.normalPanel, true, true⟩

/-- Prodromal / subclinically fragile organism whose lagging biomarkers still read
`.normalPanel`, while multi-scale complexity and network resilience have already eroded. -/
def prodromalFragileOrganism : OrganismState :=
  ⟨.normalPanel, false, false⟩

theorem biomarker_readout_merges_prodromal_fragility :
    youthfulRobustOrganism ≠ prodromalFragileOrganism ∧
      (∀ u : Unit, biomarkerReadout u youthfulRobustOrganism =
        biomarkerReadout u prodromalFragileOrganism) ∧
      systemsGeriatricJudge youthfulRobustOrganism = .maintainHomeostasis ∧
      systemsGeriatricJudge prodromalFragileOrganism = .interveneResilience ∧
      systemsGeriatricJudge youthfulRobustOrganism ≠
        systemsGeriatricJudge prodromalFragileOrganism := by
  refine ⟨by decide, fun _ => rfl, rfl, rfl, by decide⟩

/-- Clinical / biological ageing intervention cases evaluated under the escalation contract. -/
inductive AgeingCase : Type
  /-- Silent, catastrophic, low-dimensional, irreversible organ-cascade tipping point
  (e.g. silent critical-threshold collapse where ex-post reversal is impossible). -/
  | irreversibleOrganCascadeFailure
  /-- Complex multi-organ multimorbidity trajectory requiring nuanced systemic trade-offs
  (`lowDimensional = false`). -/
  | complexMultimorbidityTrajectory
  /-- Benign transient biomarker fluctuation (`catastrophic = false`, `irreversible = false`). -/
  | benignBiomarkerFluctuation
  /-- Overt acute inflammatory flare visible immediately (`silent = false`). -/
  | overtAcuteInflammatoryFlare
  /-- Reversible deconditioning responsive to rehabilitation (`irreversible = false`). -/
  | reversibleDeconditioning
  deriving DecidableEq, Repr

instance : Fintype AgeingCase where
  elems := {.irreversibleOrganCascadeFailure, .complexMultimorbidityTrajectory,
    .benignBiomarkerFluctuation, .overtAcuteInflammatoryFlare, .reversibleDeconditioning}
  complete c := by cases c <;> simp

/-- Four-axis escalation profile of each clinical ageing case. -/
def ageingCaseProfile : AgeingCase → EscalationProfile
  | .irreversibleOrganCascadeFailure => ⟨true, true, true, true⟩
  | .complexMultimorbidityTrajectory => ⟨true, true, false, true⟩
  | .benignBiomarkerFluctuation      => ⟨true, false, true, false⟩
  | .overtAcuteInflammatoryFlare     => ⟨false, true, true, true⟩
  | .reversibleDeconditioning        => ⟨true, false, true, false⟩

/-- **CONJECTURE:** Empirical/biological identification of organismal ageing, lagging clinical
biomarkers, and multi-scale resilience collapse (Cohen et al. 2022; Lipsitz & Goldberger 1992;
Costa et al. 2002) with `ageingSystem`. -/
def ageingEmpiricalStatus : ClaimStatus := .conjecture

/-- The Complex-Systems Ageing instance of `WholeWithReadouts`.
Uses physiological reserve budget `anchorBudget := 2` (and `driftSensitivity := 1`), giving a
strictly non-unit budget that rescales nontrivially (`mapAnchor a = a / 2`, `welfareScale = 1/4`)
under the morphism into `historiographySystem`. -/
def ageingSystem : WholeWithReadouts where
  domainName := "Complex-Systems Ageing Biology"
  State := OrganismState
  WholeVal := OrganismState
  wholeEval := id
  wholeEval_inj := Function.injective_id
  ReadoutIdx := Unit
  ReadoutVal := BiomarkerStatus
  readout := biomarkerReadout
  Outcome := ClinicalVerdict
  judge := systemsGeriatricJudge
  blindSpot := by
    have h := biomarker_readout_merges_prodromal_fragility
    exact ⟨youthfulRobustOrganism, prodromalFragileOrganism, h.1, h.2.1, h.2.2.2.2⟩
  anchorBudget := 2
  anchorBudget_pos := by norm_num
  driftSensitivity := 1
  driftSensitivity_pos := by norm_num
  Case := AgeingCase
  caseProfile := ageingCaseProfile

/-- **Ageing Schema Theorem:** `ageingSystem` satisfies all four parts of the unified schema,
selecting `.irreversibleOrganCascadeFailure` as the sole justified hard escalation (`1 < 5`). -/
theorem ageing_satisfies_unified_schema :
    (¬ ∃ f : (ageingSystem.ReadoutIdx → ageingSystem.ReadoutVal) → ageingSystem.WholeVal,
        ∀ s : ageingSystem.State, f (ageingSystem.profile s) = ageingSystem.wholeEval s) ∧
    (∀ strictPolicy : (ageingSystem.ReadoutIdx → ageingSystem.ReadoutVal) → ageingSystem.Outcome,
        ∃ x y : ageingSystem.State,
          x ≠ y ∧
          strictPolicy (ageingSystem.profile x) = strictPolicy (ageingSystem.profile y) ∧
          (strictPolicy (ageingSystem.profile x) ≠ ageingSystem.judge x ∨
           strictPolicy (ageingSystem.profile y) ≠ ageingSystem.judge y)) ∧
    (∀ θ : ℝ, 0 < θ → θ < 1 → ageingSystem.operatingWelfare θ 0 < 0) ∧
    (∀ θ a : ℝ, 0 < ageingSystem.operatingWelfare θ a →
        0 < a ∧ a < ageingSystem.anchorBudget) ∧
    (∀ c : AgeingCase,
        ageingSystem.IsJustifiedEscalation c ↔ c = .irreversibleOrganCascadeFailure) := by
  have h := ageingSystem.satisfies_unified_schema
  refine ⟨h.1, h.2.1.1, h.2.1.2, h.2.2.1.1, ?_⟩
  intro c
  cases c <;> simp [WholeWithReadouts.IsJustifiedEscalation, ageingSystem,
    ageingCaseProfile, EscalationContract]

end

end FortyTwo.Bridge.Ageing
