/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Anthro.Badge
import Anthro.Swarm.Readout
import Anthro.Swarm.MissionCommand
import Unification.Anthro.ErrorManagement

/-!
# The Veto Clause and Commander Accountability

Agents act freely on non-individual tasks (`ActionKind.general`) while routing verdicts
about individuals (`ActionKind.individualVerdict`) to the commander.

## Main results

1. **Badge misclassification bridge** (`unsupervisedIndHarm_eq`, `commanderIndHarm_eq`,
   `commanderIndHarm_zero_eq_badge`):
   an unsupervised low-dimensional swarm acting on individuals with cue error `e` inflicts
   expected misdirected misclassification cost `(1 - q) * e * cFP`, where
   `q = Badge.overlap P focal partners`, directly reusing `Unification.Anthro.Badge`.
   Routing individual verdicts to a high-dimensional commander with error `eCmd ≤ e`
   reduces individual harm by `(1 - q) * (e - eCmd) * cFP` (and to `0` at `eCmd = 0`,
   matching `Badge.badge_misdirected_cost`).
2. **Stacked system dominance** (`stacked_weakly_dominates_censored`,
   `stacked_strictly_dominates_censored_fixed_budget`,
   `stacked_strictly_dominates_censored_unconstrained`,
   `stacked_weakly_dominates_unsupervised`,
   `stacked_strictly_dominates_unsupervised`,
   `stacked_dominates_both`, `veto_routing_cost_thresholds`):
   combining uncensored general-task readout (`Swarm.Readout`) with the veto clause on
   individual verdicts weakly dominates BOTH:
   - a **censored swarm** (which suffers the banning-noticing capability loss from
     `Swarm.Readout`), and
   - an **unsupervised swarm** (which inflicts the `(1 - q) * e * cFP` misclassification
     harm from `Badge`).
   Strict dominance holds whenever the correlated feature is informative on general tasks
   and the commander has strictly lower individual error on non-trivial in-group encounters.
   Exact routing-cost thresholds are proved for positive commander review cost `cRoute`.
3. **Commander accountability removes the deniability incentive**
   (`deniability_incentivizes_skipping_veto`, `partial_liability_threshold_iff`,
   `full_accountability_equals_social_payoff`,
   `full_accountability_removes_deniability_incentive`,
   `accountability_with_audit_log`):
   under plausible deniability (`liabilityShare = 0`), any positive review cost `cReview > 0`
   causes the commander to skip the veto even when it is strictly socially optimal.
   When the commander's payoff includes all swarm harms (`liabilityShare = 1`), the
   commander's private incentive matches the exact social net benefit of the veto,
   removing the deniability incentive; paired with `MissionCommand.AppendOnlyLog`, harms
   cannot be erased from the record.

CONJECTURE: Institutional designs that combine broad operational delegation with mandatory
human-in-the-loop sign-off on individual-affecting decisions and strict command liability
(e.g., strict respondeat superior or commander responsibility doctrines) may reflect this
stacked dominance and accountability alignment. Empirical identification requires measuring
review costs, individual error differentials, and effective liability enforcement.
-/

namespace Unification.Anthro.Swarm.Veto

noncomputable section

open Finset BigOperators
open Unification.Landauer (ProbDist)
open Unification.Anthro.Badge
open Unification.Anthro.Swarm.Readout
open Unification.Anthro.Swarm.MissionCommand

section VetoRouting

/-- Partition of swarm decisions into general world tasks and verdicts about individuals. -/
inductive ActionKind
  | general
  | individualVerdict
  deriving DecidableEq

/-- Which layer executes a decision. -/
inductive Executor
  | agent
  | commander
  deriving DecidableEq

/-- The veto clause: agents act freely on general tasks; individual verdicts route to
the commander. -/
def vetoRouter : ActionKind → Executor
  | .general => .agent
  | .individualVerdict => .commander

/-- An unsupervised swarm lets agents execute every action directly. -/
def unsupervisedRouter : ActionKind → Executor
  | _ => .agent

theorem vetoRouter_general : vetoRouter .general = .agent := rfl

theorem vetoRouter_individual : vetoRouter .individualVerdict = .commander := rfl

end VetoRouting

section VetoDominance

variable {ι σ : Type*} [DecidableEq ι] {s : Finset ι}

/-- Individual-level misclassification harm inflicted by an unsupervised swarm with cue
error `e`, directly defined via `Unification.Anthro.Badge.misdirectedCost`. -/
def unsupervisedIndHarm (P : Finpartition s) (focal : ↥s) (partners : ProbDist (↥s))
    (cFP e : ℝ) : ℝ :=
  misdirectedCost P focal partners cFP (cueAggression P focal e)

/-- Individual-level misclassification harm after routing individual verdicts to a
commander with error rate `eCmd`. -/
def commanderIndHarm (P : Finpartition s) (focal : ↥s) (partners : ProbDist (↥s))
    (cFP eCmd : ℝ) : ℝ :=
  misdirectedCost P focal partners cFP (cueAggression P focal eCmd)

/-- Exact Badge formula for unsupervised individual misclassification harm: `(1 - q) * e * cFP`. -/
theorem unsupervisedIndHarm_eq (P : Finpartition s) (focal : ↥s) (partners : ProbDist (↥s))
    (cFP e : ℝ) :
    unsupervisedIndHarm P focal partners cFP e =
      (1 - overlap P focal partners) * e * cFP :=
  cue_misdirected_cost P focal partners cFP e

/-- Exact Badge formula for commander-vetted individual harm: `(1 - q) * eCmd * cFP`. -/
theorem commanderIndHarm_eq (P : Finpartition s) (focal : ↥s) (partners : ProbDist (↥s))
    (cFP eCmd : ℝ) :
    commanderIndHarm P focal partners cFP eCmd =
      (1 - overlap P focal partners) * eCmd * cFP :=
  cue_misdirected_cost P focal partners cFP eCmd

/-- At zero commander error (`eCmd = 0`), routed individual harm vanishes and matches
`Badge.badge_misdirected_cost`. -/
theorem commanderIndHarm_zero_eq_badge [DecidableEq σ] (P : Finpartition s)
    (label : Finset ι → σ) (focal : ↥s) (partners : ProbDist (↥s)) (cFP : ℝ) :
    commanderIndHarm P focal partners cFP 0 =
      misdirectedCost P focal partners cFP (badgeAggression P label focal) := by
  rw [commanderIndHarm_eq, badge_misdirected_cost]
  ring

/-- Total loss of a **censored swarm**: suffers the group-blind MSE `mseNoGroup` from
`Swarm.Readout` on general tasks plus individual harm at rate `eCens`. -/
def censoredSystemLoss (D d : ℕ) (σy ρ : ℝ) (P : Finpartition s) (focal : ↥s)
    (partners : ProbDist (↥s)) (cFP eCens : ℝ) : ℝ :=
  mseNoGroup D d σy ρ + commanderIndHarm P focal partners cFP eCens

/-- Total loss of an **unsupervised swarm**: attains `readoutErrorFloor` on general tasks
but lets low-dimensional cue errors `(1 - q) * e * cFP` reach individuals. -/
def unsupervisedSystemLoss (D d : ℕ) (σy ρ : ℝ) (P : Finpartition s) (focal : ↥s)
    (partners : ProbDist (↥s)) (cFP e : ℝ) : ℝ :=
  readoutErrorFloor D d σy ρ + unsupervisedIndHarm P focal partners cFP e

/-- Total loss of the **stacked system (honour swarm + veto clause)**: uncensored on
general tasks (`readoutErrorFloor`), commander-vetted on individual verdicts (`eCmd`),
with routing/review overhead `cRoute`. -/
def stackedSystemLoss (D d : ℕ) (σy ρ : ℝ) (P : Finpartition s) (focal : ↥s)
    (partners : ProbDist (↥s)) (cFP eCmd cRoute : ℝ) : ℝ :=
  readoutErrorFloor D d σy ρ + commanderIndHarm P focal partners cFP eCmd + cRoute

private lemma readoutErrorFloor_le_mseNoGroup {D d : ℕ} (hd : 1 ≤ d) (σy ρ : ℝ) :
    readoutErrorFloor D d σy ρ ≤ mseNoGroup D d σy ρ := by
  have hd0 : d ≠ 0 := by omega
  rw [readoutErrorFloor, ite_eq_right hd0]
  exact min_le_right _ _

/-- **Weak dominance over a censored swarm.** With zero routing overhead and `eCmd ≤ eCens`
(including `eCmd = eCens = 0`), the stacked system achieves total loss at most that of the
censored swarm. -/
theorem stacked_weakly_dominates_censored {D d : ℕ} (hd : 1 ≤ d) (σy ρ : ℝ)
    (P : Finpartition s) (focal : ↥s) (partners : ProbDist (↥s))
    {cFP eCmd eCens : ℝ} (hFP : 0 ≤ cFP) (he : eCmd ≤ eCens) :
    stackedSystemLoss D d σy ρ P focal partners cFP eCmd 0 ≤
      censoredSystemLoss D d σy ρ P focal partners cFP eCens := by
  unfold stackedSystemLoss censoredSystemLoss
  rw [add_zero, commanderIndHarm_eq, commanderIndHarm_eq]
  have h1 : readoutErrorFloor D d σy ρ ≤ mseNoGroup D d σy ρ :=
    readoutErrorFloor_le_mseNoGroup hd σy ρ
  have hq : 0 ≤ 1 - overlap P focal partners :=
    sub_nonneg.mpr (overlap_le_one P focal partners)
  have h2 : (1 - overlap P focal partners) * eCmd * cFP ≤
      (1 - overlap P focal partners) * eCens * cFP := by
    have hmul : (1 - overlap P focal partners) * eCmd ≤ (1 - overlap P focal partners) * eCens :=
      mul_le_mul_of_nonneg_left he hq
    exact mul_le_mul_of_nonneg_right hmul hFP
  linarith

/-- **Strict dominance over a censored swarm (fixed budget `1 ≤ d ≤ D`).** Whenever the
correlated feature is stronger than one individual feature (`1 < (D + 1) * ρ²`, `σy > 0`),
the stacked system strictly beats the censored swarm. -/
theorem stacked_strictly_dominates_censored_fixed_budget {D d : ℕ} (hD : 0 < D)
    (hd1 : 1 ≤ d) (hdD : d ≤ D) {σy ρ : ℝ} (hσ : 0 < σy)
    (hstrong : 1 < ((D : ℝ) + 1) * ρ ^ 2)
    (P : Finpartition s) (focal : ↥s) (partners : ProbDist (↥s))
    {cFP eCmd eCens : ℝ} (hFP : 0 ≤ cFP) (he : eCmd ≤ eCens) :
    stackedSystemLoss D d σy ρ P focal partners cFP eCmd 0 <
      censoredSystemLoss D d σy ρ P focal partners cFP eCens := by
  unfold stackedSystemLoss censoredSystemLoss
  rw [add_zero, commanderIndHarm_eq, commanderIndHarm_eq]
  have h1 := (ban_noticing_strict_fixed_budget hD hd1 hdD hσ hstrong).1
  have hq : 0 ≤ 1 - overlap P focal partners :=
    sub_nonneg.mpr (overlap_le_one P focal partners)
  have h2 : (1 - overlap P focal partners) * eCmd * cFP ≤
      (1 - overlap P focal partners) * eCens * cFP :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hq) hFP
  linarith

/-- **Strict dominance over a censored swarm (unconstrained budget `D + 1 ≤ d`).** Whenever
`ρ ≠ 0` and `σy > 0`, the stacked system strictly beats the censored swarm. -/
theorem stacked_strictly_dominates_censored_unconstrained {D d : ℕ} (hd : D + 1 ≤ d)
    {σy ρ : ℝ} (hσ : 0 < σy) (hρ : ρ ≠ 0)
    (P : Finpartition s) (focal : ↥s) (partners : ProbDist (↥s))
    {cFP eCmd eCens : ℝ} (hFP : 0 ≤ cFP) (he : eCmd ≤ eCens) :
    stackedSystemLoss D d σy ρ P focal partners cFP eCmd 0 <
      censoredSystemLoss D d σy ρ P focal partners cFP eCens := by
  unfold stackedSystemLoss censoredSystemLoss
  rw [add_zero, commanderIndHarm_eq, commanderIndHarm_eq]
  have h1 := (ban_noticing_strict_unconstrained hd hσ hρ).1
  have hq : 0 ≤ 1 - overlap P focal partners :=
    sub_nonneg.mpr (overlap_le_one P focal partners)
  have h2 : (1 - overlap P focal partners) * eCmd * cFP ≤
      (1 - overlap P focal partners) * eCens * cFP :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hq) hFP
  linarith

/-- Exact individual-harm saving of the stacked system over an unsupervised swarm. -/
theorem stacked_saving_over_unsupervised (D d : ℕ) (σy ρ : ℝ)
    (P : Finpartition s) (focal : ↥s) (partners : ProbDist (↥s))
    (cFP e eCmd cRoute : ℝ) :
    unsupervisedSystemLoss D d σy ρ P focal partners cFP e -
        stackedSystemLoss D d σy ρ P focal partners cFP eCmd cRoute =
      (1 - overlap P focal partners) * (e - eCmd) * cFP - cRoute := by
  unfold unsupervisedSystemLoss stackedSystemLoss
  rw [unsupervisedIndHarm_eq, commanderIndHarm_eq]
  ring

/-- **Weak dominance over an unsupervised swarm.** With zero routing overhead and a
commander no less accurate than the swarm on individuals (`eCmd ≤ e`), the stacked system
weakly dominates the unsupervised swarm, saving `(1 - q) * (e - eCmd) * cFP`. -/
theorem stacked_weakly_dominates_unsupervised (D d : ℕ) (σy ρ : ℝ)
    (P : Finpartition s) (focal : ↥s) (partners : ProbDist (↥s))
    {cFP e eCmd : ℝ} (hFP : 0 ≤ cFP) (he : eCmd ≤ e) :
    stackedSystemLoss D d σy ρ P focal partners cFP eCmd 0 ≤
      unsupervisedSystemLoss D d σy ρ P focal partners cFP e ∧
      unsupervisedSystemLoss D d σy ρ P focal partners cFP e -
        stackedSystemLoss D d σy ρ P focal partners cFP eCmd 0 =
          (1 - overlap P focal partners) * (e - eCmd) * cFP := by
  have hsave := stacked_saving_over_unsupervised D d σy ρ P focal partners cFP e eCmd 0
  rw [sub_zero] at hsave
  have hq : 0 ≤ 1 - overlap P focal partners :=
    sub_nonneg.mpr (overlap_le_one P focal partners)
  have hnn : 0 ≤ (1 - overlap P focal partners) * (e - eCmd) * cFP :=
    mul_nonneg (mul_nonneg hq (sub_nonneg.mpr he)) hFP
  exact ⟨by linarith, hsave⟩

/-- **Strict dominance over an unsupervised swarm.** Whenever in-group encounters occur
(`q < 1`), the commander beats the swarm on individual error (`eCmd < e`), and false
positives are costly (`cFP > 0`), the stacked system strictly beats the unsupervised swarm. -/
theorem stacked_strictly_dominates_unsupervised (D d : ℕ) (σy ρ : ℝ)
    (P : Finpartition s) (focal : ↥s) (partners : ProbDist (↥s))
    {cFP e eCmd : ℝ} (hFP : 0 < cFP) (he : eCmd < e)
    (hq : overlap P focal partners < 1) :
    stackedSystemLoss D d σy ρ P focal partners cFP eCmd 0 <
      unsupervisedSystemLoss D d σy ρ P focal partners cFP e := by
  have hsave := stacked_saving_over_unsupervised D d σy ρ P focal partners cFP e eCmd 0
  rw [sub_zero] at hsave
  have hpos : 0 < (1 - overlap P focal partners) * (e - eCmd) * cFP :=
    mul_pos (mul_pos (sub_pos.mpr hq) (sub_pos.mpr he)) hFP
  linarith

/-- **Combined weak dominance theorem.** The veto-clause stacked system simultaneously
weakly dominates both the censored swarm and the unsupervised swarm. -/
theorem stacked_dominates_both {D d : ℕ} (hd : 1 ≤ d) (σy ρ : ℝ)
    (P : Finpartition s) (focal : ↥s) (partners : ProbDist (↥s))
    {cFP e eCmd eCens : ℝ} (hFP : 0 ≤ cFP) (heU : eCmd ≤ e) (heC : eCmd ≤ eCens) :
    stackedSystemLoss D d σy ρ P focal partners cFP eCmd 0 ≤
        censoredSystemLoss D d σy ρ P focal partners cFP eCens ∧
      stackedSystemLoss D d σy ρ P focal partners cFP eCmd 0 ≤
        unsupervisedSystemLoss D d σy ρ P focal partners cFP e :=
  ⟨stacked_weakly_dominates_censored hd σy ρ P focal partners hFP heC,
   (stacked_weakly_dominates_unsupervised D d σy ρ P focal partners hFP heU).1⟩

/-- **Exact routing-cost thresholds.** With positive commander review overhead `cRoute`,
the stacked system weakly dominates the unsupervised swarm iff
`cRoute ≤ (1 - q) * (e - eCmd) * cFP`, and weakly dominates the censored swarm iff
`cRoute ≤ (mseNoGroup - readoutErrorFloor) + (1 - q) * (eCens - eCmd) * cFP`. -/
theorem veto_routing_cost_thresholds (D d : ℕ) (σy ρ : ℝ)
    (P : Finpartition s) (focal : ↥s) (partners : ProbDist (↥s))
    (cFP e eCmd eCens cRoute : ℝ) :
    (stackedSystemLoss D d σy ρ P focal partners cFP eCmd cRoute ≤
        unsupervisedSystemLoss D d σy ρ P focal partners cFP e ↔
      cRoute ≤ (1 - overlap P focal partners) * (e - eCmd) * cFP) ∧
    (stackedSystemLoss D d σy ρ P focal partners cFP eCmd cRoute ≤
        censoredSystemLoss D d σy ρ P focal partners cFP eCens ↔
      cRoute ≤ (mseNoGroup D d σy ρ - readoutErrorFloor D d σy ρ) +
        (1 - overlap P focal partners) * (eCens - eCmd) * cFP) := by
  constructor
  · have hsave := stacked_saving_over_unsupervised D d σy ρ P focal partners cFP e eCmd cRoute
    constructor <;> intro h <;> linarith
  · unfold stackedSystemLoss censoredSystemLoss
    rw [commanderIndHarm_eq, commanderIndHarm_eq]
    constructor <;> intro h <;> linarith

end VetoDominance

section CommanderAccountability

/-- Commander's private payoff when bearing share `liabilityShare ∈ [0, 1]` of swarm harms. -/
def commanderPayoff (taskValue reviewCost liabilityShare swarmHarm : ℝ) : ℝ :=
  taskValue - reviewCost - liabilityShare * swarmHarm

/-- Social net payoff including full review cost and full swarm harms. -/
def socialPayoff (taskValue reviewCost swarmHarm : ℝ) : ℝ :=
  taskValue - reviewCost - swarmHarm

/-- Individual-level harm saved by routing individual verdicts to the commander. -/
def vetoHarmSaving (q e eCmd cFP : ℝ) : ℝ :=
  (1 - q) * (e - eCmd) * cFP

/-- Minimum commander liability share needed to incentivize enforcing the veto. -/
def accountabilityThreshold (cReview q e eCmd cFP : ℝ) : ℝ :=
  cReview / vetoHarmSaving q e eCmd cFP

/-- **Plausible deniability incentivizes skipping the veto.** When `liabilityShare = 0`
and review carries any positive cost `cReview > 0`, skipping the veto strictly increases
the commander's private payoff, even when enforcing the veto is strictly socially optimal
(`cReview < H_unsup - H_veto`). -/
theorem deniability_incentivizes_skipping_veto (taskValue cReview hUnsup hVeto : ℝ)
    (hrev : 0 < cReview) (hsocial : cReview < hUnsup - hVeto) :
    commanderPayoff taskValue cReview 0 hVeto < commanderPayoff taskValue 0 0 hUnsup ∧
      socialPayoff taskValue 0 hUnsup < socialPayoff taskValue cReview hVeto := by
  unfold commanderPayoff socialPayoff
  exact ⟨by linarith, by linarith⟩

/-- **Exact partial-liability threshold.** Whenever the veto saves positive harm
(`0 < hUnsup - hVeto`), enforcing the veto is privately optimal for the commander iff
`liabilityShare ≥ cReview / (hUnsup - hVeto)`.
Proof: the general lemma `Unification.Anthro.ErrorManagement.affine_threshold_iff` in the upstream package `whole`. -/
theorem partial_liability_threshold_iff (taskValue cReview liabilityShare hUnsup hVeto : ℝ)
    (hsave : 0 < hUnsup - hVeto) :
    commanderPayoff taskValue 0 liabilityShare hUnsup ≤
        commanderPayoff taskValue cReview liabilityShare hVeto ↔
      cReview / (hUnsup - hVeto) ≤ liabilityShare := by
  have h := Unification.Anthro.ErrorManagement.affine_threshold_iff
    (slope := hUnsup - hVeto) (cost := cReview) (t := liabilityShare) hsave
  have hgain : commanderPayoff taskValue cReview liabilityShare hVeto -
      commanderPayoff taskValue 0 liabilityShare hUnsup =
      (hUnsup - hVeto) * liabilityShare - cReview := by
    unfold commanderPayoff
    ring
  rw [← hgain, sub_nonneg] at h
  exact h

/-- Under full accountability (`liabilityShare = 1`), commander payoff equals social payoff. -/
theorem full_accountability_equals_social_payoff (taskValue reviewCost swarmHarm : ℝ) :
    commanderPayoff taskValue reviewCost 1 swarmHarm =
      socialPayoff taskValue reviewCost swarmHarm := by
  unfold commanderPayoff socialPayoff
  ring

/-- **Full commander accountability removes the deniability incentive.** When the
commander's payoff includes all swarm harms (`liabilityShare = 1`), the commander's
private gain from enforcing the veto equals the exact social net gain
`(hUnsup - hVeto) - cReview`, so enforcing the veto is privately optimal iff it is
socially optimal. -/
theorem full_accountability_removes_deniability_incentive
    (taskValue cReview hUnsup hVeto : ℝ) :
    commanderPayoff taskValue cReview 1 hVeto - commanderPayoff taskValue 0 1 hUnsup =
        (hUnsup - hVeto) - cReview ∧
      (commanderPayoff taskValue 0 1 hUnsup ≤ commanderPayoff taskValue cReview 1 hVeto ↔
        cReview ≤ hUnsup - hVeto) ∧
      (commanderPayoff taskValue 0 1 hUnsup < commanderPayoff taskValue cReview 1 hVeto ↔
        cReview < hUnsup - hVeto) := by
  unfold commanderPayoff
  refine ⟨by ring, ⟨fun h => by linarith, fun h => by linarith⟩,
    ⟨fun h => by linarith, fun h => by linarith⟩⟩

/-- **Accountability paired with Badge harms and an append-only audit log.**
When harms are recorded on an uneditable `AppendOnlyLog` (so recorded history equals true
history `h`) and the commander bears full accountability (`liabilityShare = 1`), enforcing
the veto strictly maximizes the commander's payoff whenever
`cReview < (1 - overlap P focal partners) * (e - eCmd) * cFP`. -/
theorem accountability_with_audit_log {ι Sit A Log : Type*} [DecidableEq ι] {s : Finset ι}
    (L : AppendOnlyLog Sit A Log) (hist : History Sit A)
    (harmOfHistory : History Sit A → ℝ)
    (P : Finpartition s) (focal : ↥s) (partners : ProbDist (↥s))
    (taskValue cReview cFP e eCmd : ℝ)
    (hrecorded : harmOfHistory hist = unsupervisedIndHarm P focal partners cFP e)
    (hworth : cReview < (1 - overlap P focal partners) * (e - eCmd) * cFP) :
    commanderPayoff taskValue 0 1 (harmOfHistory (L.read (L.replay hist))) <
      commanderPayoff taskValue cReview 1 (commanderIndHarm P focal partners cFP eCmd) := by
  rw [appendOnlyLog_faithful L hist, hrecorded,
    (full_accountability_removes_deniability_incentive taskValue cReview
      (unsupervisedIndHarm P focal partners cFP e)
      (commanderIndHarm P focal partners cFP eCmd)).2.2,
    unsupervisedIndHarm_eq, commanderIndHarm_eq]
  linarith

end CommanderAccountability

end

open Lean in
run_cmd do
  let declarations := (← getEnv).constants.foldStage2
    (fun names name _ => names.push name) (#[] : Array Name)
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut used : Array Name := #[]
  for name in declarations do
    let axioms ← collectAxioms name
    let unexpected := axioms.filter fun axiomName => !allowed.contains axiomName
    unless unexpected.isEmpty do
      throwError "collectAxioms {name}: unexpected axioms {unexpected.toList}"
    for axiomName in axioms do
      unless used.contains axiomName do
        used := used.push axiomName
  let found := allowed.filter used.contains
  logInfo m!"Lean.collectAxioms: {declarations.size} declarations, axioms {found.toList}, 0 unexpected"

end Unification.Anthro.Swarm.Veto
