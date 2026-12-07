/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Unification.Anthro.Nested
import Unification.Anthro.ErrorManagement
import Unification.Signalling.Classical
import Unification.Signalling.PhysicsLinks.Honesty

/-!
# Badges on a partition of individuals

A focal individual draws an encounter partner from a probability distribution on the
individuals in the society. The unbadged individual acts on a binary cue with the same
conditional error probability `e ∈ [0, 1]` in either state. Aggression toward an in-group
partner and a missed threat from an out-group partner can carry different costs. Badge adoption
compares avoided decision costs with the carrying cost in the same units per encounter.

CONJECTURE: Connecting empirical encounter overlap, visible group markers, and
observed inter-group aggression to the modeled decision costs requires domain-specific
measurement and is not assumed by the theorems below.
-/

namespace Unification.Anthro.Badge

noncomputable section

open Finset
open Unification.Landauer (ProbDist ThermalBath)

section Encounters

variable {ι σ : Type*} [DecidableEq ι] {s : Finset ι}

/-- The probability that the focal individual's partner belongs to a different cell. -/
def overlap (P : Finpartition s) (focal : ↥s) (partners : ProbDist (↥s)) : ℝ :=
  ∑ i : ↥s, if P.part (i : ι) = P.part (focal : ι) then 0 else partners.prob i

theorem overlap_nonneg (P : Finpartition s) (focal : ↥s) (partners : ProbDist (↥s)) :
    0 ≤ overlap P focal partners := by
  unfold overlap
  exact Finset.sum_nonneg fun i _ => by split_ifs <;> simp [partners.nonneg i]

private theorem inGroupProbability_eq (P : Finpartition s) (focal : ↥s)
    (partners : ProbDist (↥s)) :
    (∑ i : ↥s, if P.part (i : ι) = P.part (focal : ι) then partners.prob i else 0) =
      1 - overlap P focal partners := by
  apply eq_sub_of_add_eq
  unfold overlap
  rw [← Finset.sum_add_distrib, ← partners.sum_eq_one]
  exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp

theorem overlap_le_one (P : Finpartition s) (focal : ↥s) (partners : ProbDist (↥s)) :
    overlap P focal partners ≤ 1 := by
  apply sub_nonneg.mp
  rw [← inGroupProbability_eq]
  exact Finset.sum_nonneg fun i _ => by split_ifs <;> simp [partners.nonneg i]

/-- An individual's badge is the signal assigned to that individual's cell.
Distinct cells have distinct signals when the cell labelling is injective on `P.parts`. -/
def signal (P : Finpartition s) (label : Finset ι → σ) (i : ↥s) : σ :=
  label (P.part (i : ι))

theorem signal_eq_iff_same_cell (P : Finpartition s) {label : Finset ι → σ}
    (reliable : Set.InjOn label (↑P.parts : Set (Finset ι))) (i j : ↥s) :
    signal P label i = signal P label j ↔ P.part (i : ι) = P.part (j : ι) :=
  ⟨reliable (P.part_mem.mpr i.property) (P.part_mem.mpr j.property), congrArg label⟩

/-- The unbadged individual attacks when the cue indicates an out-group partner.
The cue calls either true state incorrectly with conditional probability `e`. -/
def cueAggression (P : Finpartition s) (focal : ↥s) (e : ℝ) (i : ↥s) : ℝ :=
  if P.part (i : ι) = P.part (focal : ι) then e else 1 - e

/-- With badges, the focal individual attacks when the partner's signal differs. -/
def badgeAggression [DecidableEq σ] (P : Finpartition s) (label : Finset ι → σ)
    (focal i : ↥s) : ℝ :=
  if signal P label i = signal P label focal then 0 else 1

/-- The expected false-positive cost, weighted by the individual encounter law. -/
def misdirectedCost (P : Finpartition s) (focal : ↥s) (partners : ProbDist (↥s))
    (cFP : ℝ) (attack : ↥s → ℝ) : ℝ :=
  ∑ i : ↥s, if P.part (i : ι) = P.part (focal : ι) then
    partners.prob i * attack i * ErrorManagement.actCost cFP 0 else 0

/-- The expected false-negative cost, weighted by the individual encounter law. -/
def missedThreatCost (P : Finpartition s) (focal : ↥s) (partners : ProbDist (↥s))
    (cFN : ℝ) (attack : ↥s → ℝ) : ℝ :=
  ∑ i : ↥s, if P.part (i : ι) = P.part (focal : ι) then 0 else
    partners.prob i * (1 - attack i) * ErrorManagement.noActCost cFN 1

theorem cue_misdirected_cost (P : Finpartition s) (focal : ↥s) (partners : ProbDist (↥s))
    (cFP e : ℝ) :
    misdirectedCost P focal partners cFP (cueAggression P focal e) =
      (1 - overlap P focal partners) * e * cFP := by
  rw [← inGroupProbability_eq, Finset.sum_mul, Finset.sum_mul]
  unfold misdirectedCost
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : P.part (i : ι) = P.part (focal : ι) <;>
    simp [cueAggression, h, ErrorManagement.actCost]

/-- Cell-constant signals already rule out false positives under badge comparison. -/
theorem badge_misdirected_cost [DecidableEq σ] (P : Finpartition s) (label : Finset ι → σ)
    (focal : ↥s) (partners : ProbDist (↥s)) (cFP : ℝ) :
    misdirectedCost P focal partners cFP (badgeAggression P label focal) = 0 := by
  unfold misdirectedCost
  apply Finset.sum_eq_zero
  intro i _
  by_cases h : P.part (i : ι) = P.part (focal : ι) <;>
    simp [h, badgeAggression, signal]

/-- A reliable badge weakly lowers expected misdirected aggression cost.
The saving is the in-group encounter probability times the conditional error and cost. -/
theorem badge_misdirected_cost_reduction [DecidableEq σ] (P : Finpartition s)
    (label : Finset ι → σ) (focal : ↥s) (partners : ProbDist (↥s))
    {cFP e : ℝ} (hFP : 0 ≤ cFP) (he : 0 ≤ e) :
    misdirectedCost P focal partners cFP (badgeAggression P label focal) ≤
        misdirectedCost P focal partners cFP (cueAggression P focal e) ∧
      misdirectedCost P focal partners cFP (cueAggression P focal e) -
        misdirectedCost P focal partners cFP (badgeAggression P label focal) =
          (1 - overlap P focal partners) * e * cFP := by
  rw [cue_misdirected_cost, badge_misdirected_cost, sub_zero]
  exact ⟨mul_nonneg (mul_nonneg (sub_nonneg.mpr (overlap_le_one P focal partners)) he)
    hFP, rfl⟩

theorem cue_missed_threat_cost (P : Finpartition s) (focal : ↥s)
    (partners : ProbDist (↥s)) (cFN e : ℝ) :
    missedThreatCost P focal partners cFN (cueAggression P focal e) =
      overlap P focal partners * e * cFN := by
  unfold overlap
  rw [Finset.sum_mul, Finset.sum_mul]
  unfold missedThreatCost
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : P.part (i : ι) = P.part (focal : ι)
  · simp [h]
  · simp [cueAggression, h, ErrorManagement.noActCost]

theorem badge_missed_threat_cost [DecidableEq σ] (P : Finpartition s)
    {label : Finset ι → σ} (reliable : Set.InjOn label (↑P.parts : Set (Finset ι)))
    (focal : ↥s) (partners : ProbDist (↥s)) (cFN : ℝ) :
    missedThreatCost P focal partners cFN (badgeAggression P label focal) = 0 := by
  unfold missedThreatCost
  apply Finset.sum_eq_zero
  intro i _
  by_cases h : P.part (i : ι) = P.part (focal : ι) <;>
    simp [badgeAggression, signal_eq_iff_same_cell P reliable i focal, h]

/-- The gross advantage before paying the carrying cost is the sum of avoided
false-positive and false-negative losses. -/
def badgeBenefit [DecidableEq σ] (P : Finpartition s) (label : Finset ι → σ)
    (focal : ↥s) (partners : ProbDist (↥s)) (cFP cFN e : ℝ) : ℝ :=
  misdirectedCost P focal partners cFP (cueAggression P focal e) +
    missedThreatCost P focal partners cFN (cueAggression P focal e) -
      (misdirectedCost P focal partners cFP (badgeAggression P label focal) +
        missedThreatCost P focal partners cFN (badgeAggression P label focal))

theorem reliable_badge_benefit [DecidableEq σ] (P : Finpartition s)
    {label : Finset ι → σ} (reliable : Set.InjOn label (↑P.parts : Set (Finset ι)))
    (focal : ↥s) (partners : ProbDist (↥s)) (cFP cFN e : ℝ) :
    badgeBenefit P label focal partners cFP cFN e =
      e * (cFN - (1 - overlap P focal partners) * (cFN - cFP)) := by
  rw [badgeBenefit, cue_misdirected_cost, cue_missed_threat_cost, badge_misdirected_cost,
    badge_missed_threat_cost P reliable]
  ring

end Encounters

/-- The overlap threshold for positive cue error and a strictly greater cost of
missed threats. In the attainable regime this is `(b/e - cFP) / (cFN - cFP)`.
Capping it at one gives an empty adoption region when even certain out-group
encounters cannot pay the carrying cost. A negative threshold allows adoption
even at zero overlap. -/
def overlapThreshold (cFP cFN e b : ℝ) : ℝ :=
  1 - max 0 (cFN - b / e) / (cFN - cFP)

theorem overlap_threshold_eq_min {cFP cFN e b : ℝ} (hcost : cFP < cFN) :
    overlapThreshold cFP cFN e b = min 1 ((b / e - cFP) / (cFN - cFP)) := by
  have hgap : 0 < cFN - cFP := sub_pos.mpr hcost
  by_cases hpay : b / e ≤ cFN
  · have hraw : (b / e - cFP) / (cFN - cFP) ≤ 1 :=
      (div_le_one hgap).mpr (sub_le_sub_right hpay cFP)
    rw [overlapThreshold, max_eq_right (sub_nonneg.mpr hpay), min_eq_right hraw]
    apply (eq_div_iff hgap.ne').mpr
    rw [sub_mul, one_mul, div_mul_cancel₀ _ hgap.ne']
    ring
  · have hraw : 1 ≤ (b / e - cFP) / (cFN - cFP) :=
      (le_div_iff₀ hgap).mpr (by linarith [le_of_not_ge hpay])
    rw [overlapThreshold, max_eq_left (sub_nonpos.mpr (le_of_not_ge hpay)),
      zero_div, sub_zero, min_eq_left hraw]

/-- At a reliable tier, the strict advantage exceeds the carrying cost exactly above
the overlap threshold. At or below the threshold there is no strict advantage. -/
theorem reliable_badge_favoured_iff {ι σ : Type*} [DecidableEq ι] [DecidableEq σ]
    {s : Finset ι} (P : Finpartition s)
    {label : Finset ι → σ} (reliable : Set.InjOn label (↑P.parts : Set (Finset ι)))
    (focal : ↥s) (partners : ProbDist (↥s))
    {cFP cFN e b : ℝ} (hcost : cFP < cFN) (he : 0 < e) :
    b < badgeBenefit P label focal partners cFP cFN e ↔
      overlapThreshold cFP cFN e b < overlap P focal partners := by
  have hgap : 0 < cFN - cFP := sub_pos.mpr hcost
  have hq : 0 ≤ (1 - overlap P focal partners) * (cFN - cFP) :=
    mul_nonneg (sub_nonneg.mpr (overlap_le_one P focal partners)) hgap.le
  rw [reliable_badge_benefit P reliable, overlapThreshold, mul_comm e, ← div_lt_iff₀ he,
    sub_lt_comm, lt_div_iff₀ hgap, lt_max_iff, or_iff_right (not_lt.mpr hq), lt_sub_comm]

/-- A perfect cue leaves no decision losses for a reliable badge to avoid. -/
theorem reliable_badge_zero_cue_error {ι σ : Type*} [DecidableEq ι] [DecidableEq σ]
    {s : Finset ι} (P : Finpartition s)
    {label : Finset ι → σ} (reliable : Set.InjOn label (↑P.parts : Set (Finset ι)))
    (focal : ↥s) (partners : ProbDist (↥s)) (cFP cFN : ℝ) :
    badgeBenefit P label focal partners cFP cFN 0 = 0 := by
  rw [reliable_badge_benefit P reliable, zero_mul]

/-- Increasing cue error weakly lowers the overlap needed to pay a nonnegative cost. -/
theorem overlap_threshold_antitone_cue_error {cFP cFN b e₁ e₂ : ℝ}
    (hcost : cFP < cFN) (hb : 0 ≤ b) (he₁ : 0 < e₁) (he : e₁ ≤ e₂) :
    overlapThreshold cFP cFN e₂ b ≤ overlapThreshold cFP cFN e₁ b := by
  unfold overlapThreshold
  exact sub_le_sub_left
    (div_le_div_of_nonneg_right
      (max_le_max_left 0 (sub_le_sub_left (div_le_div_of_nonneg_left hb he₁ he) cFN))
      (sub_nonneg.mpr hcost.le)) 1

/-- The fall with cue error is strict when the carrying cost is positive and
adoption is attainable at the higher error. -/
theorem overlap_threshold_strictly_falls_with_cue_error {cFP cFN b e₁ e₂ : ℝ}
    (hcost : cFP < cFN) (hb : 0 < b) (he₁ : 0 < e₁) (he : e₁ < e₂)
    (hpay : b < e₂ * cFN) :
    overlapThreshold cFP cFN e₂ b < overlapThreshold cFP cFN e₁ b := by
  have hpay' : b / e₂ < cFN := by
    rw [div_lt_iff₀ (he₁.trans he), mul_comm]
    exact hpay
  unfold overlapThreshold
  apply sub_lt_sub_left
  apply div_lt_div_of_pos_right _ (sub_pos.mpr hcost)
  rw [max_lt_iff]
  exact ⟨lt_max_of_lt_right (sub_pos.mpr hpay'),
    lt_max_of_lt_right (sub_lt_sub_left (div_lt_div_of_pos_left hb he₁ he) cFN)⟩

/-- Increasing the cost of misdirected aggression weakly lowers the threshold,
holding the higher cost of a missed threat fixed. -/
theorem overlap_threshold_antitone_misdirected_cost {c₁ c₂ cFN e b : ℝ}
    (hcost : c₂ < cFN) (hc : c₁ ≤ c₂) :
    overlapThreshold c₂ cFN e b ≤ overlapThreshold c₁ cFN e b := by
  unfold overlapThreshold
  exact sub_le_sub_left
    (div_le_div_of_nonneg_left (le_max_left _ _) (sub_pos.mpr hcost)
      (sub_le_sub_left hc cFN)) 1

/-- The fall with misdirected-aggression cost is strict in the attainable regime. -/
theorem overlap_threshold_strictly_falls_with_misdirected_cost {c₁ c₂ cFN e b : ℝ}
    (hcost : c₂ < cFN) (hc : c₁ < c₂) (he : 0 < e) (hpay : b < e * cFN) :
    overlapThreshold c₂ cFN e b < overlapThreshold c₁ cFN e b := by
  have hpay' : b / e < cFN := by
    rw [div_lt_iff₀ he, mul_comm]
    exact hpay
  unfold overlapThreshold
  exact sub_lt_sub_left
    (div_lt_div_of_pos_left (lt_max_of_lt_right (sub_pos.mpr hpay')) (sub_pos.mpr hcost)
      (sub_lt_sub_left hc cFN)) 1

section Honesty

open Unification.Signalling.Classical
open Unification.Signalling.PhysicsLinks

/-- Incentives for the two-message Spence–Grafen profile are strict exactly
when the gain from passing as high lies between the genuine and imitation costs.
The sufficient direction is `SpenceGrafen.separating_of_differential`. -/
theorem strict_separating_profile_iff (game : SpenceGrafen) :
    game.StrictIC SpenceGrafen.separatingSend SpenceGrafen.separatingBelief ↔
      game.DifferentialCost := by
  constructor
  · intro hIC
    have hHigh := hIC .high .quiet (by decide)
    have hLow := hIC .low .ornate (by decide)
    simp only [SpenceGrafen.senderPayoff, SpenceGrafen.separatingSend,
      SpenceGrafen.separatingBelief, SpenceGrafen.wageOf, game.quiet_low, game.quiet_high,
      sub_zero] at hHigh hLow
    unfold SpenceGrafen.DifferentialCost SpenceGrafen.wageGap
    exact ⟨by linarith, by linarith⟩
  · intro h
    exact (SpenceGrafen.separating_of_differential game h).1

/-- Every strict separating equilibrium with correct on-path beliefs obeys the
differential cost condition. The low type would gain the high wage for free
by switching if the high type sent quiet. -/
theorem strict_separating_badge_requires_differential (game : SpenceGrafen)
    {send : SenderType → Msg} {belief : Msg → SenderType}
    (hSep : SpenceGrafen.Separating send) (hOn : SpenceGrafen.OnPath send belief)
    (hIC : game.StrictIC send belief) : game.DifferentialCost := by
  change send .low ≠ send .high at hSep
  cases hLow : send .low <;> cases hHigh : send .high
  · exact (hSep (hLow.trans hHigh.symm)).elim
  · have hs : send = SpenceGrafen.separatingSend := by
      funext t
      cases t <;> assumption
    have hb : belief = SpenceGrafen.separatingBelief := by
      funext msg
      cases msg
      · simpa only [hLow, SpenceGrafen.separatingBelief] using hOn .low
      · simpa only [hHigh, SpenceGrafen.separatingBelief] using hOn .high
    exact (strict_separating_profile_iff game).mp (by simpa only [hs, hb] using hIC)
  · have hBL : belief .ornate = .low := by simpa only [hLow] using hOn .low
    have hBH : belief .quiet = .high := by simpa only [hHigh] using hOn .high
    have hDeviation := hIC .low .quiet (by simp [hLow])
    simp only [SpenceGrafen.senderPayoff, SpenceGrafen.wageOf, hLow, hBL, hBH,
      game.quiet_low, sub_zero] at hDeviation
    exact False.elim (by linarith [game.wage_lt, game.cost_nonneg .low .ornate])
  · exact (hSep (hLow.trans hHigh.symm)).elim

/-- At a two-cell tier, assign the two sender types to distinct cells. Under
strict separation the induced badge identifies each cell and its sender type. -/
theorem spence_grafen_badge_reliable {ι : Type*} [DecidableEq ι] {s : Finset ι}
    (P : Finpartition s) {cellType : Finset ι → SenderType}
    (hType : Set.InjOn cellType (↑P.parts : Set (Finset ι))) {game : SpenceGrafen}
    (hIC : game.StrictIC SpenceGrafen.separatingSend SpenceGrafen.separatingBelief) :
    Set.InjOn (SpenceGrafen.separatingSend ∘ cellType) (↑P.parts : Set (Finset ι)) ∧
      ∀ i : ↥s, SpenceGrafen.separatingBelief
        (signal P (SpenceGrafen.separatingSend ∘ cellType) i) = cellType (P.part (i : ι)) := by
  obtain ⟨_, _, hDecode⟩ :=
    SpenceGrafen.separating_of_differential game ((strict_separating_profile_iff game).mp hIC)
  refine ⟨?_, fun i => hDecode (cellType (P.part (i : ι)))⟩
  intro a ha b hb h
  apply hType ha hb
  simpa only [Function.comp_apply, hDecode] using congrArg SpenceGrafen.separatingBelief h

/-- A registration that erases a uniform bit puts the Landauer floor on the
imitation cost in energy units (`Honesty.irreversible_cost_floor`). Strict
separation additionally requires the two-sided incentive window. -/
theorem irreversible_badge_separating_window {bath : ThermalBath}
    (B : Honesty.IrreversibleBadge bath) :
    bath.kT * Real.log 2 ≤ (B.game.cost .low .ornate : ℝ) ∧
      (B.game.StrictIC SpenceGrafen.separatingSend SpenceGrafen.separatingBelief ↔
        (B.game.cost .high .ornate : ℝ) < (B.game.wageGap : ℝ) ∧
          (B.game.wageGap : ℝ) < (B.game.cost .low .ornate : ℝ)) := by
  refine ⟨Honesty.irreversible_cost_floor B, (strict_separating_profile_iff B.game).trans ?_⟩
  unfold SpenceGrafen.DifferentialCost
  exact and_congr Rat.cast_lt.symm Rat.cast_lt.symm

end Honesty

section Multilevel

variable {ι σ : Type*} [DecidableEq ι] {s : Finset ι} {k : ℕ}

/-- For fixed encounters, merging cells weakly reduces the out-group probability. -/
theorem overlap_antitone_refinement {P Q : Finpartition s} (hPQ : P ≤ Q)
    (focal : ↥s) (partners : ProbDist (↥s)) :
    overlap Q focal partners ≤ overlap P focal partners := by
  unfold overlap
  apply Finset.sum_le_sum
  intro i _
  have h := (Nested.le_iff_samePart P Q).mp hPQ i i.property focal focal.property
  by_cases hi : P.part (i : ι) = P.part (focal : ι)
  · simp [hi, h hi]
  · simp only [hi, ite_false]
    split_ifs <;> simp [partners.nonneg i]

/-- Along the finite chain, overlap decreases weakly from finer to coarser tiers. -/
theorem tier_overlap_antitone (society : Nested.MultilevelSociety s k)
    (focal : ↥s) (partners : ProbDist (↥s)) :
    Antitone (fun tier : Fin (k + 1) => overlap (society.level tier) focal partners) := by
  have hlevels {a b : ℕ} (hab : a ≤ b) (hb : b ≤ k) : society.level a ≤ society.level b := by
    induction hab with
    | refl => exact le_rfl
    | @step m _ ih => exact (ih (Nat.le_of_succ_le hb)).trans (society.mono m hb)
  intro i j hij
  exact overlap_antitone_refinement (hlevels hij (Nat.le_of_lt_succ j.isLt)) focal partners

variable [DecidableEq σ]

/-- The finite set of tiers at which the avoided decision cost pays for the badge. -/
def favouredTiers (society : Nested.MultilevelSociety s k)
    (label : Fin (k + 1) → Finset ι → σ) (focal : ↥s) (partners : ProbDist (↥s))
    (cFP cFN e : ℝ) (carryingCost : Fin (k + 1) → ℝ) : Finset (Fin (k + 1)) :=
  Finset.univ.filter fun tier => carryingCost tier <
    badgeBenefit (society.level tier) (label tier) focal partners cFP cFN e

/-- The favoured tiers are exactly those whose overlap exceeds their own threshold. -/
theorem favoured_tiers_eq_threshold_crossings (society : Nested.MultilevelSociety s k)
    {label : Fin (k + 1) → Finset ι → σ}
    (reliable : ∀ tier : Fin (k + 1),
      Set.InjOn (label tier) (↑(society.level tier).parts : Set (Finset ι)))
    (focal : ↥s) (partners : ProbDist (↥s)) {cFP cFN e : ℝ}
    (hcost : cFP < cFN) (he : 0 < e) (carryingCost : Fin (k + 1) → ℝ) :
    favouredTiers society label focal partners cFP cFN e carryingCost =
      Finset.univ.filter fun tier : Fin (k + 1) =>
        overlapThreshold cFP cFN e (carryingCost tier) <
          overlap (society.level tier) focal partners := by
  ext tier
  simp only [favouredTiers, Finset.mem_filter, Finset.mem_univ, true_and]
  exact reliable_badge_favoured_iff _ (reliable tier) focal partners hcost he

/-- A common carrying cost makes the favoured tiers an initial segment of the chain. -/
theorem favoured_tiers_downward_closed (society : Nested.MultilevelSociety s k)
    {label : Fin (k + 1) → Finset ι → σ}
    (reliable : ∀ tier : Fin (k + 1),
      Set.InjOn (label tier) (↑(society.level tier).parts : Set (Finset ι)))
    (focal : ↥s) (partners : ProbDist (↥s)) {cFP cFN e : ℝ}
    (hcost : cFP < cFN) (he : 0 < e) (b : ℝ) {i j : Fin (k + 1)} (hij : i ≤ j)
    (hj : j ∈ favouredTiers society label focal partners cFP cFN e (fun _ => b)) :
    i ∈ favouredTiers society label focal partners cFP cFN e (fun _ => b) := by
  rw [favoured_tiers_eq_threshold_crossings society reliable focal partners hcost he] at hj ⊢
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact hj.trans_le (tier_overlap_antitone society focal partners hij)

end Multilevel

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

end Unification.Anthro.Badge
