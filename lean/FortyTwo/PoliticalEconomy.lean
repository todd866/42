/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import FortyTwo.Primitives
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Unification.Anthro.ErrorManagement

/-!
# Political Economy and Honour-Swarm Primitives for 42

Minimal self-contained formalization of the political-economy and honour-swarm games used
across the 42 literary and cross-tradition modules (mirroring
`Unification.Anthro.PoliticalEconomy.*` and `Unification.Anthro.Swarm.Veto`):

1. **Five-tier polity & monopoly on violence (`Tier`, `relocatedAlloc`,
   `enforcement_conservation`, `embodied_violence_revealed`, `total_violence_change_exact`,
   `violence_rises_iff`, `violence_falls_iff`, `court_relocation_reduces_violence_iff`).**
2. **Honour versus rule culture — static parameter game (`HonourParams`, `bestStrategy`,
   `honour_beats_rule_iff`, `honour_advantage_strictAnti_legitimacy`,
   `honour_advantage_strictAnti_reliability`, `same_individual_flips_under_parameters`)
   and dynamic predicate over histories (`IsHonourable`, `observed_yield_breaks_honour`,
   `honour_equilibrium_exists_iff`, `no_honour_equilibrium_without_visibility`,
   `strong_state_eliminates_honour_equilibrium`).**
3. **Rule lifecycle and corruption (`ruleDriftGap`, `ruleDriftGap_eq`,
   `ruleDriftGap_strictMono_drift`, `obsolete_rule_turns_negative`,
   `informalOverrideNetGain`, `informal_override_grease_regime`).**
4. **Honour-swarm veto clause and commander accountability (`vetoRouter`, `commanderPayoff`,
   `socialPayoff`, `deniability_incentivizes_skipping_veto`,
   `partial_liability_threshold_iff`, `full_accountability_removes_deniability_incentive`,
   `accountability_with_audit_log`).**
5. **Authority gradient and layered stack (`cutWeight`, `authorityTarget`,
   `steep_gradient_traps_near_authority_cut`, `bias_error_strictMono_gradient`,
   `shallow_gradient_recovers_structure`, `balancedCutMSE_lt_singleCutMSE`,
   `layeredStack_strictly_dominates_both`).**
6. **Mirror collapse and illegible enforcement (`mirror_collapse_symmetry`,
   `illegible_enforcement_zero_compliance_return`).**
-/

namespace FortyTwo.PoliticalEconomy

noncomputable section

open Finset BigOperators
open FortyTwo.Primitives

/-! ## 1. Five-Tier Polity and Monopoly on Violence -/

/-- Five nested institutional tiers: individual, unit/household, band/clan, community, state. -/
inductive Tier : Type
  | individual
  | unit
  | band
  | community
  | state
  deriving DecidableEq, Repr

instance : Fintype Tier where
  elems := {.individual, .unit, .band, .community, .state}
  complete := by
    intro t
    cases t <;> simp

/-- Sum of enforcement capacity held at the four sub-state tiers for individual `i`. -/
def lowerEnforcement {ι : Type*} (e : ι → Tier → ℝ) (i : ι) : ℝ :=
  e i .individual + e i .unit + e i .band + e i .community

/-- Total enforcement capacity across all five tiers for individual `i`. -/
def totalEnforcement {ι : Type*} (e : ι → Tier → ℝ) (i : ι) : ℝ :=
  ∑ t : Tier, e i t

/-- Realized violence incurred by individual `i` under per-tier violence rates `v`. -/
def realizedViolence {ι : Type*} (v : Tier → ℝ) (e : ι → Tier → ℝ) (i : ι) : ℝ :=
  ∑ t : Tier, v t * e i t

/-- Weighted average violence rate of the four lower tiers under allocation weights `w`. -/
def lowerViolenceRate (v : Tier → ℝ) (w : Tier → ℝ) : ℝ :=
  w .individual * v .individual + w .unit * v .unit +
    w .band * v .band + w .community * v .community

/-- Sum of lower-tier relocation weights. -/
def lowerWeightSum (w : Tier → ℝ) : ℝ :=
  w .individual + w .unit + w .band + w .community

/-- Enforcement allocation obtained by removing state-tier enforcement and relocating
`κ * e i .state` across lower tiers according to weights `w`. -/
def relocatedAlloc {ι : Type*} (e : ι → Tier → ℝ) (w : Tier → ℝ) (κ : ℝ) (i : ι) : Tier → ℝ
  | .state => 0
  | t => e i t + κ * e i .state * w t

private theorem sum_tier_eq (f : Tier → ℝ) :
    (∑ t : Tier, f t) =
      f .individual + f .unit + f .band + f .community + f .state := by
  change ({Tier.individual, Tier.unit, Tier.band, Tier.community, Tier.state} : Finset Tier).sum f = _
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    reduceCtorEq, or_self, not_false_eq_true]
  ring

theorem totalEnforcement_eq_lower_add_state {ι : Type*} (e : ι → Tier → ℝ) (i : ι) :
    totalEnforcement e i = lowerEnforcement e i + e i .state := by
  unfold totalEnforcement lowerEnforcement
  exact sum_tier_eq (e i)

/-- **Conservation / relocation theorem:** removing state enforcement while preserving demand
coverage raises lower-tier enforcement by at least the removed state capacity `e i .state`. -/
theorem enforcement_conservation {ι : Type*} {e e' : ι → Tier → ℝ} {d : ι → ℝ} {i : ι}
    (htight : totalEnforcement e i = d i)
    (hcover : d i ≤ totalEnforcement e' i)
    (hnostate : e' i .state = 0) :
    lowerEnforcement e i + e i .state ≤ lowerEnforcement e' i := by
  rw [totalEnforcement_eq_lower_add_state] at htight hcover
  rw [hnostate, add_zero] at hcover
  linarith

/-- **Embodied violence revealed:** when the state withdraws while exact demand is maintained,
the observable surge in lower-tier enforcement equals the previously latent state capacity. -/
theorem embodied_violence_revealed {ι : Type*} {e e' : ι → Tier → ℝ} {d : ι → ℝ} {i : ι}
    (htight : totalEnforcement e i = d i)
    (htight' : totalEnforcement e' i = d i)
    (hnostate : e' i .state = 0) :
    lowerEnforcement e' i - lowerEnforcement e i = e i .state := by
  rw [totalEnforcement_eq_lower_add_state] at htight htight'
  rw [hnostate, add_zero] at htight'
  linarith

/-- Under normalized weights (`lowerWeightSum w = 1`) and escalation `κ ≥ 1`, relocating state
enforcement still covers demand `d i`. -/
theorem relocated_meets_demand {ι : Type*} {e : ι → Tier → ℝ} {w : Tier → ℝ} {κ : ℝ}
    {d : ι → ℝ} {i : ι} (hw : lowerWeightSum w = 1) (hκ : 1 ≤ κ)
    (hstate : 0 ≤ e i .state) (hcover : d i ≤ totalEnforcement e i) :
    relocatedAlloc e w κ i .state = 0 ∧
      d i ≤ totalEnforcement (relocatedAlloc e w κ) i := by
  refine ⟨rfl, ?_⟩
  rw [totalEnforcement_eq_lower_add_state]
  have hlow : lowerEnforcement (relocatedAlloc e w κ) i =
      lowerEnforcement e i + κ * e i .state * lowerWeightSum w := by
    unfold lowerEnforcement relocatedAlloc lowerWeightSum
    ring
  rw [hlow, hw, mul_one]
  change d i ≤ lowerEnforcement e i + κ * e i .state + 0
  rw [totalEnforcement_eq_lower_add_state] at hcover
  nlinarith

/-- **Exact violence change under state-monopoly removal:**
`V(relocated) - V(state) = e i .state * (κ * lowerViolenceRate v w - v .state)`. -/
theorem total_violence_change_exact {ι : Type*} (v : Tier → ℝ) (e : ι → Tier → ℝ)
    (w : Tier → ℝ) (κ : ℝ) (i : ι) :
    realizedViolence v (relocatedAlloc e w κ) i - realizedViolence v e i =
      e i .state * (κ * lowerViolenceRate v w - v .state) := by
  unfold realizedViolence lowerViolenceRate
  rw [sum_tier_eq, sum_tier_eq]
  simp only [relocatedAlloc, mul_zero, add_zero]
  ring

/-- Removing state enforcement strictly raises realized violence iff
`v .state < κ * lowerViolenceRate v w`. -/
theorem violence_rises_iff {ι : Type*} {v : Tier → ℝ} {e : ι → Tier → ℝ}
    {w : Tier → ℝ} {κ : ℝ} {i : ι} (hpos : 0 < e i .state) :
    realizedViolence v e i < realizedViolence v (relocatedAlloc e w κ) i ↔
      v .state < κ * lowerViolenceRate v w := by
  rw [← sub_pos, total_violence_change_exact, mul_pos_iff_of_pos_left hpos, sub_pos]

/-- Removing state enforcement strictly lowers realized violence iff the state is predatory:
`κ * lowerViolenceRate v w < v .state`. -/
theorem violence_falls_iff {ι : Type*} {v : Tier → ℝ} {e : ι → Tier → ℝ}
    {w : Tier → ℝ} {κ : ℝ} {i : ι} (hpos : 0 < e i .state) :
    realizedViolence v (relocatedAlloc e w κ) i < realizedViolence v e i ↔
      κ * lowerViolenceRate v w < v .state := by
  rw [← sub_pos]
  have hneg : realizedViolence v e i - realizedViolence v (relocatedAlloc e w κ) i =
      e i .state * (v .state - κ * lowerViolenceRate v w) := by
    linarith [total_violence_change_exact v e w κ i]
  rw [hneg, mul_pos_iff_of_pos_left hpos, sub_pos]

/-- **Handing blood feud to a state court (inverse relocation):**
Moving escalated lower-tier feud enforcement (`relocatedAlloc eCourt w κ`) into a state court
(`eCourt`) strictly reduces realized violence iff `v .state < κ * lowerViolenceRate v w`. -/
theorem court_relocation_reduces_violence_iff {ι : Type*} {v : Tier → ℝ} {eCourt : ι → Tier → ℝ}
    {w : Tier → ℝ} {κ : ℝ} {i : ι} (hpos : 0 < eCourt i .state) :
    realizedViolence v eCourt i < realizedViolence v (relocatedAlloc eCourt w κ) i ↔
      v .state < κ * lowerViolenceRate v w :=
  violence_rises_iff hpos

/-! ## 2. Honour Versus Rule Culture (Static Parameters & Dynamic History Predicate) -/

/-- Institutional and payoff parameters faced by an individual. -/
structure HonourParams where
  /-- Perceived legitimacy of the state tier (`L ∈ [0, 1]`). -/
  legitimacy : ℝ
  /-- Enforcement reliability of the state tier (`r ∈ [0, 1]`). -/
  reliability : ℝ
  /-- Cost of being read as weak if an affront goes unanswered (`cW ≥ 0`). -/
  weaknessCost : ℝ
  /-- Direct physical/conflict cost of honour retaliation (`cH ≥ 0`). -/
  conflictCost : ℝ
  /-- State sanction penalty if caught retaliating (`sPen ≥ 0`). -/
  stateSanction : ℝ
  /-- Baseline dispute stakes at risk (`D > 0`). -/
  stakes : ℝ
  /-- Personal deterrence efficacy of honour retaliation (`η ∈ (0, 1]`). -/
  deterrence : ℝ

/-- Individual strategy choice: deference to the state (rule) or self-help retaliation (honour). -/
inductive Strategy : Type
  | rule
  | honour
  deriving DecidableEq, Repr

/-- Expected loss from deference to the state tier: `(1 - L * r) * (D + cW)`. -/
def lossRule (p : HonourParams) : ℝ :=
  (1 - p.legitimacy * p.reliability) * (p.stakes + p.weaknessCost)

/-- Expected loss from self-help honour retaliation: `(1 - η) * (D + cW) + cH + r * sPen`. -/
def lossHonour (p : HonourParams) : ℝ :=
  (1 - p.deterrence) * (p.stakes + p.weaknessCost) + p.conflictCost +
    p.reliability * p.stateSanction

/-- Net advantage of honour over rule-following (`lossRule - lossHonour`). -/
def honourAdvantage (p : HonourParams) : ℝ :=
  lossRule p - lossHonour p

/-- Optimal strategy chosen by an individual facing parameters `p`. -/
def bestStrategy (p : HonourParams) : Strategy :=
  if lossHonour p < lossRule p then .honour else .rule

/-- Reliability threshold below which honour strictly beats rule-following. -/
def reliabilityThreshold (L cW cH sPen D η : ℝ) : ℝ :=
  (η * (D + cW) - cH) / (L * (D + cW) + sPen)

/-- Legitimacy threshold below which honour strictly beats rule-following. -/
def legitimacyThreshold (r cW cH sPen D η : ℝ) : ℝ :=
  (η * (D + cW) - cH - r * sPen) / (r * (D + cW))

theorem honourAdvantage_eq (p : HonourParams) :
    honourAdvantage p =
      (p.deterrence * (p.stakes + p.weaknessCost) - p.conflictCost) -
        p.reliability * (p.legitimacy * (p.stakes + p.weaknessCost) + p.stateSanction) := by
  unfold honourAdvantage lossRule lossHonour
  ring

theorem honour_beats_rule_iff (p : HonourParams) :
    lossHonour p < lossRule p ↔
      p.reliability * (p.legitimacy * (p.stakes + p.weaknessCost) + p.stateSanction) <
        p.deterrence * (p.stakes + p.weaknessCost) - p.conflictCost := by
  have h := honourAdvantage_eq p
  unfold honourAdvantage at h
  constructor <;> intro hlt <;> linarith

theorem honour_iff_reliability_below_threshold (p : HonourParams)
    (hden : 0 < p.legitimacy * (p.stakes + p.weaknessCost) + p.stateSanction) :
    lossHonour p < lossRule p ↔
      p.reliability <
        reliabilityThreshold p.legitimacy p.weaknessCost p.conflictCost
          p.stateSanction p.stakes p.deterrence := by
  rw [honour_beats_rule_iff, reliabilityThreshold, lt_div_iff₀ hden]

theorem honour_iff_legitimacy_below_threshold (p : HonourParams)
    (hr : 0 < p.reliability) (hS : 0 < p.stakes + p.weaknessCost) :
    lossHonour p < lossRule p ↔
      p.legitimacy <
        legitimacyThreshold p.reliability p.weaknessCost p.conflictCost
          p.stateSanction p.stakes p.deterrence := by
  have hden : 0 < p.reliability * (p.stakes + p.weaknessCost) := mul_pos hr hS
  rw [honour_beats_rule_iff, legitimacyThreshold, lt_div_iff₀ hden]
  constructor <;> intro h <;> linarith

theorem honour_advantage_strictAnti_legitimacy {p₁ p₂ : HonourParams}
    (hr : p₁.reliability = p₂.reliability) (hW : p₁.weaknessCost = p₂.weaknessCost)
    (hH : p₁.conflictCost = p₂.conflictCost) (hS : p₁.stateSanction = p₂.stateSanction)
    (hD : p₁.stakes = p₂.stakes) (hη : p₁.deterrence = p₂.deterrence)
    (hrpos : 0 < p₁.reliability) (hstake : 0 < p₁.stakes + p₁.weaknessCost)
    (hL : p₁.legitimacy < p₂.legitimacy) :
    honourAdvantage p₂ < honourAdvantage p₁ := by
  rw [honourAdvantage_eq, honourAdvantage_eq, ← hr, ← hW, ← hH, ← hS, ← hD, ← hη]
  have hprod : 0 < p₁.reliability * (p₁.stakes + p₁.weaknessCost) := mul_pos hrpos hstake
  nlinarith

theorem honour_advantage_strictAnti_reliability {p₁ p₂ : HonourParams}
    (hL : p₁.legitimacy = p₂.legitimacy) (hW : p₁.weaknessCost = p₂.weaknessCost)
    (hH : p₁.conflictCost = p₂.conflictCost) (hS : p₁.stateSanction = p₂.stateSanction)
    (hD : p₁.stakes = p₂.stakes) (hη : p₁.deterrence = p₂.deterrence)
    (hden : 0 < p₁.legitimacy * (p₁.stakes + p₁.weaknessCost) + p₁.stateSanction)
    (hr : p₁.reliability < p₂.reliability) :
    honourAdvantage p₂ < honourAdvantage p₁ := by
  rw [honourAdvantage_eq, honourAdvantage_eq, ← hL, ← hW, ← hH, ← hS, ← hD, ← hη]
  nlinarith

theorem same_individual_flips_under_parameters {cW cH sPen D η : ℝ}
    (hgain : cH < η * (D + cW))
    (hstrict : (1 - η) * (D + cW) + cH + sPen ≥ 0) :
    let pLow : HonourParams := ⟨0, 0, cW, cH, sPen, D, η⟩
    let pHigh : HonourParams := ⟨1, 1, cW, cH, sPen, D, η⟩
    bestStrategy pLow = .honour ∧ bestStrategy pHigh = .rule := by
  dsimp only
  constructor
  · unfold bestStrategy
    have hlt : lossHonour ⟨0, 0, cW, cH, sPen, D, η⟩ < lossRule ⟨0, 0, cW, cH, sPen, D, η⟩ := by
      rw [honour_beats_rule_iff]
      simp only [zero_mul, sub_pos]
      exact hgain
    simp [hlt]
  · unfold bestStrategy
    have hge : ¬ lossHonour ⟨1, 1, cW, cH, sPen, D, η⟩ < lossRule ⟨1, 1, cW, cH, sPen, D, η⟩ := by
      rw [honour_beats_rule_iff, not_lt]
      simp only [one_mul]
      linarith
    simp [hge]

/-! ### Part 2: Honour as a Predicate Over Histories and Belief Hierarchies -/

open scoped Classical

inductive Response : Type
  | retaliate
  | yield
  deriving DecidableEq, Repr

structure Event (Sit : Type*) where
  situation : Sit
  response : Response
  observed : Bool
  deriving DecidableEq, Repr

abbrev History (Sit : Type*) := List (Event Sit)

abbrev Disposition (Sit : Type*) := History Sit → Sit → Response

def NoObservedYield {Sit : Type*} (h : History Sit) : Prop :=
  ∀ e ∈ h, e.observed = true → e.response = .retaliate

structure BeliefHierarchy (Sit : Type*) where
  level : ℕ → History Sit → Prop
  nested : ∀ n h, level (n + 1) h → level n h

def CommonKnowledgeRetaliation {Sit : Type*} (B : BeliefHierarchy Sit) (h : History Sit) : Prop :=
  ∀ n : ℕ, B.level n h

/-- **Honour as a predicate over histories and iterated third-party beliefs.** -/
def IsHonourable {Sit : Type*} (B : BeliefHierarchy Sit) (h : History Sit) : Prop :=
  NoObservedYield h ∧ CommonKnowledgeRetaliation B h

def canonicalBeliefs (Sit : Type*) : BeliefHierarchy Sit where
  level := fun _ h => NoObservedYield h
  nested := fun _ _ hp => hp

theorem observed_yield_breaks_honour {Sit : Type*} (B : BeliefHierarchy Sit)
    (h : History Sit) (σ : Sit) :
    ¬ IsHonourable B (⟨σ, .yield, true⟩ :: h) := by
  rintro ⟨hno, _⟩
  have hret := hno ⟨σ, .yield, true⟩ (List.mem_cons_self ..) rfl
  cases hret

theorem observed_yield_collapses_canonical_hierarchy {Sit : Type*}
    (h : History Sit) (σ : Sit) (n : ℕ) :
    ¬ (canonicalBeliefs Sit).level n (⟨σ, .yield, true⟩ :: h) := by
  intro hno
  have hret := hno ⟨σ, .yield, true⟩ (List.mem_cons_self ..) rfl
  cases hret

theorem unobserved_event_preserves_canonical_honour {Sit : Type*}
    (h : History Sit) (σ : Sit) (r : Response) :
    IsHonourable (canonicalBeliefs Sit) (⟨σ, r, false⟩ :: h) ↔
      IsHonourable (canonicalBeliefs Sit) h := by
  unfold IsHonourable CommonKnowledgeRetaliation canonicalBeliefs NoObservedYield
  simp only [List.mem_cons]
  constructor
  · rintro ⟨hno, _⟩
    exact ⟨fun e he => hno e (Or.inr he), fun _ e he => hno e (Or.inr he)⟩
  · rintro ⟨hno, _⟩
    have hcons : ∀ e, e = ⟨σ, r, false⟩ ∨ e ∈ h → e.observed = true → e.response = .retaliate := by
      rintro e (rfl | he) hobs
      · cases hobs
      · exact hno e he hobs
    exact ⟨hcons, fun _ => hcons⟩

theorem observed_retaliation_preserves_canonical_honour {Sit : Type*}
    (h : History Sit) (σ : Sit) :
    IsHonourable (canonicalBeliefs Sit) (⟨σ, .retaliate, true⟩ :: h) ↔
      IsHonourable (canonicalBeliefs Sit) h := by
  unfold IsHonourable CommonKnowledgeRetaliation canonicalBeliefs NoObservedYield
  simp only [List.mem_cons]
  constructor
  · rintro ⟨hno, _⟩
    exact ⟨fun e he => hno e (Or.inr he), fun _ e he => hno e (Or.inr he)⟩
  · rintro ⟨hno, _⟩
    have hcons : ∀ e, e = ⟨σ, .retaliate, true⟩ ∨ e ∈ h →
        e.observed = true → e.response = .retaliate := by
      rintro e (rfl | he) hobs
      · rfl
      · exact hno e he hobs
    exact ⟨hcons, fun _ => hcons⟩

structure RepeatedHonourParams where
  visibility : ℝ
  repValue : ℝ
  stateLegitimacy : ℝ
  stateReliability : ℝ
  conflictCost : ℝ
  stateSanction : ℝ
  stakes : ℝ
  deterrence : ℝ

def continuationPayoff {Sit : Type*} (p : RepeatedHonourParams) (B : BeliefHierarchy Sit)
    (h : History Sit) (a : Response) : ℝ :=
  let repOnRetaliate : ℝ := if IsHonourable B h then p.repValue else 0
  let repOnYield : ℝ := if IsHonourable B h then (1 - p.visibility) * p.repValue else 0
  match a with
  | .retaliate => -((1 - p.deterrence) * p.stakes + p.conflictCost +
      p.stateReliability * p.stateSanction) + repOnRetaliate
  | .yield => -((1 - p.stateLegitimacy * p.stateReliability) * p.stakes) + repOnYield

theorem continuationPayoff_diff_on_honourable {Sit : Type*} (p : RepeatedHonourParams)
    (B : BeliefHierarchy Sit) {h : History Sit} (hh : IsHonourable B h) :
    continuationPayoff p B h .retaliate - continuationPayoff p B h .yield =
      (p.deterrence * p.stakes + p.visibility * p.repValue) -
        (p.stateReliability * (p.stateLegitimacy * p.stakes + p.stateSanction) +
          p.conflictCost) := by
  unfold continuationPayoff
  simp only [hh, ↓reduceIte]
  ring

theorem continuationPayoff_diff_on_dishonoured {Sit : Type*} (p : RepeatedHonourParams)
    (B : BeliefHierarchy Sit) {h : History Sit} (hh : ¬ IsHonourable B h) :
    continuationPayoff p B h .retaliate - continuationPayoff p B h .yield =
      p.deterrence * p.stakes -
        (p.stateReliability * (p.stateLegitimacy * p.stakes + p.stateSanction) +
          p.conflictCost) := by
  unfold continuationPayoff
  simp only [hh, ↓reduceIte]
  ring

def IsHonourEquilibrium {Sit : Type*} (p : RepeatedHonourParams)
    (B : BeliefHierarchy Sit) (π : Disposition Sit) : Prop :=
  (∀ h : History Sit, IsHonourable B h → ∀ σ : Sit, π h σ = .retaliate) ∧
    (∀ (h : History Sit) (σ : Sit) (π' : Disposition Sit),
      continuationPayoff p B h (π' h σ) ≤ continuationPayoff p B h (π h σ))

def predicateHonourDisposition {Sit : Type*} (B : BeliefHierarchy Sit) : Disposition Sit :=
  fun h _ => if IsHonourable B h then .retaliate else .yield

theorem honour_equilibrium_exists_iff {Sit : Type*} [Nonempty Sit]
    (p : RepeatedHonourParams) (B : BeliefHierarchy Sit)
    (hHon : ∃ h₀ : History Sit, IsHonourable B h₀)
    (hNoImm : p.deterrence * p.stakes ≤
      p.stateReliability * (p.stateLegitimacy * p.stakes + p.stateSanction) + p.conflictCost) :
    (∃ π : Disposition Sit, IsHonourEquilibrium p B π) ↔
      p.stateReliability * (p.stateLegitimacy * p.stakes + p.stateSanction) + p.conflictCost ≤
        p.deterrence * p.stakes + p.visibility * p.repValue := by
  constructor
  · rintro ⟨π, hret, hopt⟩
    obtain ⟨h₀, hh₀⟩ := hHon
    obtain ⟨σ₀⟩ := ‹Nonempty Sit›
    have hπ := hret h₀ hh₀ σ₀
    have hdev := hopt h₀ σ₀ (fun _ _ => .yield)
    rw [hπ] at hdev
    have hdiff := continuationPayoff_diff_on_honourable p B hh₀
    linarith
  · intro hcond
    refine ⟨predicateHonourDisposition B, ?_, ?_⟩
    · intro h hh σ
      unfold predicateHonourDisposition
      simp [hh]
    · intro h σ π'
      unfold predicateHonourDisposition
      by_cases hh : IsHonourable B h
      · simp only [hh, ↓reduceIte]
        cases π' h σ with
        | retaliate => exact le_rfl
        | yield =>
          have hdiff := continuationPayoff_diff_on_honourable p B hh
          linarith
      · simp only [hh, ↓reduceIte]
        cases π' h σ with
        | yield => exact le_rfl
        | retaliate =>
          have hdiff := continuationPayoff_diff_on_dishonoured p B hh
          linarith

theorem no_honour_equilibrium_without_visibility {Sit : Type*} [Nonempty Sit]
    (p : RepeatedHonourParams) (B : BeliefHierarchy Sit)
    (hHon : ∃ h₀ : History Sit, IsHonourable B h₀)
    (hvis : p.visibility = 0)
    (hstrict : p.deterrence * p.stakes <
      p.stateReliability * (p.stateLegitimacy * p.stakes + p.stateSanction) + p.conflictCost) :
    ∀ π : Disposition Sit, ¬ IsHonourEquilibrium p B π := by
  intro π hEq
  have hiff := (honour_equilibrium_exists_iff p B hHon hstrict.le).mp ⟨π, hEq⟩
  rw [hvis, zero_mul, add_zero] at hiff
  linarith

theorem strong_state_eliminates_honour_equilibrium {Sit : Type*} [Nonempty Sit]
    (p : RepeatedHonourParams) (B : BeliefHierarchy Sit)
    (hHon : ∃ h₀ : History Sit, IsHonourable B h₀)
    (hstrong : p.deterrence * p.stakes + p.visibility * p.repValue <
      p.stateReliability * (p.stateLegitimacy * p.stakes + p.stateSanction) + p.conflictCost)
    (hvisRep : 0 ≤ p.visibility * p.repValue) :
    ∀ π : Disposition Sit, ¬ IsHonourEquilibrium p B π := by
  intro π hEq
  have hNoImm : p.deterrence * p.stakes ≤
      p.stateReliability * (p.stateLegitimacy * p.stakes + p.stateSanction) + p.conflictCost := by
    linarith
  have hiff := (honour_equilibrium_exists_iff p B hHon hNoImm).mp ⟨π, hEq⟩
  linarith

/-! ## 3. Rule Lifecycle and Corruption -/

/-- Exact quadratic shortfall of `multilevelWelfare` below `goodOptimum`. -/
theorem multilevelWelfare_diff_from_optimum {B k θ a : ℝ} (hk : -1 < k) :
    multilevelWelfare B k θ (goodOptimum B k θ) - multilevelWelfare B k θ a =
      (1 + k) * (a - goodOptimum B k θ) ^ 2 := by
  have h1k : 1 + k ≠ 0 := by linarith
  unfold multilevelWelfare goodOptimum
  field_simp [h1k]
  ring

/-- Welfare gap incurred by rigidly enforcing a rule frozen at its founding optimum
`a₀ = goodOptimum B k θ₀` after the world has drifted to condition `θ`. -/
def ruleDriftGap (B k θ₀ θ : ℝ) : ℝ :=
  multilevelWelfare B k θ (goodOptimum B k θ) -
    multilevelWelfare B k θ (goodOptimum B k θ₀)

/-- **Exact closed form of rule-lifecycle drift gap:**
`ruleDriftGap B k θ₀ θ = k^2 * B^2 * (θ - θ₀)^2 / (1 + k)`. -/
theorem ruleDriftGap_eq {B k θ₀ θ : ℝ} (hk : -1 < k) :
    ruleDriftGap B k θ₀ θ = k ^ 2 * B ^ 2 * (θ - θ₀) ^ 2 / (1 + k) := by
  have h1k : 1 + k ≠ 0 := by linarith
  unfold ruleDriftGap
  rw [multilevelWelfare_diff_from_optimum hk]
  unfold goodOptimum
  field_simp [h1k]
  ring

/-- **Welfare gap grows strictly with world drift `|θ - θ₀|`:** whenever `B > 0`, `k > 0`,
and `|θ₁ - θ₀| < |θ₂ - θ₀|`, the drift gap strictly increases. -/
theorem ruleDriftGap_strictMono_drift {B k θ₀ θ₁ θ₂ : ℝ}
    (hB : 0 < B) (hk : 0 < k) (hdrift : |θ₁ - θ₀| < |θ₂ - θ₀|) :
    ruleDriftGap B k θ₀ θ₁ < ruleDriftGap B k θ₀ θ₂ := by
  have h1k : 0 < 1 + k := by linarith
  rw [ruleDriftGap_eq (by linarith), ruleDriftGap_eq (by linarith)]
  have hsq : (θ₁ - θ₀) ^ 2 < (θ₂ - θ₀) ^ 2 := by
    have h := sq_lt_sq.mpr hdrift
    exact h
  have hcoef : 0 < k ^ 2 * B ^ 2 := mul_pos (sq_pos_of_pos hk) (sq_pos_of_pos hB)
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hsq hcoef) h1k

/-- Effective action achieved when informal override / corruption shifts a frozen rule `a₀`
a fraction `γ` of the way toward the current interior optimum `aStar`. -/
def informalOverrideAction (a₀ aStar γ : ℝ) : ℝ :=
  a₀ + γ * (aStar - a₀)

/-- Net welfare change from routing transactions through an informal override of fraction `γ`
at side-payment/friction cost `cCorr`. -/
def informalOverrideNetGain (B k θ θ₀ γ cCorr : ℝ) : ℝ :=
  (multilevelWelfare B k θ (informalOverrideAction (goodOptimum B k θ₀) (goodOptimum B k θ) γ) -
    multilevelWelfare B k θ (goodOptimum B k θ₀)) - cCorr

/-- **Exact grease-regime identity for informal override / corruption:**
Moving a fraction `γ` from a stale frozen rule `goodOptimum B k θ₀` toward the current
optimum `goodOptimum B k θ` raises gross welfare by `γ * (2 - γ) * ruleDriftGap B k θ₀ θ`. -/
theorem informal_override_gross_gain_eq {B k θ θ₀ γ : ℝ} (hk : -1 < k) :
    multilevelWelfare B k θ (informalOverrideAction (goodOptimum B k θ₀) (goodOptimum B k θ) γ) -
        multilevelWelfare B k θ (goodOptimum B k θ₀) =
      γ * (2 - γ) * ruleDriftGap B k θ₀ θ := by
  have h1 := multilevelWelfare_diff_from_optimum (B := B) (k := k) (θ := θ)
    (a := goodOptimum B k θ₀) hk
  have h2 := multilevelWelfare_diff_from_optimum (B := B) (k := k) (θ := θ)
    (a := informalOverrideAction (goodOptimum B k θ₀) (goodOptimum B k θ) γ) hk
  unfold ruleDriftGap informalOverrideAction at *
  have hsub : goodOptimum B k θ₀ + γ * (goodOptimum B k θ - goodOptimum B k θ₀) -
      goodOptimum B k θ = (1 - γ) * (goodOptimum B k θ₀ - goodOptimum B k θ) := by ring
  rw [hsub] at h2
  have hdiff : multilevelWelfare B k θ (goodOptimum B k θ₀ + γ * (goodOptimum B k θ - goodOptimum B k θ₀)) -
      multilevelWelfare B k θ (goodOptimum B k θ₀) =
      (1 + k) * (goodOptimum B k θ₀ - goodOptimum B k θ) ^ 2 -
        (1 + k) * ((1 - γ) * (goodOptimum B k θ₀ - goodOptimum B k θ)) ^ 2 := by
    linarith
  rw [hdiff, h1]
  ring

/-- **Grease regime and formal-reset dominance:**
For any `γ ∈ (0, 1]` and `k ≥ 0`:
1. Informal override strictly raises net welfare over strict enforcement of the stale rule
   iff `cCorr < γ * (2 - γ) * ruleDriftGap B k θ₀ θ`.
2. Resetting the code formally (`θ₀ := θ`, zero friction) eliminates the drift gap completely
   (`ruleDriftGap B k θ θ = 0`). -/
theorem informal_override_grease_regime {B k θ θ₀ γ cCorr : ℝ} (hk : 0 ≤ k) :
    (0 < informalOverrideNetGain B k θ θ₀ γ cCorr ↔
        cCorr < γ * (2 - γ) * ruleDriftGap B k θ₀ θ) ∧
      ruleDriftGap B k θ θ = 0 := by
  have hgross := informal_override_gross_gain_eq (B := B) (k := k) (θ := θ) (θ₀ := θ₀)
    (γ := γ) (by linarith)
  refine ⟨?_, ?_⟩
  · unfold informalOverrideNetGain
    rw [hgross]
    constructor <;> intro h <;> linarith
  · rw [ruleDriftGap_eq (by linarith)]
    ring

/-! ## 4. Honour-Swarm Veto Clause and Commander Accountability -/

inductive ActionKind : Type
  | general
  | individualVerdict
  deriving DecidableEq, Repr

inductive Executor : Type
  | agent
  | commander
  deriving DecidableEq, Repr

/-- The veto clause: agents act freely on general tasks; individual verdicts route to the commander. -/
def vetoRouter : ActionKind → Executor
  | .general => .agent
  | .individualVerdict => .commander

/-- Unsupervised rule execution without commander veto. -/
def unsupervisedRouter : ActionKind → Executor
  | _ => .agent

/-- Commander's private payoff when bearing share `liabilityShare ∈ [0, 1]` of harm. -/
def commanderPayoff (taskValue reviewCost liabilityShare harm : ℝ) : ℝ :=
  taskValue - reviewCost - liabilityShare * harm

/-- Social net payoff including full review cost and full harm. -/
def socialPayoff (taskValue reviewCost harm : ℝ) : ℝ :=
  taskValue - reviewCost - harm

/-- Individual-level harm saved by routing an individual verdict to a high-D commander. -/
def vetoHarmSaving (q e eCmd cFP : ℝ) : ℝ :=
  (1 - q) * (e - eCmd) * cFP

/-- **Plausible deniability incentivizes skipping the veto:**
Under `liabilityShare = 0`, any positive review cost `cReview > 0` makes skipping the veto
privately better for the commander even when exercising it is strictly socially optimal. -/
theorem deniability_incentivizes_skipping_veto (taskValue cReview hUnsup hVeto : ℝ)
    (hrev : 0 < cReview) (hsocial : cReview < hUnsup - hVeto) :
    commanderPayoff taskValue cReview 0 hVeto < commanderPayoff taskValue 0 0 hUnsup ∧
      socialPayoff taskValue 0 hUnsup < socialPayoff taskValue cReview hVeto := by
  unfold commanderPayoff socialPayoff
  exact ⟨by linarith, by linarith⟩

/-- **Exact partial-liability threshold:** when the veto saves positive harm, exercising it is
privately optimal iff `cReview / (hUnsup - hVeto) ≤ liabilityShare`.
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

/-- Under full accountability (`liabilityShare = 1`), private commander payoff equals social payoff. -/
theorem full_accountability_equals_social_payoff (taskValue reviewCost harm : ℝ) :
    commanderPayoff taskValue reviewCost 1 harm = socialPayoff taskValue reviewCost harm := by
  unfold commanderPayoff socialPayoff
  ring

/-- **Full accountability aligns commander veto incentives with social welfare.** -/
theorem full_accountability_removes_deniability_incentive
    (taskValue cReview hUnsup hVeto : ℝ) :
    commanderPayoff taskValue cReview 1 hVeto - commanderPayoff taskValue 0 1 hUnsup =
        (hUnsup - hVeto) - cReview ∧
      (commanderPayoff taskValue 0 1 hUnsup < commanderPayoff taskValue cReview 1 hVeto ↔
        cReview < hUnsup - hVeto) := by
  unfold commanderPayoff
  exact ⟨by ring, ⟨fun h => by linarith, fun h => by linarith⟩⟩

/-- **Accountability paired with an append-only audit log:** harms cannot be erased from the record. -/
theorem accountability_with_audit_log {Ctx Act Log : Type*}
    (L : AppendOnlyLog Ctx Act Log) (hist : EventLog Ctx Act)
    (harmOf : EventLog Ctx Act → ℝ)
    (taskValue cReview hUnsup hVeto : ℝ)
    (hrec : harmOf hist = hUnsup) (hworth : cReview < hUnsup - hVeto) :
    commanderPayoff taskValue 0 1 (harmOf (L.read (L.replay hist))) <
      commanderPayoff taskValue cReview 1 hVeto := by
  rw [L.faithful hist, hrec]
  exact (full_accountability_removes_deniability_incentive taskValue cReview hUnsup hVeto).2.mpr hworth

/-! ## 5. Authority Gradient and the Layered Stack -/

/-- Authority-gradient weight on definitional cut `j : Fin m` with extra weight `g ≥ 0` on cut `0`. -/
def cutWeight (m : ℕ) (g : ℝ) (j : Fin m) : ℝ :=
  if j.val = 0 then (1 + g) / ((m : ℝ) + g) else 1 / ((m : ℝ) + g)

/-- Shallow-gradient unweighted average across `m` definitional cuts. -/
def balancedMean {m : ℕ} (y : Fin m → ℝ) : ℝ :=
  (∑ j : Fin m, y j) / (m : ℝ)

/-- Authority-gradient weighted target estimate across `m` definitional cuts. -/
def authorityTarget {m : ℕ} (y : Fin m → ℝ) (g : ℝ) : ℝ :=
  ∑ j : Fin m, cutWeight m g j * y j

theorem authorityTarget_eq_convex_combo {m : ℕ} (hm : 0 < m) (y : Fin m → ℝ)
    {g : ℝ} (hg : 0 ≤ g) :
    authorityTarget y g =
      ((m : ℝ) / ((m : ℝ) + g)) * balancedMean y +
        (g / ((m : ℝ) + g)) * y ⟨0, hm⟩ := by
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hden : (m : ℝ) + g ≠ 0 := by linarith
  unfold authorityTarget balancedMean
  have hsplit : ∑ j : Fin m, cutWeight m g j * y j =
      (∑ j : Fin m, (1 / ((m : ℝ) + g)) * y j) +
        ∑ j : Fin m, (if j = ⟨0, hm⟩ then (g / ((m : ℝ) + g)) * y j else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold cutWeight
    by_cases hj : j = ⟨0, hm⟩
    · subst hj; simp; ring
    · have hval : j.val ≠ 0 := fun h => hj (Fin.ext h)
      simp [hj, hval]
  rw [hsplit, ← Finset.mul_sum, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ite_true]
  field_simp [hmR.ne', hden]

theorem authorityTarget_sub_balancedMean {m : ℕ} (hm : 0 < m) (y : Fin m → ℝ)
    {g : ℝ} (hg : 0 ≤ g) :
    authorityTarget y g - balancedMean y =
      (g / ((m : ℝ) + g)) * (y ⟨0, hm⟩ - balancedMean y) := by
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hden : (m : ℝ) + g ≠ 0 := by linarith
  rw [authorityTarget_eq_convex_combo hm y hg]
  field_simp [hden]
  ring

theorem authorityTarget_sub_authorityCut {m : ℕ} (hm : 0 < m) (y : Fin m → ℝ)
    {g : ℝ} (hg : 0 ≤ g) :
    authorityTarget y g - y ⟨0, hm⟩ =
      ((m : ℝ) / ((m : ℝ) + g)) * (balancedMean y - y ⟨0, hm⟩) := by
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hden : (m : ℝ) + g ≠ 0 := by linarith
  rw [authorityTarget_eq_convex_combo hm y hg]
  field_simp [hden]
  ring

/-- **Shallow gradient (`g = 0`) recovers the balanced multi-cut structure exactly.** -/
theorem shallow_gradient_recovers_structure {m : ℕ} (hm : 0 < m) (y : Fin m → ℝ) :
    authorityTarget y 0 = balancedMean y := by
  have h := authorityTarget_sub_balancedMean hm y le_rfl
  simp only [zero_div, zero_mul] at h
  linarith

/-- **Steep gradient traps the learner arbitrarily close to the authority cut `y 0`.** -/
theorem steep_gradient_traps_near_authority_cut {m : ℕ} (hm : 0 < m) (y : Fin m → ℝ)
    {g ε : ℝ} (hg : 0 ≤ g) (hε : 0 < ε)
    (hsteep : (m : ℝ) * |balancedMean y - y ⟨0, hm⟩| / ε < g) :
    |authorityTarget y g - y ⟨0, hm⟩| < ε := by
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hden : 0 < (m : ℝ) + g := by linarith
  rw [authorityTarget_sub_authorityCut hm y hg, abs_mul,
    abs_of_pos (div_pos hmR hden), div_mul_eq_mul_div, div_lt_iff₀ hden]
  have h1 : (m : ℝ) * |balancedMean y - y ⟨0, hm⟩| < g * ε :=
    (div_lt_iff₀ hε).mp hsteep
  have h2 : 0 < (m : ℝ) * ε := mul_pos hmR hε
  linarith

/-- Structural bias rises strictly with authority gradient `g` whenever `y 0 ≠ balancedMean y`. -/
theorem bias_error_strictMono_gradient {m : ℕ} (hm : 0 < m) (y : Fin m → ℝ)
    {g₁ g₂ : ℝ} (hg₁ : 0 ≤ g₁) (hg : g₁ < g₂)
    (hbias : y ⟨0, hm⟩ ≠ balancedMean y) :
    |authorityTarget y g₁ - balancedMean y| < |authorityTarget y g₂ - balancedMean y| := by
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hg₂ : 0 ≤ g₂ := le_trans hg₁ hg.le
  have hd₁ : 0 < (m : ℝ) + g₁ := by linarith
  have hd₂ : 0 < (m : ℝ) + g₂ := by linarith
  rw [authorityTarget_sub_balancedMean hm y hg₁, authorityTarget_sub_balancedMean hm y hg₂,
    abs_mul, abs_mul, abs_of_nonneg (div_nonneg hg₁ hd₁.le),
    abs_of_nonneg (div_nonneg hg₂ hd₂.le)]
  have hpos : 0 < |y ⟨0, hm⟩ - balancedMean y| := abs_pos.mpr (sub_ne_zero.mpr hbias)
  have hfrac : g₁ / ((m : ℝ) + g₁) < g₂ / ((m : ℝ) + g₂) := by
    rw [div_lt_div_iff₀ hd₁ hd₂]
    nlinarith
  exact mul_lt_mul_of_pos_right hfrac hpos

/-- MSE of repeating `n` inferences inside a fixed biased authority cut: `δ^2 + sampleVar / n`. -/
def singleCutMSE (δ sampleVar : ℝ) (n : ℕ) : ℝ :=
  δ ^ 2 + sampleVar / (n : ℝ)

/-- MSE of balancing `n` inferences across `m` cuts under shallow gradient: `sampleVar / (m * n)`. -/
def balancedCutMSE (sampleVar : ℝ) (m n : ℕ) : ℝ :=
  sampleVar / ((m : ℝ) * (n : ℝ))

theorem balancedCutMSE_lt_singleCutMSE {δ sampleVar : ℝ} {m n : ℕ}
    (hδ : δ ≠ 0) (hvar : 0 ≤ sampleVar) (hm : 0 < m) (hn : 0 < n) :
    balancedCutMSE sampleVar m n < singleCutMSE δ sampleVar n := by
  have hmR : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hmn : (n : ℝ) ≤ (m : ℝ) * (n : ℝ) := by nlinarith
  have hle : sampleVar / ((m : ℝ) * (n : ℝ)) ≤ sampleVar / (n : ℝ) :=
    div_le_div_of_nonneg_left hvar hnR hmn
  have hδpos : 0 < δ ^ 2 := sq_pos_of_ne_zero hδ
  unfold balancedCutMSE singleCutMSE
  linarith

/-- Combined loss of a two-layer architecture: `lam * truthMSE + verdictLoss`. -/
def combinedSystemLoss (lam truthMSE verdictLoss : ℝ) : ℝ :=
  lam * truthMSE + verdictLoss

/-- Verdict misclassification loss at overlap `q`, error `e`, false-positive cost `cFP`,
and false-negative cost `cFN`. -/
def verdictLoss (q cFP cFN e : ℝ) : ℝ :=
  (1 - q) * e * cFP + q * e * cFN

/-- **Layered stack strictly dominates both censoring truth and direct low-D verdicts.** -/
theorem layeredStack_strictly_dominates_both {withinVar betweenVar q cFP cFN eLow eHigh lam : ℝ}
    (hbetween : 0 < betweenVar) (hlam : 0 < lam) (herr : eHigh < eLow)
    (hcost : 0 < (1 - q) * cFP + q * cFN) :
    combinedSystemLoss lam withinVar (verdictLoss q cFP cFN eHigh) <
        combinedSystemLoss lam (withinVar + betweenVar) (verdictLoss q cFP cFN eHigh) ∧
      combinedSystemLoss lam withinVar (verdictLoss q cFP cFN eHigh) <
        combinedSystemLoss lam withinVar (verdictLoss q cFP cFN eLow) := by
  unfold combinedSystemLoss verdictLoss
  have h1 : 0 < lam * betweenVar := mul_pos hlam hbetween
  have h2 : ((1 - q) * eLow * cFP + q * eLow * cFN) -
      ((1 - q) * eHigh * cFP + q * eHigh * cFN) =
      (eLow - eHigh) * ((1 - q) * cFP + q * cFN) := by ring
  have h3 : 0 < (eLow - eHigh) * ((1 - q) * cFP + q * cFN) :=
    mul_pos (sub_pos.mpr herr) hcost
  exact ⟨by linarith, by linarith⟩

/-! ## 6. Mirror Boundary Collapse and Illegible Enforcement (Override Without Code) -/

/-- **Exact mirror symmetry of the two single-axis boundaries:**
At balanced conditions `θ = 1 / 2`, strict rule without override (`a = 0`) and arbitrary
unconstrained power without rule (`a = B`) suffer the exact same nonpositive welfare collapse,
strictly below the positive interior balance `a = B / 2`. -/
theorem mirror_collapse_symmetry {B k : ℝ} (hB : 0 < B) (hk : 0 ≤ k) :
    multilevelWelfare B k (1 / 2) 0 = multilevelWelfare B k (1 / 2) B ∧
      multilevelWelfare B k (1 / 2) 0 ≤ 0 ∧
      0 < multilevelWelfare B k (1 / 2) (B / 2) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold multilevelWelfare; ring
  · rw [total_rule_collapses_welfare]
    have : 0 ≤ k * ((1 / 2 : ℝ) * B) ^ 2 := mul_nonneg hk (sq_nonneg _)
    linarith
  · unfold multilevelWelfare
    have hsq : 0 < B * B := mul_pos hB hB
    have heq : B / 2 * (B - B / 2) - k * (B / 2 - 1 / 2 * B) ^ 2 = B * B / 4 := by ring
    rw [heq]
    linarith

/-- An illegible enforcement regime: the tribunal's conviction probability does not depend on
the subject's compliance effort `c ≥ 0` because no legible rule connects compliance to verdict. -/
structure IllegibleTribunal where
  /-- Fixed background conviction hazard independent of subject's compliance effort. -/
  hazard : ℝ
  /-- Penalty suffered upon conviction (`penalty > 0`). -/
  penalty : ℝ
  penalty_pos : 0 < penalty

/-- Subject's expected payoff under an illegible tribunal when expending compliance effort `c`. -/
def illegiblePayoff (T : IllegibleTribunal) (endowment complianceCost : ℝ) : ℝ :=
  endowment - complianceCost - T.hazard * T.penalty

/-- **Enforcement without legible rules yields zero return to compliance:**
Under an `IllegibleTribunal`, every positive compliance expenditure `c > 0` strictly lowers
the subject's expected payoff without reducing conviction hazard by a single bit. -/
theorem illegible_enforcement_zero_compliance_return (T : IllegibleTribunal)
    (endowment : ℝ) {c : ℝ} (hc : 0 < c) :
    illegiblePayoff T endowment c < illegiblePayoff T endowment 0 ∧
      illegiblePayoff T endowment 0 - illegiblePayoff T endowment c = c := by
  unfold illegiblePayoff
  exact ⟨by linarith, by ring⟩

end

end FortyTwo.PoliticalEconomy
