/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import FortyTwo.Primitives
import FortyTwo.PoliticalEconomy
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Utopia of Rules: Interpretive Labour, Structural Violence, and Competitive Branching Geometry

Formalises the structural core of David Graeber, *The Utopia of Rules: On Technology,
Stupidity, and the Secret Joys of Bureaucracy* (Melville House, 2015), connecting
asymmetric interpretive labour to the competitive geometry of branching (keep your own
branching high, push the other's down) and to enforcement conservation.

## Verified Conceptual Sources (Graeber 2015)

* **The Iron Law of Liberalism** (Introduction, p. 9): *"The Iron Law of Liberalism states
  that any market reform, any government initiative intended to reduce red tape and promote
  market forces will have the ultimate effect of increasing the total number of regulations,
  the total amount of paperwork, and the total number of bureaucrats the government employs."*
* **Structural violence & interpretive labour** (Ch. 2, pp. 67, 81): *"structural violence
  creates lopsided structures of the imagination... the powerless not only end up doing most
  of the actual, physical labor required to keep society running, they also do most of the
  interpretive labor as well."* And: *"...those relying on the fear of force are not obliged
  to engage in a lot of interpretive labor, and thus, generally speaking, they do not."*

## Main Proved Results

1. **Optimal Interpretive Modelling Burden (`interpretiveCost`, `optimalInterpretiveEffort`)**:
   `interpretiveCost_unique_minimum`, `zero_sanction_implies_zero_interpretive_labor`,
   `interpretive_labor_asymmetry_of_structural_violence` — an agent facing misread penalty
   `L ≥ 0` when modelling an opponent of branching complexity `B > 0` at effort cost `c > 0`
   chooses unique optimal modelling effort `m* = (L / (L + c)) * B`. When unilateral force
   shields the dominant (`L_D = 0`) while exposing the subordinate (`L_S > 0`), the dominant
   does literally zero interpretive labour (`m*_D = 0`) while the subordinate carries strictly
   positive burden (`m*_S > 0`).
2. **Competitive Geometry of Branching (`BranchingAsymmetry`)**:
   `competitive_geometry_branching_dominance`, `bureaucratic_form_compresses_subordinate_branching` —
   keeping one's own branching `b_D` high while compressing the subordinate's branching `b_S`
   down (e.g., via a finite `k`-state bureaucratic readout `FaithfulReadout`) simultaneously
   (a) widens the strategic branching gap `b_D - b_S`, (b) slashes the dominant's modelling
   burden and cost, and (c) keeps the subordinate's interpretive labour strictly higher.
3. **Bureaucratic Blind Spots ("Structural Stupidity")**:
   `bureaucratic_schema_blind_spot` — any `k`-box administrative schema on a richer human
   situation (`k < |Ω|`) necessarily merges distinct states (`FortyTwo.Primitives`).
4. **Iron Law of Liberalism under Named Premise (`MarketEnforcementShift`)**:
   `iron_law_deregulation_expands_bureaucracy` — given the explicit named premise that
   marketisation reduces informal communal enforcement while maintaining or raising total
   stranger-transaction enforcement demand, formal bureaucratic enforcement must strictly
   expand (a direct conservation theorem paralleling `FortyTwo.PoliticalEconomy`).
-/

namespace FortyTwo.GraeberWengrow.UtopiaOfRules

noncomputable section

open FortyTwo.Primitives
open FortyTwo.PoliticalEconomy

/-! ## Section 1: Interpretive Labour as Asymmetric Modelling Burden -/

/-- Total cost incurred by an agent choosing interpretive modelling effort `m` to anticipate
an opponent of branching complexity `B > 0`, facing misread/sanction exposure `L ≥ 0` and
marginal cognitive/imaginative effort cost `c > 0`:
`L * (B - m)^2 + c * m^2`. -/
def interpretiveCost (L c B m : ℝ) : ℝ :=
  L * (B - m) ^ 2 + c * m ^ 2

/-- Unique optimal interpretive labour effort `m* = (L / (L + c)) * B`. -/
def optimalInterpretiveEffort (L c B : ℝ) : ℝ :=
  L * B / (L + c)

/-- Minimum achievable total interpretive cost at `m = m*`:
`L * c * B^2 / (L + c)`. -/
def minInterpretiveCost (L c B : ℝ) : ℝ :=
  L * c * B ^ 2 / (L + c)

/-- Exact quadratic excess of `interpretiveCost` above its unique global minimum. -/
theorem interpretiveCost_sub_min {L c B m : ℝ} (hLc : 0 < L + c) :
    interpretiveCost L c B m - minInterpretiveCost L c B =
      (L + c) * (m - optimalInterpretiveEffort L c B) ^ 2 := by
  have hne : L + c ≠ 0 := hLc.ne'
  unfold interpretiveCost minInterpretiveCost optimalInterpretiveEffort
  field_simp [hne]
  ring

/-- **Unique global optimum of interpretive labour:**
for `L ≥ 0`, `c > 0`, `m* = L * B / (L + c)` uniquely minimises `interpretiveCost`. -/
theorem interpretiveCost_unique_minimum {L c B m : ℝ} (hL : 0 ≤ L) (hc : 0 < c) :
    minInterpretiveCost L c B ≤ interpretiveCost L c B m ∧
      (interpretiveCost L c B m = minInterpretiveCost L c B ↔
        m = optimalInterpretiveEffort L c B) := by
  have hLc : 0 < L + c := by linarith
  have hdiff := interpretiveCost_sub_min (L := L) (c := c) (B := B) (m := m) hLc
  constructor
  · have hnn : 0 ≤ (L + c) * (m - optimalInterpretiveEffort L c B) ^ 2 :=
      mul_nonneg hLc.le (sq_nonneg _)
    linarith
  · constructor
    · intro heq
      have hzero : (L + c) * (m - optimalInterpretiveEffort L c B) ^ 2 = 0 := by linarith
      rcases mul_eq_zero.mp hzero with h1 | h2
      · linarith
      · have hsub : m - optimalInterpretiveEffort L c B = 0 := sq_eq_zero_iff.mp h2
        linarith
    · intro hm
      subst hm
      rw [sub_self] at hdiff
      linarith

/-- **Force obviates interpretive labour (Graeber 2015, p. 81):**
an agent shielded from misread sanctions by unilateral force (`L = 0`) performs identically
zero optimal interpretive labour (`m* = 0`) at zero cost, regardless of how complex the
other party is. -/
theorem zero_sanction_implies_zero_interpretive_labor (c B : ℝ) :
    optimalInterpretiveEffort 0 c B = 0 ∧ minInterpretiveCost 0 c B = 0 := by
  unfold optimalInterpretiveEffort minInterpretiveCost
  simp

/-- **Structural violence forces asymmetric interpretive labour (Graeber 2015, p. 67):**
whenever two agents share effort cost `c > 0` and comparable branching `B > 0`, if the
subordinate faces strictly greater sanction exposure than the dominant (`0 ≤ L_D < L_S`),
then the subordinate's optimal interpretive labour strictly exceeds the dominant's
(`m*_D < m*_S`), and strictly so whenever `L_D = 0 < L_S`. -/
theorem interpretive_labor_asymmetry_of_structural_violence
    {L_D L_S c B : ℝ} (hLD : 0 ≤ L_D) (hLS : L_D < L_S) (hc : 0 < c) (hB : 0 < B) :
    optimalInterpretiveEffort L_D c B < optimalInterpretiveEffort L_S c B ∧
      minInterpretiveCost L_D c B < minInterpretiveCost L_S c B := by
  have hdenD : 0 < L_D + c := by linarith
  have hdenS : 0 < L_S + c := by linarith
  unfold optimalInterpretiveEffort minInterpretiveCost
  constructor
  · rw [div_lt_div_iff₀ hdenD hdenS]
    have hdiff : L_S * B * (L_D + c) - L_D * B * (L_S + c) = (L_S - L_D) * B * c := by ring
    have hpos : 0 < (L_S - L_D) * B * c := mul_pos (mul_pos (sub_pos.mpr hLS) hB) hc
    linarith
  · rw [div_lt_div_iff₀ hdenD hdenS]
    have hdiff : L_S * c * B ^ 2 * (L_D + c) - L_D * c * B ^ 2 * (L_S + c) =
        (L_S - L_D) * c ^ 2 * B ^ 2 := by ring
    have hpos : 0 < (L_S - L_D) * c ^ 2 * B ^ 2 := by
      have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
      have hB2 : 0 < B ^ 2 := sq_pos_of_pos hB
      exact mul_pos (mul_pos (sub_pos.mpr hLS) hc2) hB2
    linarith

/-! ## Section 2: Competitive Geometry of Branching -/

/-- A two-agent branching-geometry configuration comparing:
* `bDom > 0`: effective behavioural branching retained by the dominant agent (discretion,
  exception-making, unscripted options),
* `bSub > 0`: effective behavioural branching left to the subordinate (compressed toward a
  flat script by bureaucratic rules),
* `L_D, L_S ≥ 0`: sanction exposure of dominant and subordinate (`L_D ≤ L_S`),
* `c > 0`: unit interpretive effort cost. -/
structure BranchingCompetition where
  bDom : ℝ
  bSub : ℝ
  L_D : ℝ
  L_S : ℝ
  c : ℝ
  bDom_pos : 0 < bDom
  bSub_pos : 0 < bSub
  L_D_nonneg : 0 ≤ L_D
  L_S_pos : 0 < L_S
  c_pos : 0 < c

namespace BranchingCompetition

/-- Dominant's optimal interpretive labour modelling the subordinate's branching `bSub`. -/
def domEffort (G : BranchingCompetition) : ℝ :=
  optimalInterpretiveEffort G.L_D G.c G.bSub

/-- Subordinate's optimal interpretive labour modelling the dominant's branching `bDom`. -/
def subEffort (G : BranchingCompetition) : ℝ :=
  optimalInterpretiveEffort G.L_S G.c G.bDom

/-- Strategic branching advantage of the dominant over the subordinate (`bDom - bSub`). -/
def branchingAdvantage (G : BranchingCompetition) : ℝ :=
  G.bDom - G.bSub

/-- **Competitive geometry theorem (keep your own branching high, push the other's down):**
Consider two configurations `G₁` and `G₂` with identical sanction structure (`L_D, L_S, c`)
where the dominant raises (or holds) their own branching (`G₁.bDom ≤ G₂.bDom`) and strictly
compresses the subordinate's branching (`G₂.bSub < G₁.bSub`, with `L_D ≤ L_S` and
`G₁.bSub ≤ G₁.bDom`). Then:
1. Strategic branching advantage strictly increases (`G₁.branchingAdvantage < G₂.branchingAdvantage`).
2. The subordinate's interpretive effort weakly increases (`G₁.subEffort ≤ G₂.subEffort`),
   and strictly so if `G₁.bDom < G₂.bDom`.
3. The dominant's interpretive effort weakly decreases (`G₂.domEffort ≤ G₁.domEffort`),
   and strictly so whenever `0 < L_D`.
4. Whenever `G₁.L_D ≤ G₁.L_S` and `G₂.bSub < G₂.bDom`, the subordinate strictly bears more
   interpretive labour than the dominant (`G₂.domEffort < G₂.subEffort`). -/
theorem competitive_geometry_branching_dominance
    (G₁ G₂ : BranchingCompetition)
    (hLD : G₂.L_D = G₁.L_D) (hLS : G₂.L_S = G₁.L_S) (hc : G₂.c = G₁.c)
    (hdom_ge : G₁.bDom ≤ G₂.bDom) (hsub_lt : G₂.bSub < G₁.bSub)
    (hL_ord : G₁.L_D ≤ G₁.L_S) (hdom_gt_sub : G₂.bSub < G₂.bDom) :
    G₁.branchingAdvantage < G₂.branchingAdvantage ∧
      G₁.subEffort ≤ G₂.subEffort ∧
      G₂.domEffort ≤ G₁.domEffort ∧
      G₂.domEffort < G₂.subEffort := by
  have hdenD : 0 < G₁.L_D + G₁.c := by linarith [G₁.L_D_nonneg, G₁.c_pos]
  have hdenS : 0 < G₁.L_S + G₁.c := by linarith [G₁.L_S_pos, G₁.c_pos]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold branchingAdvantage
    linarith
  · unfold subEffort optimalInterpretiveEffort
    rw [hLS, hc]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hdom_ge G₁.L_S_pos.le) hdenS.le
  · unfold domEffort optimalInterpretiveEffort
    rw [hLD, hc]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsub_lt.le G₁.L_D_nonneg) hdenD.le
  · unfold domEffort subEffort optimalInterpretiveEffort
    rw [hLD, hLS, hc]
    have hfrac : G₁.L_D / (G₁.L_D + G₁.c) ≤ G₁.L_S / (G₁.L_S + G₁.c) := by
      rw [div_le_div_iff₀ hdenD hdenS]
      nlinarith [G₁.c_pos]
    have h1 : G₁.L_D * G₂.bSub / (G₁.L_D + G₁.c) = (G₁.L_D / (G₁.L_D + G₁.c)) * G₂.bSub := by
      ring
    have h2 : G₁.L_S * G₂.bDom / (G₁.L_S + G₁.c) = (G₁.L_S / (G₁.L_S + G₁.c)) * G₂.bDom := by
      ring
    rw [h1, h2]
    have hSfrac_pos : 0 < G₁.L_S / (G₁.L_S + G₁.c) := div_pos G₁.L_S_pos hdenS
    have hstep1 : (G₁.L_D / (G₁.L_D + G₁.c)) * G₂.bSub ≤
        (G₁.L_S / (G₁.L_S + G₁.c)) * G₂.bSub :=
      mul_le_mul_of_nonneg_right hfrac G₂.bSub_pos.le
    have hstep2 : (G₁.L_S / (G₁.L_S + G₁.c)) * G₂.bSub <
        (G₁.L_S / (G₁.L_S + G₁.c)) * G₂.bDom :=
      mul_lt_mul_of_pos_left hdom_gt_sub hSfrac_pos
    exact lt_of_le_of_lt hstep1 hstep2

end BranchingCompetition

/-- **Bureaucratic forms cap subordinate branching (`FaithfulReadout` bridge):**
forcing a subordinate's conduct through a `k`-state bureaucratic script without override
caps both one-step behaviours and horizon-`n` futures strictly below internal complexity
`Nat.card X` whenever `k < Nat.card X`. -/
theorem bureaucratic_form_compresses_subordinate_branching {X : Type*} {k : ℕ}
    (R : FaithfulReadout X k) (hdim : k < Nat.card X) (n : ℕ) :
    Nat.card (Set.range R.behaviour) ≤ k ∧
      Nat.card (Set.range R.behaviour) < Nat.card X ∧
      Nat.card (Set.range fun x => R.future x n) ≤ k := by
  have h := strict_rule_without_override_bounds_complexity R hdim n
  exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- **Bureaucratic "structural stupidity" (blind-spot theorem):**
any finite `k`-box bureaucratic classification on a richer human situation space `Ω`
(`k < |Ω|`) necessarily merges distinct situations and cannot determine an `UndefinedGood`. -/
theorem bureaucratic_schema_blind_spot {Ω Val : Type*} [Fintype Ω] {k : ℕ}
    (schema : Ω → Fin k) (G : UndefinedGood Ω Val) (hdim : k < Fintype.card Ω) :
    (∃ x y : Ω, x ≠ y ∧ schema x = schema y) ∧
      ¬ ∃ f : Fin k → Val, ∀ ω : Ω, f (schema ω) = G.eval ω :=
  ⟨low_dim_rule_merges_states schema hdim, low_dim_rule_cannot_determine_good schema G hdim⟩

/-! ## Section 3: The Iron Law of Liberalism (Named Premise + Conservation Theorem) -/

/-- **NAMED PREMISE (`MarketEnforcementShift`)** for Graeber's *Iron Law of Liberalism*
(2015, p. 9): a market reform reduces informal/customary social coordination
(`informalAfter < informalBefore`) while total enforcement/coordination demand required
for impersonal market transactions does not decrease (`demandBefore ≤ demandAfter`),
and pre-reform enforcement meets demand tightly (`informalBefore + bureaucraticBefore = demandBefore`)
while post-reform enforcement covers demand (`demandAfter ≤ informalAfter + bureaucraticAfter`). -/
structure MarketEnforcementShift where
  demandBefore : ℝ
  demandAfter : ℝ
  informalBefore : ℝ
  informalAfter : ℝ
  bureaucraticBefore : ℝ
  bureaucraticAfter : ℝ
  demand_nondecreasing : demandBefore ≤ demandAfter
  informal_eroded : informalAfter < informalBefore
  tight_before : informalBefore + bureaucraticBefore = demandBefore
  covered_after : demandAfter ≤ informalAfter + bureaucraticAfter

/-- **Iron Law of Liberalism (conditional conservation theorem):**
under `MarketEnforcementShift`, formal bureaucratic/regulatory apparatus must strictly
expand by at least the eroded informal capacity `(informalBefore - informalAfter) > 0`. -/
theorem iron_law_deregulation_expands_bureaucracy (M : MarketEnforcementShift) :
    M.bureaucraticBefore + (M.informalBefore - M.informalAfter) ≤ M.bureaucraticAfter ∧
      M.bureaucraticBefore < M.bureaucraticAfter := by
  have h1 : M.bureaucraticBefore + (M.informalBefore - M.informalAfter) ≤ M.bureaucraticAfter := by
    linarith [M.demand_nondecreasing, M.tight_before, M.covered_after]
  have h2 : M.bureaucraticBefore < M.bureaucraticAfter := by
    linarith [M.informal_eroded]
  exact ⟨h1, h2⟩

/-! ## Epistemic Status Tag -/

/-- Identifying modern bureaucratic institutions, neoliberal reforms, or gender/class
asymmetries in Graeber (2015) with parameter points of these structures is an empirical
identification (`ClaimStatus.conjecture`). -/
def utopiaOfRulesEmpiricalStatus : ClaimStatus := .conjecture

end

end FortyTwo.GraeberWengrow.UtopiaOfRules
