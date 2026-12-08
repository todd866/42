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
# The Utopia of Rules: Interpretive Labour, Structural Violence, and Enforcement Conservation

Our formalisation of structural arguments in David Graeber, *The Utopia of Rules: On
Technology, Stupidity, and the Secret Joys of Bureaucracy* (Melville House, 2015).

## Verified Conceptual Sources (Graeber 2015)

The book states these ideas qualitatively in prose; the quadratic cost functional
`interpretiveCost`, the branching-competition structure `BranchingCompetition`, and the
enforcement-conservation premise `MarketEnforcementShift` below are **our formal models**,
not equations appearing on those pages:

* **The Iron Law of Liberalism** (Introduction, p. 9): *"The Iron Law of Liberalism states
  that any market reform, any government initiative intended to reduce red tape and promote
  market forces will have the ultimate effect of increasing the total number of regulations,
  the total amount of paperwork, and the total number of bureaucrats the government employs."*
* **Structural violence & interpretive labour** (Ch. 2, pp. 67, 81): *"structural violence
  creates lopsided structures of the imagination... the powerless not only end up doing most
  of the actual, physical labor required to keep society running, they also do most of the
  interpretive labor as well."* And: *"...those relying on the fear of force are not obliged
  to engage in a lot of interpretive labor, and thus, generally speaking, they do not."*

## Declarations and Epistemic Roles

* **Quadratic interpretive-labour model**:
  * `interpretiveCost`, `optimalInterpretiveEffort`, `minInterpretiveCost` (`DEFINITION` /
    `NAMED PREMISE`): our quadratic cost functional `L * (B - m)^2 + c * m^2` modelling
    interpretive effort `m` against an opponent of branching `B` under misread penalty `L`
    and effort cost `c`.
  * `interpretiveCost_unique_minimum`, `zero_sanction_implies_zero_interpretive_labor`,
    `interpretive_labor_asymmetry_of_structural_violence` (`CONDITIONAL` on the quadratic
    cost functional `interpretiveCost`).
* **Competitive branching geometry (`BranchingCompetition`)**:
  * `BranchingCompetition`, `domEffort`, `subEffort`, `branchingAdvantage` (`DEFINITION`).
  * `BranchingCompetition.competitive_geometry_branching_dominance` (`CONDITIONAL` on
    `interpretiveCost` and `BranchingCompetition`): proves both the weak inequalities and the
    exact strict-increase / strict-decrease implications when `G₁.bDom < G₂.bDom` or
    `0 < G₁.L_D`.
* **Bureaucratic readout bounds (applications of `FortyTwo.Primitives`)**:
  * `bureaucratic_form_compresses_subordinate_branching`, `bureaucratic_schema_blind_spot`
    (`PROVED` as direct applications of `FortyTwo.Primitives` to a finite `k`-state readout
    model of bureaucracy).
* **Iron Law of Liberalism (`MarketEnforcementShift`)**:
  * `MarketEnforcementShift` (`NAMED PREMISE`).
  * `iron_law_deregulation_expands_bureaucracy` (`CONDITIONAL` on `MarketEnforcementShift`).
-/

namespace FortyTwo.GraeberWengrow.UtopiaOfRules

noncomputable section

open FortyTwo.Primitives
open FortyTwo.PoliticalEconomy

/-! ## Section 1: Quadratic Interpretive-Labour Model -/

/-- **DEFINITION (our quadratic cost model, not in Graeber's text):**
Total cost incurred by an agent choosing interpretive modelling effort `m` to anticipate
an opponent of branching complexity `B > 0`, facing misread/sanction exposure `L ≥ 0` and
marginal cognitive/imaginative effort cost `c > 0`:
`L * (B - m)^2 + c * m^2`. -/
def interpretiveCost (L c B m : ℝ) : ℝ :=
  L * (B - m) ^ 2 + c * m ^ 2

/-- Unique optimal interpretive labour effort `m* = L * B / (L + c)` under `interpretiveCost`. -/
def optimalInterpretiveEffort (L c B : ℝ) : ℝ :=
  L * B / (L + c)

/-- Minimum achievable total interpretive cost at `m = m*` under `interpretiveCost`:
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

/-- **CONDITIONAL (Unique global optimum under quadratic cost `interpretiveCost`):**
for `L ≥ 0` and `c > 0`, `m* = L * B / (L + c)` uniquely minimises `interpretiveCost`. -/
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

/-- **CONDITIONAL (Zero sanction implies zero optimal effort under `interpretiveCost`):**
our formalisation of Graeber's qualitative observation (2015, p. 81) that those relying on
force are not obliged to engage in interpretive labour: when `L = 0`, both
`optimalInterpretiveEffort` and `minInterpretiveCost` equal `0`. -/
theorem zero_sanction_implies_zero_interpretive_labor (c B : ℝ) :
    optimalInterpretiveEffort 0 c B = 0 ∧ minInterpretiveCost 0 c B = 0 := by
  unfold optimalInterpretiveEffort minInterpretiveCost
  simp

/-- **CONDITIONAL (Sanction asymmetry forces asymmetric optimal effort under `interpretiveCost`):**
our formalisation of Graeber's qualitative observation (2015, p. 67) on lopsided interpretive
labour: for shared `c > 0` and `B > 0`, `0 ≤ L_D < L_S` implies strictly higher optimal
effort and minimum cost for the more sanction-exposed agent. -/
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

/-- **DEFINITION:** Two-agent branching-geometry configuration comparing:
* `bDom > 0`: effective behavioural branching retained by the dominant agent,
* `bSub > 0`: effective behavioural branching left to the subordinate,
* `L_D ≥ 0`, `L_S > 0`: sanction exposures,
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

/-- **CONDITIONAL (Competitive geometry under `interpretiveCost` and `BranchingCompetition`):**
Given two configurations `G₁` and `G₂` sharing `(L_D, L_S, c)` with `G₁.bDom ≤ G₂.bDom`,
`G₂.bSub < G₁.bSub`, `G₁.L_D ≤ G₁.L_S`, and `G₂.bSub < G₂.bDom`:
1. `G₁.branchingAdvantage < G₂.branchingAdvantage`.
2. `G₁.subEffort ≤ G₂.subEffort`, and `G₁.bDom < G₂.bDom → G₁.subEffort < G₂.subEffort`.
3. `G₂.domEffort ≤ G₁.domEffort`, and `0 < G₁.L_D → G₂.domEffort < G₁.domEffort`.
4. `G₂.domEffort < G₂.subEffort`. -/
theorem competitive_geometry_branching_dominance
    (G₁ G₂ : BranchingCompetition)
    (hLD : G₂.L_D = G₁.L_D) (hLS : G₂.L_S = G₁.L_S) (hc : G₂.c = G₁.c)
    (hdom_ge : G₁.bDom ≤ G₂.bDom) (hsub_lt : G₂.bSub < G₁.bSub)
    (hL_ord : G₁.L_D ≤ G₁.L_S) (hdom_gt_sub : G₂.bSub < G₂.bDom) :
    G₁.branchingAdvantage < G₂.branchingAdvantage ∧
      G₁.subEffort ≤ G₂.subEffort ∧
      (G₁.bDom < G₂.bDom → G₁.subEffort < G₂.subEffort) ∧
      G₂.domEffort ≤ G₁.domEffort ∧
      (0 < G₁.L_D → G₂.domEffort < G₁.domEffort) ∧
      G₂.domEffort < G₂.subEffort := by
  have hdenD : 0 < G₁.L_D + G₁.c := by linarith [G₁.L_D_nonneg, G₁.c_pos]
  have hdenS : 0 < G₁.L_S + G₁.c := by linarith [G₁.L_S_pos, G₁.c_pos]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold branchingAdvantage
    linarith
  · unfold subEffort optimalInterpretiveEffort
    rw [hLS, hc]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hdom_ge G₁.L_S_pos.le) hdenS.le
  · intro hdom_lt
    unfold subEffort optimalInterpretiveEffort
    rw [hLS, hc]
    exact div_lt_div_of_pos_right
      (mul_lt_mul_of_pos_left hdom_lt G₁.L_S_pos) hdenS
  · unfold domEffort optimalInterpretiveEffort
    rw [hLD, hc]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsub_lt.le G₁.L_D_nonneg) hdenD.le
  · intro hLD_pos
    unfold domEffort optimalInterpretiveEffort
    rw [hLD, hc]
    exact div_lt_div_of_pos_right
      (mul_lt_mul_of_pos_left hsub_lt hLD_pos) hdenD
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

/-- **PROVED (Application of `FortyTwo.Primitives.FaithfulReadout`):**
forcing conduct through a `k`-state readout without override caps both one-step behaviours
and horizon-`n` futures at `k < Nat.card X`. -/
theorem bureaucratic_form_compresses_subordinate_branching {X : Type*} {k : ℕ}
    (R : FaithfulReadout X k) (hdim : k < Nat.card X) (n : ℕ) :
    Nat.card (Set.range R.behaviour) ≤ k ∧
      Nat.card (Set.range R.behaviour) < Nat.card X ∧
      Nat.card (Set.range fun x => R.future x n) ≤ k := by
  have h := strict_rule_without_override_bounds_complexity R hdim n
  exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- **PROVED (Application of `FortyTwo.Primitives` to finite bureaucratic schemas):**
any finite `k`-category map `schema : Ω → Fin k` with `k < |Ω|` merges two distinct states
and cannot determine an injective evaluation `G : UndefinedGood Ω Val`. -/
theorem bureaucratic_schema_blind_spot {Ω Val : Type*} [Fintype Ω] {k : ℕ}
    (schema : Ω → Fin k) (G : UndefinedGood Ω Val) (hdim : k < Fintype.card Ω) :
    (∃ x y : Ω, x ≠ y ∧ schema x = schema y) ∧
      ¬ ∃ f : Fin k → Val, ∀ ω : Ω, f (schema ω) = G.eval ω :=
  ⟨low_dim_rule_merges_states schema hdim, low_dim_rule_cannot_determine_good schema G hdim⟩

/-! ## Section 3: The Iron Law of Liberalism (Named Premise + Conservation Theorem) -/

/-- **NAMED PREMISE (`MarketEnforcementShift`)** for our formalisation of Graeber's
*Iron Law of Liberalism* (2015, p. 9): a market reform reduces informal/customary
coordination (`informalAfter < informalBefore`) while total enforcement demand does not
decrease (`demandBefore ≤ demandAfter`), pre-reform enforcement meets demand tightly
(`informalBefore + bureaucraticBefore = demandBefore`), and post-reform enforcement covers
demand (`demandAfter ≤ informalAfter + bureaucraticAfter`). -/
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

/-- **CONDITIONAL (Iron Law of Liberalism under `MarketEnforcementShift`):**
under `MarketEnforcementShift`, formal bureaucratic/regulatory capacity must strictly expand
by at least the eroded informal capacity `(informalBefore - informalAfter) > 0`. -/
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
