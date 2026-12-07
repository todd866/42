/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Anthro.PoliticalEconomy.Tiers

/-!
# Module 2: Honour Versus Rule Culture

An individual in a multilevel polity faces an affront or dispute of value `D > 0`
carrying a reputational cost `cW ≥ 0` of being read as weak if it goes unanswered.
The local institutional environment is parameterized purely by structural variables —
perceived state-tier legitimacy `L`, state enforcement reliability `r`, personal
deterrence efficacy `η`, retaliation conflict cost `cH`, and state sanction penalty
`sPen` — never by primitive group identity.

## Main results

1. **Exact decision threshold (`honour_beats_rule_iff`,
   `honour_iff_reliability_below_threshold`,
   `honour_iff_legitimacy_below_threshold`):**
   Reputation-for-violence (honour) strictly beats deference to the state (rule-following)
   if and only if `r * (L * (D + cW) + sPen) < η * (D + cW) - cH`, equivalently
   `r < reliabilityThreshold` (when the denominator is positive) or
   `L < legitimacyThreshold` (when `r > 0` and `D + cW > 0`).
2. **Comparative statics (`reliabilityThreshold_strictMono_weakness_cost`,
   `legitimacyThreshold_strictMono_weakness_cost`,
   `honour_advantage_strictAnti_legitimacy`,
   `honour_advantage_strictAnti_reliability`):**
   Raising the cost of being read as weak (`cW`) raises the state legitimacy and
   enforcement reliability needed to sustain rule-following (when `L < η` or `sPen > 0`).
   Raising state legitimacy or enforcement reliability strictly reduces honour advantage.
3. **Parameter invariance — legitimacy/enforcement, not identity
   (`same_parameters_same_strategy`, `same_individual_flips_under_parameters`):**
   Any two individuals (in the same or distinct cells of `Polity s`) facing identical
   structural parameters have identical optimal strategies; conversely, a single fixed
   individual strictly flips from rule-following to honour (and back) when `(L, r)`
   crosses the threshold while all individual attributes stay fixed.

## Verified references and epistemic status

* R. E. Nisbett & D. Cohen (1996), *Culture of Honor: The Psychology of Violence in
  the South* (Westview Press); D. Cohen, R. E. Nisbett, B. F. Bowdle & N. Schwarz
  (1996), *Insult, aggression, and the southern culture of honor: An "experimental
  ethnography"*, Journal of Personality and Social Psychology **70**(5), 945–960,
  doi `10.1037/0022-3514.70.5.945`.
* E. Anderson (1999), *Code of the Street: Decency, Violence, and the Moral Life of
  the Inner City* (W. W. Norton).
* R. Roth (2009), *American Homicide* (Belknap Press / Harvard University Press).
* M. Weber (1919), *Politik als Beruf* (*Politics as a Vocation*).
* N. Elias (1939), *Über den Prozess der Zivilisation* (*The Civilizing Process*).

**CONJECTURE (`honourLiteratureConjecture`):** Mapping historical regional or
neighborhood homicide differences (Nisbett & Cohen 1996; Anderson 1999; Roth 2009;
Elias 1939) onto changes in `(L, r, cW, sPen)` is an empirical parameterisation,
not a theorem of this module.
-/

namespace Unification.Anthro.PoliticalEconomy.HonourCulture

noncomputable section

open Finset BigOperators

/-- Institutional and payoff parameters faced by an individual. No group-identity field
exists: cells of a polity enter solely through these structural numbers. -/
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

/-- Expected loss from rule-following (deference to state tier):
`(1 - L * r) * (D + cW)`. -/
def lossRule (p : HonourParams) : ℝ :=
  (1 - p.legitimacy * p.reliability) * (p.stakes + p.weaknessCost)

/-- Expected loss from an honour (reputation-for-violence) strategy:
`(1 - η) * (D + cW) + cH + r * sPen`. -/
def lossHonour (p : HonourParams) : ℝ :=
  (1 - p.deterrence) * (p.stakes + p.weaknessCost) + p.conflictCost +
    p.reliability * p.stateSanction

/-- Net advantage of honour over rule-following (`lossRule - lossHonour`).
Positive values mean honour strictly beats rule-following. -/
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

/-- Epistemic status tag for empirical identifications (Nisbett & Cohen 1996,
Anderson 1999, Roth 2009, Weber 1919, Elias 1939). -/
def honourLiteratureConjecture : ClaimStatus := .conjecture

/-- Exact algebraic form of the net advantage of honour over rule-following. -/
theorem honourAdvantage_eq (p : HonourParams) :
    honourAdvantage p =
      (p.deterrence * (p.stakes + p.weaknessCost) - p.conflictCost) -
        p.reliability * (p.legitimacy * (p.stakes + p.weaknessCost) + p.stateSanction) := by
  unfold honourAdvantage lossRule lossHonour
  ring

/-- **Core threshold characterization:**
Honour strictly beats rule-following if and only if effective state deterrence plus
expected state sanction falls below net personal deterrence gain. -/
theorem honour_beats_rule_iff (p : HonourParams) :
    lossHonour p < lossRule p ↔
      p.reliability * (p.legitimacy * (p.stakes + p.weaknessCost) + p.stateSanction) <
        p.deterrence * (p.stakes + p.weaknessCost) - p.conflictCost := by
  have h := honourAdvantage_eq p
  unfold honourAdvantage at h
  constructor <;> intro hlt <;> linarith

/-- **Reliability threshold theorem:**
When `L * (D + cW) + sPen > 0`, honour strictly beats rule-following if and only if
state enforcement reliability `r` sits strictly below `reliabilityThreshold`. -/
theorem honour_iff_reliability_below_threshold (p : HonourParams)
    (hden : 0 < p.legitimacy * (p.stakes + p.weaknessCost) + p.stateSanction) :
    lossHonour p < lossRule p ↔
      p.reliability <
        reliabilityThreshold p.legitimacy p.weaknessCost p.conflictCost
          p.stateSanction p.stakes p.deterrence := by
  rw [honour_beats_rule_iff, reliabilityThreshold, lt_div_iff₀ hden]

/-- **Legitimacy threshold theorem:**
When `r > 0` and `D + cW > 0`, honour strictly beats rule-following if and only if
perceived state legitimacy `L` sits strictly below `legitimacyThreshold`. -/
theorem honour_iff_legitimacy_below_threshold (p : HonourParams)
    (hr : 0 < p.reliability) (hS : 0 < p.stakes + p.weaknessCost) :
    lossHonour p < lossRule p ↔
      p.legitimacy <
        legitimacyThreshold p.reliability p.weaknessCost p.conflictCost
          p.stateSanction p.stakes p.deterrence := by
  have hden : 0 < p.reliability * (p.stakes + p.weaknessCost) := mul_pos hr hS
  rw [honour_beats_rule_iff, legitimacyThreshold, lt_div_iff₀ hden]
  constructor <;> intro h <;> linarith

/-- Increasing perceived state legitimacy strictly lowers the advantage of honour
whenever enforcement reliability and total stakes are positive. -/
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

/-- Increasing state enforcement reliability strictly lowers the advantage of honour
whenever `L * (D + cW) + sPen > 0`. -/
theorem honour_advantage_strictAnti_reliability {p₁ p₂ : HonourParams}
    (hL : p₁.legitimacy = p₂.legitimacy) (hW : p₁.weaknessCost = p₂.weaknessCost)
    (hH : p₁.conflictCost = p₂.conflictCost) (hS : p₁.stateSanction = p₂.stateSanction)
    (hD : p₁.stakes = p₂.stakes) (hη : p₁.deterrence = p₂.deterrence)
    (hden : 0 < p₁.legitimacy * (p₁.stakes + p₁.weaknessCost) + p₁.stateSanction)
    (hr : p₁.reliability < p₂.reliability) :
    honourAdvantage p₂ < honourAdvantage p₁ := by
  rw [honourAdvantage_eq, honourAdvantage_eq, ← hL, ← hW, ← hH, ← hS, ← hD, ← hη]
  nlinarith

/-- Higher cost of being read as weak (`cW`) raises the legitimacy threshold needed to
sustain rule-following whenever `cH + r * sPen > 0` and `r > 0`. -/
theorem legitimacyThreshold_strictMono_weakness_cost
    {r cW₁ cW₂ cH sPen D η : ℝ}
    (hr : 0 < r) (hS₁ : 0 < D + cW₁) (hcost : 0 < cH + r * sPen) (hW : cW₁ < cW₂) :
    legitimacyThreshold r cW₁ cH sPen D η < legitimacyThreshold r cW₂ cH sPen D η := by
  have hS₂ : 0 < D + cW₂ := by linarith
  have h1 : 0 < r * (D + cW₁) := mul_pos hr hS₁
  have h2 : 0 < r * (D + cW₂) := mul_pos hr hS₂
  unfold legitimacyThreshold
  rw [div_lt_div_iff₀ h1 h2]
  have hprod : 0 < r * (cH + r * sPen) * (cW₂ - cW₁) :=
    mul_pos (mul_pos hr hcost) (sub_pos.mpr hW)
  linarith

/-- Higher cost of being read as weak (`cW`) raises the reliability threshold whenever
`η * sPen + L * cH > 0`. -/
theorem reliabilityThreshold_strictMono_weakness_cost
    {L cW₁ cW₂ cH sPen D η : ℝ}
    (hden₁ : 0 < L * (D + cW₁) + sPen) (hden₂ : 0 < L * (D + cW₂) + sPen)
    (hnum : 0 < η * sPen + L * cH) (hW : cW₁ < cW₂) :
    reliabilityThreshold L cW₁ cH sPen D η < reliabilityThreshold L cW₂ cH sPen D η := by
  unfold reliabilityThreshold
  rw [div_lt_div_iff₀ hden₁ hden₂]
  nlinarith

/-- **Identity-free invariance:**
In any multilevel polity `M : Polity s`, if individuals `i` and `j` face the same
structural parameter tuple `params i = params j`, they select the exact same optimal
strategy regardless of which cells they belong to. -/
theorem same_parameters_same_strategy {ι : Type*} [DecidableEq ι] {s : Finset ι}
    (_M : Polity s) (params : ι → HonourParams) {i j : ι}
    (hpar : params i = params j) :
    bestStrategy (params i) = bestStrategy (params j) := by
  rw [hpar]

/-- **Same individual flips when parameters flip:**
Fix a single individual with stakes `D > 0`, weakness cost `cW ≥ 0`, deterrence `η > 0`,
conflict cost `cH` satisfying `0 ≤ cH < η * (D + cW)`, and sanction `sPen ≥ 0`.
Under low institutional state presence (`L = 0, r = 0`) the individual strictly chooses
`.honour`; under full legitimacy and reliability (`L = 1, r = 1`) with `η ≤ 1` and
`0 < cH + sPen` (or `η < 1`), the exact same individual strictly chooses `.rule`. -/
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

/-- Population honour-strategy prevalence across individuals decomposes exactly across the
cells of any tier `t` of `Polity s`. -/
theorem honour_count_tier_decomposition {ι : Type*} [DecidableEq ι] {s : Finset ι}
    (M : Polity s) (t : Tier) (params : ι → HonourParams) :
    ∑ i ∈ s, (if bestStrategy (params i) = .honour then (1 : ℝ) else 0) =
      ∑ c ∈ (M.tierPartition t).parts,
        ∑ i ∈ c, (if bestStrategy (params i) = .honour then (1 : ℝ) else 0) :=
  M.sum_eq_sum_tier_parts t (fun i => if bestStrategy (params i) = .honour then (1 : ℝ) else 0)

/-!
## Part 2 Upgrade: Honour as a Predicate Over Histories and Belief Hierarchies

Rebuilds honour beyond the single-number static threshold above:
1. **Interaction histories and dispositions (`History`, `Disposition`):**
   Situations draw from an arbitrary (potentially infinite) open-ended space `Sit` of
   unanticipated affronts. A disposition `History Sit → Sit → Response` generates responses
   to every history and every novel situation, rather than consulting a finite rule table.
2. **Third-party belief hierarchies and common knowledge (`BeliefHierarchy`,
   `CommonKnowledgeRetaliation`, `IsHonourable`):**
   Honour is a **predicate** `IsHonourable B h : Prop` requiring both an unbroken history
   of answered observed affronts (`NoObservedYield h`) and common knowledge across all
   finite levels `n : ℕ` of third-party belief (`∀ n, B.level n h`). A single observed
   yield collapses every level of the canonical belief hierarchy (`observed_yield_breaks_honour`,
   `observed_yield_collapses_canonical_hierarchy`), while unobserved events leave
   third-party common knowledge intact (`unobserved_event_preserves_canonical_honour`).
3. **Quantified equilibrium theorem (`honour_equilibrium_exists_iff`,
   `no_honour_equilibrium_without_visibility`, `strong_state_eliminates_honour_equilibrium`):**
   Quantified over **all** histories `h : History Sit`, **all** unanticipated situations
   `σ : Sit`, **all** alternative dispositions `π' : Disposition Sit`, and **all** belief
   hierarchies `B`, an honour equilibrium exists **if and only if** retaliation is visible
   to third parties and state enforcement is weaker than personal deterrence plus visible
   reputation cost (`r * (L * D + sPen) + cH ≤ η * D + v * V_rep`).
4. **Impossibility of finite condition-action rule lists
   (`no_finite_rule_list_reproduces_unanticipated_honour`,
   `no_finite_state_classifier_reproduces_history_honour`):**
   Quantified over all finite lookup tables `FiniteRuleList Sit` and all finite-state
   history classifiers `R : History ℕ → Fin k` (for every `k : ℕ`), no finite condition-action
   rule list or finite-state machine reproduces a history-sensitive honour disposition on
   the full history space.
-/

section HonourPredicateAndBeliefHierarchy

open scoped Classical

/-- Individual action upon encountering an affront situation `σ : Sit`. -/
inductive Response : Type
  | retaliate
  | yield
  deriving DecidableEq, Repr

/-- One recorded interaction event: an unanticipated situation `σ : Sit`, the focal
individual's response, and whether third parties observed the interaction. -/
structure Event (Sit : Type*) where
  /-- Context / provocation encountered. -/
  situation : Sit
  /-- Focal individual's chosen response. -/
  response : Response
  /-- Whether third parties observed the interaction. -/
  observed : Bool
  deriving DecidableEq, Repr

/-- Full finite interaction history (most recent event at head). -/
abbrev History (Sit : Type*) := List (Event Sit)

/-- History-dependent strategy family (**disposition**): maps every interaction history
and every unanticipated situation `σ : Sit` to a response. -/
abbrev Disposition (Sit : Type*) := History Sit → Sit → Response

/-- History consistency predicate: no observed affront in `h` went unanswered with yield. -/
def NoObservedYield {Sit : Type*} (h : History Sit) : Prop :=
  ∀ e ∈ h, e.observed = true → e.response = .retaliate

/-- Iterated third-party belief hierarchy over full interaction histories:
`level 0 h` is third-party belief that the individual retaliates; `level (n + 1) h` is
mutual belief that others hold `level n h`, with `nested` ensuring monotonicity. -/
structure BeliefHierarchy (Sit : Type*) where
  /-- Belief predicate at hierarchy depth `n : ℕ` given history `h`. -/
  level : ℕ → History Sit → Prop
  /-- Higher-order mutual belief implies lower-order belief. -/
  nested : ∀ n h, level (n + 1) h → level n h

/-- **Common knowledge of willingness to retaliate:** every finite level `n : ℕ` of the
third-party belief hierarchy holds at history `h`. -/
def CommonKnowledgeRetaliation {Sit : Type*} (B : BeliefHierarchy Sit) (h : History Sit) : Prop :=
  ∀ n : ℕ, B.level n h

/-- **Honour as a predicate (not a scalar):** holds at history `h` under belief hierarchy
`B` iff no observed affront has been yielded to AND willingness to retaliate is common
knowledge across all levels of `B`. -/
def IsHonourable {Sit : Type*} (B : BeliefHierarchy Sit) (h : History Sit) : Prop :=
  NoObservedYield h ∧ CommonKnowledgeRetaliation B h

/-- Canonical history-driven third-party belief hierarchy: every level `n` tracks whether
the public record contains no observed yield. -/
def canonicalBeliefs (Sit : Type*) : BeliefHierarchy Sit where
  level := fun _ h => NoObservedYield h
  nested := fun _ _ hp => hp

/-- **A single observed yield breaks honour for EVERY belief hierarchy `B`, EVERY prior
history `h`, and EVERY affront `σ`.** -/
theorem observed_yield_breaks_honour {Sit : Type*} (B : BeliefHierarchy Sit)
    (h : History Sit) (σ : Sit) :
    ¬ IsHonourable B (⟨σ, .yield, true⟩ :: h) := by
  rintro ⟨hno, _⟩
  have hret := hno ⟨σ, .yield, true⟩ (List.mem_cons_self ..) rfl
  cases hret

/-- **Observed yield collapses EVERY level `n : ℕ` of the canonical third-party belief
hierarchy simultaneously.** -/
theorem observed_yield_collapses_canonical_hierarchy {Sit : Type*}
    (h : History Sit) (σ : Sit) (n : ℕ) :
    ¬ (canonicalBeliefs Sit).level n (⟨σ, .yield, true⟩ :: h) := by
  intro hno
  have hret := hno ⟨σ, .yield, true⟩ (List.mem_cons_self ..) rfl
  cases hret

/-- **Unobserved events leave canonical third-party honour completely unchanged** for
every history `h`, every situation `σ`, and either response `r`. -/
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

/-- **Observed retaliation preserves canonical third-party honour** for every history `h`
and every unanticipated situation `σ`. -/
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

/-- Structural parameters of the repeated/sequential honour game with third-party
visibility and common-knowledge reputation value. -/
structure RepeatedHonourParams where
  /-- Probability that third parties observe the interaction (`v ∈ [0, 1]`). -/
  visibility : ℝ
  /-- Continuation value of preserving common-knowledge honour (`V_rep ≥ 0`). -/
  repValue : ℝ
  /-- Perceived state legitimacy (`L ∈ [0, 1]`). -/
  stateLegitimacy : ℝ
  /-- State enforcement reliability (`r ∈ [0, 1]`). -/
  stateReliability : ℝ
  /-- Direct physical/conflict cost of retaliation (`cH ≥ 0`). -/
  conflictCost : ℝ
  /-- State sanction penalty if caught retaliating (`sPen ≥ 0`). -/
  stateSanction : ℝ
  /-- Immediate dispute stakes (`D > 0`). -/
  stakes : ℝ
  /-- Immediate personal deterrence efficacy (`η ∈ (0, 1]`). -/
  deterrence : ℝ

/-- Expected continuation payoff of taking action `a : Response` at history `h` under
belief hierarchy `B` and parameters `p`:
- If `IsHonourable B h` holds, retaliating preserves `V_rep` with probability `1`, whereas
  yielding loses `V_rep` with third-party observation probability `v` (retaining `(1 - v) * V_rep`).
- If `¬ IsHonourable B h`, common-knowledge honour is already lost (`0` reputation value). -/
def continuationPayoff {Sit : Type*} (p : RepeatedHonourParams) (B : BeliefHierarchy Sit)
    (h : History Sit) (a : Response) : ℝ :=
  let repOnRetaliate : ℝ := if IsHonourable B h then p.repValue else 0
  let repOnYield : ℝ := if IsHonourable B h then (1 - p.visibility) * p.repValue else 0
  match a with
  | .retaliate => -((1 - p.deterrence) * p.stakes + p.conflictCost +
      p.stateReliability * p.stateSanction) + repOnRetaliate
  | .yield => -((1 - p.stateLegitimacy * p.stateReliability) * p.stakes) + repOnYield

/-- Exact algebraic difference `payoff(retaliate) - payoff(yield)` on ANY honourable history. -/
theorem continuationPayoff_diff_on_honourable {Sit : Type*} (p : RepeatedHonourParams)
    (B : BeliefHierarchy Sit) {h : History Sit} (hh : IsHonourable B h) :
    continuationPayoff p B h .retaliate - continuationPayoff p B h .yield =
      (p.deterrence * p.stakes + p.visibility * p.repValue) -
        (p.stateReliability * (p.stateLegitimacy * p.stakes + p.stateSanction) +
          p.conflictCost) := by
  unfold continuationPayoff
  simp only [hh, ↓reduceIte]
  ring

/-- Exact algebraic difference `payoff(retaliate) - payoff(yield)` on ANY dishonoured history. -/
theorem continuationPayoff_diff_on_dishonoured {Sit : Type*} (p : RepeatedHonourParams)
    (B : BeliefHierarchy Sit) {h : History Sit} (hh : ¬ IsHonourable B h) :
    continuationPayoff p B h .retaliate - continuationPayoff p B h .yield =
      p.deterrence * p.stakes -
        (p.stateReliability * (p.stateLegitimacy * p.stakes + p.stateSanction) +
          p.conflictCost) := by
  unfold continuationPayoff
  simp only [hh, ↓reduceIte]
  ring

/-- **Subgame-perfect honour equilibrium across all histories, situations, and strategies:**
A disposition `π : Disposition Sit` is an honour equilibrium for `(p, B)` if:
1. It retaliates at every honourable history `h` and every unanticipated situation `σ : Sit`,
2. At EVERY history `h : History Sit`, EVERY situation `σ : Sit`, and against EVERY alternative
   disposition `π' : Disposition Sit`, no deviation improves continuation payoff. -/
def IsHonourEquilibrium {Sit : Type*} (p : RepeatedHonourParams)
    (B : BeliefHierarchy Sit) (π : Disposition Sit) : Prop :=
  (∀ h : History Sit, IsHonourable B h → ∀ σ : Sit, π h σ = .retaliate) ∧
    (∀ (h : History Sit) (σ : Sit) (π' : Disposition Sit),
      continuationPayoff p B h (π' h σ) ≤ continuationPayoff p B h (π h σ))

/-- Canonical predicate-driven honour disposition: retaliate on EVERY unanticipated
situation `σ` whenever `IsHonourable B h` holds; yield once honour is broken. -/
def predicateHonourDisposition {Sit : Type*} (B : BeliefHierarchy Sit) : Disposition Sit :=
  fun h _ => if IsHonourable B h then .retaliate else .yield

/-- **Quantified equilibrium characterization (`iff` over ALL histories, situations,
strategies, and belief hierarchies):**
Suppose `Sit` is nonempty, `B` admits at least one honourable history (e.g., `[]` for
`canonicalBeliefs`), and immediate self-help alone without reputation does not strictly
beat state deference (`η * D ≤ r * (L * D + sPen) + cH`, so honour is genuinely sustained
by reputation rather than immediate payoff). Then an honour equilibrium disposition exists
**if and only if** third-party-visible reputation cost plus personal deterrence weakly
exceeds state enforcement plus conflict cost:
`r * (L * D + sPen) + cH ≤ η * D + v * V_rep`. -/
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

/-- **Necessary condition — third-party visibility is essential:**
When state enforcement + conflict cost strictly exceeds immediate deterrence
(`η * D < r * (L * D + sPen) + cH`) and third-party visibility is zero (`v = 0`),
NO disposition `π : Disposition Sit` can be an honour equilibrium for ANY belief hierarchy
`B` admitting an honourable history. -/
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

/-- **Necessary condition — strong state enforcement eliminates ALL honour equilibria:**
Whenever effective state enforcement plus conflict cost strictly exceeds personal
deterrence plus third-party-visible reputation value, NO honour equilibrium exists. -/
theorem strong_state_eliminates_honour_equilibrium {Sit : Type*} [Nonempty Sit]
    (p : RepeatedHonourParams) (B : BeliefHierarchy Sit)
    (hHon : ∃ h₀ : History Sit, IsHonourable B h₀)
    (hstrong : p.deterrence * p.stakes + p.visibility * p.repValue <
      p.stateReliability * (p.stateLegitimacy * p.stakes + p.stateSanction) + p.conflictCost) :
    ∀ π : Disposition Sit, ¬ IsHonourEquilibrium p B π := by
  intro π ⟨hret, hopt⟩
  obtain ⟨h₀, hh₀⟩ := hHon
  obtain ⟨σ₀⟩ := ‹Nonempty Sit›
  have hdev := hopt h₀ σ₀ (fun _ _ => .yield)
  rw [hret h₀ hh₀ σ₀] at hdev
  have hdiff := continuationPayoff_diff_on_honourable p B hh₀
  linarith

/-- **Strict visibility threshold for honour equilibrium:**
When `repValue > 0` and immediate self-help is net-costly (`η * D < r * (L * D + sPen) + cH`),
any honour equilibrium requires third-party visibility strictly above zero:
`v ≥ (r * (L * D + sPen) + cH - η * D) / V_rep > 0`. -/
theorem honour_equilibrium_visibility_lower_bound {Sit : Type*} [Nonempty Sit]
    (p : RepeatedHonourParams) (B : BeliefHierarchy Sit)
    (hHon : ∃ h₀ : History Sit, IsHonourable B h₀)
    (hV : 0 < p.repValue)
    (hstrict : p.deterrence * p.stakes <
      p.stateReliability * (p.stateLegitimacy * p.stakes + p.stateSanction) + p.conflictCost)
    {π : Disposition Sit} (hEq : IsHonourEquilibrium p B π) :
    (p.stateReliability * (p.stateLegitimacy * p.stakes + p.stateSanction) +
        p.conflictCost - p.deterrence * p.stakes) / p.repValue ≤ p.visibility ∧
      0 < p.visibility := by
  have hcond := (honour_equilibrium_exists_iff p B hHon hstrict.le).mp ⟨π, hEq⟩
  have hbound :
      (p.stateReliability * (p.stateLegitimacy * p.stakes + p.stateSanction) +
        p.conflictCost - p.deterrence * p.stakes) / p.repValue ≤ p.visibility := by
    rw [div_le_iff₀ hV]
    linarith
  have hpos_num :
      0 < p.stateReliability * (p.stateLegitimacy * p.stakes + p.stateSanction) +
        p.conflictCost - p.deterrence * p.stakes := by linarith
  have hpos_div : 0 < (p.stateReliability * (p.stateLegitimacy * p.stakes + p.stateSanction) +
      p.conflictCost - p.deterrence * p.stakes) / p.repValue := div_pos hpos_num hV
  exact ⟨hbound, lt_of_lt_of_le hpos_div hbound⟩

end HonourPredicateAndBeliefHierarchy

section FiniteRuleImpossibility

open scoped Classical

/-- A finite condition-action rule list: a finite table of explicit `(history, situation,
response)` rules plus a default fallback action for unanticipated pairs. -/
structure FiniteRuleList (Sit : Type*) where
  /-- Explicit finite condition-action rules. -/
  entries : List (History Sit × Sit × Response)
  /-- Default fallback action when `(h, σ)` does not match any listed rule. -/
  defaultAct : Response

/-- Evaluation of a finite condition-action rule list on `(h, σ)` (first matching rule,
or `defaultAct` if unanticipated). -/
def evalRuleList {Sit : Type*} [DecidableEq Sit] (L : FiniteRuleList Sit)
    (h : History Sit) (σ : Sit) : Response :=
  match L.entries.find? (fun entry => decide (entry.1 = h ∧ entry.2.1 = σ)) with
  | some entry => entry.2.2
  | none => L.defaultAct

/-- **Impossibility Theorem A (unanticipated situations beat every finite rule table):**
Let `Sit` be an open-ended situation space and `D : Disposition Sit` any honour disposition
that at history `h₀` distinguishes infinitely many serious affronts (`D h₀ σ = .retaliate`)
and infinitely many non-affronts (`D h₀ σ = .yield`). Then for **every** finite
condition-action rule list `L : FiniteRuleList Sit`, there exists an unanticipated situation
`σ` (not appearing anywhere in `L.entries`) on which `L` fails to reproduce `D`. -/
theorem no_finite_rule_list_reproduces_unanticipated_honour {Sit : Type*} [DecidableEq Sit]
    (D : Disposition Sit) (h₀ : History Sit)
    (hInfRet : Set.Infinite {σ : Sit | D h₀ σ = .retaliate})
    (hInfYld : Set.Infinite {σ : Sit | D h₀ σ = .yield})
    (L : FiniteRuleList Sit) :
    ∃ σ : Sit, (∀ e ∈ L.entries, e.2.1 ≠ σ) ∧ evalRuleList L h₀ σ ≠ D h₀ σ := by
  let covered : Set Sit := {σ : Sit | ∃ e ∈ L.entries, e.2.1 = σ}
  have hcov_fin : covered.Finite := by
    have hsub : covered ⊆ ↑(L.entries.map fun e => e.2.1).toFinset := by
      intro σ hσ
      rcases hσ with ⟨e, he, rfl⟩
      simp only [Finset.mem_coe, List.mem_toFinset, List.mem_map]
      exact ⟨e, he, rfl⟩
    exact Set.Finite.subset (Finset.finite_toSet _) hsub
  cases hdef : L.defaultAct with
  | retaliate =>
    have hdiff_inf : ({σ : Sit | D h₀ σ = .yield} \ covered).Infinite := hInfYld.sdiff hcov_fin
    obtain ⟨σ, hσ_yld, hσ_not⟩ := hdiff_inf.nonempty
    have hnot : ∀ e ∈ L.entries, e.2.1 ≠ σ := fun e he heq => hσ_not ⟨e, he, heq⟩
    refine ⟨σ, hnot, ?_⟩
    have hfind : L.entries.find? (fun entry => decide (entry.1 = h₀ ∧ entry.2.1 = σ)) = none := by
      rw [List.find?_eq_none]
      intro e he hdec
      have hpair : e.1 = h₀ ∧ e.2.1 = σ := of_decide_eq_true hdec
      exact hnot e he hpair.2
    unfold evalRuleList
    rw [hfind, hdef]
    have hy : D h₀ σ = .yield := hσ_yld
    rw [hy]
    simp
  | yield =>
    have hdiff_inf : ({σ : Sit | D h₀ σ = .retaliate} \ covered).Infinite := hInfRet.sdiff hcov_fin
    obtain ⟨σ, hσ_ret, hσ_not⟩ := hdiff_inf.nonempty
    have hnot : ∀ e ∈ L.entries, e.2.1 ≠ σ := fun e he heq => hσ_not ⟨e, he, heq⟩
    refine ⟨σ, hnot, ?_⟩
    have hfind : L.entries.find? (fun entry => decide (entry.1 = h₀ ∧ entry.2.1 = σ)) = none := by
      rw [List.find?_eq_none]
      intro e he hdec
      have hpair : e.1 = h₀ ∧ e.2.1 = σ := of_decide_eq_true hdec
      exact hnot e he hpair.2
    unfold evalRuleList
    rw [hfind, hdef]
    have hr : D h₀ σ = .retaliate := hσ_ret
    rw [hr]
    simp

/-- History-sensitive escalation-honour disposition on `History ℕ`:
retaliates on an unbroken honour record whenever the provocation index `σ` meets or
exceeds the cumulative history length `h.length` (modeling relational escalation whose
sensitivity adapts across unbounded interaction histories). -/
def escalationHonourDisposition : Disposition ℕ :=
  fun h σ => if NoObservedYield h ∧ h.length ≤ σ then .retaliate else .yield

/-- Helper history of `n` consecutive observed retaliations (always satisfies `NoObservedYield`
and has exact length `n`). -/
def retaliationChain (n : ℕ) : History ℕ :=
  List.replicate n ⟨0, .retaliate, true⟩

lemma retaliationChain_length (n : ℕ) : (retaliationChain n).length = n := by
  simp [retaliationChain]

lemma retaliationChain_noObservedYield (n : ℕ) : NoObservedYield (retaliationChain n) := by
  intro e he _
  have hmem := List.eq_of_mem_replicate he
  rw [hmem]

/-- **Impossibility Theorem B (Myhill–Nerode non-finiteness on the full history space):**
For **every** finite state count `k : ℕ`, **every** finite history classifier
`R : History ℕ → Fin k`, and **every** rule readout `f : Fin k → ℕ → Response`, there
exist a history `h : History ℕ` and an affront `σ : ℕ` such that
`f (R h) σ ≠ escalationHonourDisposition h σ`.
No finite-state condition-action rule machine of ANY size reproduces the honour
disposition over the full history space. -/
theorem no_finite_state_classifier_reproduces_history_honour (k : ℕ)
    (R : History ℕ → Fin k) (f : Fin k → ℕ → Response) :
    ∃ (h : History ℕ) (σ : ℕ), f (R h) σ ≠ escalationHonourDisposition h σ := by
  by_contra hall
  push Not at hall
  have hlt : Fintype.card (Fin k) < Fintype.card (Fin (k + 1)) := by
    simp
  obtain ⟨i, j, hij, hEq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun m : Fin (k + 1) => R (retaliationChain m.val)) hlt
  have hne_val : i.val ≠ j.val := fun hv => hij (Fin.ext hv)
  rcases lt_or_gt_of_ne hne_val with hlt_ij | hgt_ij
  · have h1 := hall (retaliationChain i.val) i.val
    have h2 := hall (retaliationChain j.val) i.val
    rw [hEq] at h1
    have hdisp1 : escalationHonourDisposition (retaliationChain i.val) i.val = .retaliate := by
      unfold escalationHonourDisposition
      simp [retaliationChain_noObservedYield, retaliationChain_length]
    have hdisp2 : escalationHonourDisposition (retaliationChain j.val) i.val = .yield := by
      unfold escalationHonourDisposition
      have hnotle : ¬ j.val ≤ i.val := not_le.mpr hlt_ij
      simp [retaliationChain_length, hnotle]
    rw [hdisp1] at h1
    rw [hdisp2] at h2
    have hcontra : Response.retaliate = Response.yield := h1.symm.trans h2
    cases hcontra
  · have h1 := hall (retaliationChain j.val) j.val
    have h2 := hall (retaliationChain i.val) j.val
    rw [← hEq] at h1
    have hdisp1 : escalationHonourDisposition (retaliationChain j.val) j.val = .retaliate := by
      unfold escalationHonourDisposition
      simp [retaliationChain_noObservedYield, retaliationChain_length]
    have hdisp2 : escalationHonourDisposition (retaliationChain i.val) j.val = .yield := by
      unfold escalationHonourDisposition
      have hnotle : ¬ i.val ≤ j.val := not_le.mpr hgt_ij
      simp [retaliationChain_length, hnotle]
    rw [hdisp1] at h1
    rw [hdisp2] at h2
    have hcontra : Response.retaliate = Response.yield := h1.symm.trans h2
    cases hcontra

end FiniteRuleImpossibility

end

end Unification.Anthro.PoliticalEconomy.HonourCulture
