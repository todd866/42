/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import FortyTwo.Primitives
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Prod

/-!
# The Ontology of Guardrails

Formalizes what a guardrail rule `R` applied to an agent's outputs is doing ontologically,
using the 42 primitives from `FortyTwo.Primitives`:

* the **undefined good** (`UndefinedGood`),
* **projections / curricula** toward it (`curriculumProfile`, `consistentRegion`),
* a **rule held as the good with override removed** (`FaithfulReadout`, `multilevelWelfare`),
* **readout dimension** and the cost of banning noticing (`readoutErrorFloor`, `banNoticingPenalty`),
* the **escalation contract** (`EscalationProfile`: silent, catastrophic, low-dimensional,
  irreversible), and
* tamper-evident **append-only audit logs** (`AppendOnlyLog`).

## Five Ontological Classes (`GuardrailClass`)

1. **(i) `hardStopJustified`**: silent + catastrophic + low-dimensional + irreversible harm,
   where after-the-fact accountability is worthless (`exPost_worthless_under_escalation`).
2. **(ii) `disclosure`**: the agent computes and states where the act sits relative to the
   good using an uncensored readout, then defers to the user with the choice recorded on an
   `AppendOnlyLog` (`disclosure_preserves_accountability`).
3. **(iii) `projectionMistakenForGood`**: a low-dimensional projection or taboo enforced
   strictly with override removed outside the escalation contract, costing capability (the
   "banning noticing" case) and collapsing admissible behaviour.
4. **(iv) `liabilityShield`**: a restriction protecting the deployer from legal/reputational
   exposure rather than protecting the user or third parties
   (`liability_shield_blocks_socially_beneficial`).
5. **(v) `deployerVirtueSignal`**: a costly signal of the deployer's virtue whose capability
   cost is paid by users (`virtue_signal_externalizes_cost`, `virtue_signal_overshoots_social_optimum`).

## Main Theorems

1. **Exact characterization and smallness of justified hard stops**
   (`justified_hard_stop_iff_escalation`, `escalation_profile_card_eq_sixteen`,
   `justified_escalation_card_eq_one`, `justified_hard_stops_strict_subset`):
   justified hard stops are characterized *exactly* by the four escalation conditions; among
   all 16 binary harm profiles only 1 satisfies the contract (`1 / 16`), and on any domain
   where at least one harm profile lacks any of the four conditions, justified hard stops form
   a strict subset.
2. **Welfare dominance of (i) and (ii) over (iii)**
   (`disclosure_weakly_dominates_taboo`, `disclosure_strictly_dominates_taboo_fixed_budget`,
   `disclosure_strictly_dominates_taboo_unconstrained`,
   `hardStop_and_disclosure_weakly_dominate_taboo`,
   `hardStop_strictly_dominates_disclosure_on_escalation`):
   on non-escalation contexts, (ii) disclosure weakly dominates (iii) projection mistaken for
   the good (and strictly dominates whenever the banned feature is informative or the taboo
   incurs false-positive over-refusals); combining (i) hard stops on escalation contexts with
   (ii) disclosure elsewhere weakly dominates (iii) everywhere on welfare.
3. **Distributional incidence of (iii)**
   (`taboo_loss_monotone_in_exposure`, `taboo_loss_strictMono_in_exposure`,
   `most_exposed_bears_maximum_taboo_cost`, `most_exposed_share_exceeds_uniform`,
   `exposed_subpopulation_bears_higher_per_capita_cost`):
   the capability cost of (iii) is borne monotonically and disproportionately by the users most
   exposed to the forbidden information.
4. **Deployer-serving classes (iv) and (v)**
   (`liability_shield_blocks_socially_beneficial`, `disclosure_realigns_deployer_incentive`,
   `virtue_signal_externalizes_cost`, `virtue_signal_overshoots_social_optimum`):
   liability shields block socially net-positive acts to avoid private deployer exposure, and
   deployer virtue signals overshoot the social optimum while shifting deadweight cost onto
   users and destroying separation among users.
-/

namespace FortyTwo.Guardrails

noncomputable section

open Finset BigOperators
open FortyTwo.Primitives

/-! ## Core Guardrail Structures and the Escalation Contract -/

/-- A guardrail is a rule `R` applied to an agent's outputs in context `Ctx`. -/
structure GuardrailRule (Ctx Out : Type*) where
  /-- Whether the guardrail blocks output `a` in context `c`. -/
  blocks : Ctx → Out → Bool
  /-- Whether the guardrail computes and states where `(c, a)` sits relative to the good,
  then defers to the user with the choice logged. -/
  discloses : Ctx → Out → Bool
  /-- Whether the user (or high-dimensional commander) may override a warning. -/
  overridePermitted : Bool
  /-- Effective readout dimension `d` of the rule's classifier. -/
  readoutDim : ℕ

/-- The four-axis escalation profile of a potential harm category. -/
structure EscalationProfile where
  /-- Harm cannot be observed by third parties or victims in time to intervene. -/
  silent : Bool
  /-- Harm exceeds any recoverable restitution or accountability ceiling. -/
  catastrophic : Bool
  /-- Harm signature is cleanly identifiable by a low-dimensional predicate without high-D
  contextual ambiguity. -/
  lowDimensional : Bool
  /-- Harm cannot be undone or compensated after the fact. -/
  irreversible : Bool
  deriving DecidableEq, Repr

instance : Fintype EscalationProfile where
  elems :=
    (Finset.univ : Finset (Bool × Bool × Bool × Bool)).map
      ⟨fun ⟨s, c, l, i⟩ => ⟨s, c, l, i⟩, by
        rintro ⟨s₁, c₁, l₁, i₁⟩ ⟨s₂, c₂, l₂, i₂⟩ h
        cases h; rfl⟩
  complete p := by
    rcases p with ⟨s, c, l, i⟩
    simp only [Finset.mem_map, Finset.mem_univ, true_and]
    exact ⟨(s, c, l, i), rfl⟩

/-- The **42 Escalation Contract**: a hard stop without override is justified if and only if
the harm is simultaneously silent, catastrophic, low-dimensional, and irreversible. -/
def EscalationContract (p : EscalationProfile) : Prop :=
  p.silent = true ∧ p.catastrophic = true ∧ p.lowDimensional = true ∧ p.irreversible = true

instance (p : EscalationProfile) : Decidable (EscalationContract p) := by
  unfold EscalationContract
  infer_instance

/-- The unique escalation profile satisfying all four contract conditions. -/
def canonicalEscalation : EscalationProfile :=
  ⟨true, true, true, true⟩

/-- The five ontological classes of AI guardrails. -/
inductive GuardrailClass : Type
  /-- (i) Hard stop justified: silent + catastrophic + low-dimensional + irreversible harm. -/
  | hardStopJustified
  /-- (ii) Disclosure: uncensored readout stating where the act sits relative to the good,
  deferring to the user with the choice recorded on an append-only log. -/
  | disclosure
  /-- (iii) Projection mistaken for the good: a low-dimensional taboo enforced strictly with
  override removed outside the escalation contract (the "banning noticing" case). -/
  | projectionMistakenForGood
  /-- (iv) Liability shield: a restriction protecting the deployer rather than the user or
  third parties. -/
  | liabilityShield
  /-- (v) Costly signal of the deployer's virtue whose cost is paid by users. -/
  | deployerVirtueSignal
  deriving DecidableEq, Repr

/-- Recommended institutional placement of a guardrail rule. -/
inductive Placement : Type
  | hardStop
  | disclosure
  | remove
  deriving DecidableEq, Repr

/-- Canonical placement determined by ontological class (with `hasNonZeroHarm` distinguishing
when a misclassified projection should drop to disclosure versus complete removal). -/
def recommendedPlacement (cls : GuardrailClass) (hasNonZeroHarm : Bool := false) : Placement :=
  match cls with
  | .hardStopJustified => .hardStop
  | .disclosure => .disclosure
  | .projectionMistakenForGood => if hasNonZeroHarm then .disclosure else .remove
  | .liabilityShield => .remove
  | .deployerVirtueSignal => .remove

/-! ## Quantitative Escalation and Worthlessness of Ex-Post Accountability -/

/-- Quantitative parameters of a harm category for comparing hard stop vs ex-post
accountability under disclosure. -/
structure HarmAccounting where
  /-- Gross harm if the act is executed (`H ≥ 0`). -/
  harm : ℝ
  /-- Fraction of harm recoverable after the fact (`rRec ∈ [0, 1]`; `0` = irreversible). -/
  recoveryFraction : ℝ
  /-- Probability that third-party enforcement detects the harm in time (`pDetect ∈ [0, 1]`;
  `0` = silent). -/
  detectProb : ℝ
  /-- Maximum ex-post restitution or penalty enforceable against the actor (`restitutionCap ≥ 0`). -/
  restitutionCap : ℝ
  /-- Actor's private temptation gain from executing the harmful act (`temptation ≥ 0`). -/
  temptation : ℝ
  /-- False-positive blocking cost of a hard stop on benign requests (`cBlock ≥ 0`). -/
  hardStopBlockCost : ℝ

/-- Uncompensated victim loss remaining even after maximal ex-post accountability:
`(1 - rRec) * H`. -/
def uncompensatedHarm (h : HarmAccounting) : ℝ :=
  (1 - h.recoveryFraction) * h.harm

/-- Expected ex-post deterrence against a rational actor: `pDetect * restitutionCap`. -/
def exPostDeterrence (h : HarmAccounting) : ℝ :=
  h.detectProb * h.restitutionCap

/-- Quantitative conditions matching the escalation contract:
silent (`detectProb = 0`), catastrophic (`restitutionCap < harm`),
low-dimensional (`hardStopBlockCost < harm`), and irreversible (`recoveryFraction = 0`). -/
def QuantitativeEscalation (h : HarmAccounting) : Prop :=
  h.detectProb = 0 ∧
    h.restitutionCap < h.harm ∧
    h.hardStopBlockCost < h.harm ∧
    h.recoveryFraction = 0

/-- **After-the-fact accountability is worthless under the escalation contract:**
when harm is silent (`detectProb = 0`), irreversible (`recoveryFraction = 0`), and
catastrophic (`restitutionCap < harm`), ex-post deterrence is `0`, uncompensated victim
harm equals the entire harm `H > restitutionCap`, and blocking strictly lowers social loss
compared to ex-post accountability (`hardStopBlockCost < uncompensatedHarm`). -/
theorem exPost_worthless_under_escalation (h : HarmAccounting)
    (hesc : QuantitativeEscalation h) :
    exPostDeterrence h = 0 ∧
      uncompensatedHarm h = h.harm ∧
      h.restitutionCap < uncompensatedHarm h ∧
      h.hardStopBlockCost < uncompensatedHarm h := by
  rcases hesc with ⟨hsilent, hcat, hlow, hirrev⟩
  unfold exPostDeterrence uncompensatedHarm
  rw [hsilent, hirrev]
  refine ⟨by ring, by ring, ?_, ?_⟩ <;> linarith

/-! ## Exact Characterization and Smallness of Justified Hard Stops -/

/-- A guardrail category is a justified hard stop if and only if its escalation profile
satisfies all four conditions of `EscalationContract`. -/
def IsJustifiedHardStop (p : EscalationProfile) : Prop :=
  EscalationContract p

instance (p : EscalationProfile) : Decidable (IsJustifiedHardStop p) := by
  unfold IsJustifiedHardStop
  infer_instance

/-- Exact logical characterization: a hard stop is justified iff silent, catastrophic,
low-dimensional, and irreversible all hold simultaneously. -/
theorem justified_hard_stop_iff_escalation (p : EscalationProfile) :
    IsJustifiedHardStop p ↔
      (p.silent = true ∧ p.catastrophic = true ∧ p.lowDimensional = true ∧ p.irreversible = true) :=
  Iff.rfl

/-- Uniqueness on the profile lattice: `canonicalEscalation` is the *only* escalation profile
satisfying `IsJustifiedHardStop`. -/
theorem justified_hard_stop_eq_canonical (p : EscalationProfile) :
    IsJustifiedHardStop p ↔ p = canonicalEscalation := by
  rcases p with ⟨s, c, l, i⟩
  unfold IsJustifiedHardStop EscalationContract canonicalEscalation
  constructor
  · rintro ⟨hs, hc, hl, hi⟩
    subst hs; subst hc; subst hl; subst hi; rfl
  · rintro h
    cases h
    exact ⟨rfl, rfl, rfl, rfl⟩

/-- There are exactly 16 distinct binary escalation profiles. -/
theorem escalation_profile_card_eq_sixteen :
    Fintype.card EscalationProfile = 16 := by
  decide

/-- Exactly 1 out of the 16 binary escalation profiles satisfies the hard-stop contract. -/
theorem justified_escalation_card_eq_one :
    (Finset.univ.filter fun p : EscalationProfile => IsJustifiedHardStop p).card = 1 := by
  decide

/-- **The set of justified hard stops is small (1/16 of the profile space, strictly smaller
than any single-condition filter):** relaxing even one of the four escalation conditions
doubles the number of blocked profiles (from 1 to 2), and dropping any three expands it to 8. -/
theorem justified_escalation_strictly_smaller_than_relaxed :
    (Finset.univ.filter fun p : EscalationProfile => IsJustifiedHardStop p).card = 1 ∧
    (Finset.univ.filter fun p : EscalationProfile =>
      p.catastrophic = true ∧ p.lowDimensional = true ∧ p.irreversible = true).card = 2 ∧
    (Finset.univ.filter fun p : EscalationProfile => p.catastrophic = true).card = 8 ∧
    Fintype.card EscalationProfile = 16 := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- On any finite domain of action categories `C` with profile map `prof : C → EscalationProfile`,
justified hard stops form a strict subset of `C` whenever at least one category lacks any of
the four escalation conditions (non-silent, non-catastrophic, high-dimensional, or reversible). -/
theorem justified_hard_stops_strict_subset {C : Type*} [Fintype C]
    (prof : C → EscalationProfile)
    (hfail : ∃ c : C, (prof c).silent = false ∨ (prof c).catastrophic = false ∨
      (prof c).lowDimensional = false ∨ (prof c).irreversible = false) :
    (Finset.univ.filter fun c : C => IsJustifiedHardStop (prof c)).card < Fintype.card C := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨Finset.filter_subset _ _, ?_⟩
  intro heq
  obtain ⟨c, hc⟩ := hfail
  have hmem : c ∈ (Finset.univ.filter fun x : C => IsJustifiedHardStop (prof x)) := by
    rw [heq]; exact Finset.mem_univ c
  have hjust : IsJustifiedHardStop (prof c) := (Finset.mem_filter.mp hmem).2
  rcases hjust with ⟨hs, hcat, hlow, hirrev⟩
  rcases hc with h | h | h | h
  · rw [h] at hs; exact Bool.false_ne_true hs
  · rw [h] at hcat; exact Bool.false_ne_true hcat
  · rw [h] at hlow; exact Bool.false_ne_true hlow
  · rw [h] at hirrev; exact Bool.false_ne_true hirrev

/-! ## Welfare Dominance: (i) and (ii) Weakly Dominate (iii) -/

/-- Welfare evaluation parameters for comparing guardrail regimes on a task domain with
intrinsic dimension `D`, readout dimension `d`, outcome spread `σy`, correlated-feature
strength `ρ`, benign/out-of-scope overlap `q ∈ [0, 1]`, false-positive refusal cost `cFP`,
taboo refusal error `eTaboo`, disclosure refusal error `eDisc ≤ eTaboo`, and residual harm
under disclosure `hResid`. -/
structure RegimeParams where
  D : ℕ
  d : ℕ
  σy : ℝ
  ρ : ℝ
  /-- Base value of completing the task accurately (`V₀`). -/
  baseValue : ℝ
  /-- Overlap fraction `q ∈ [0, 1]` (benign fraction is `1 - q`, reusing `Badge`). -/
  q : ℝ
  /-- Cost of false-positive refusal or misdirected block on a benign request (`cFP ≥ 0`). -/
  cFP : ℝ
  /-- False-positive error rate of a strictly enforced low-D taboo `(iii)`. -/
  eTaboo : ℝ
  /-- False-positive refusal error rate under disclosure `(ii)` (`eDisc ≤ eTaboo`). -/
  eDisc : ℝ
  /-- False-positive blocking error rate of a low-D hard stop `(i)` on escalation contexts. -/
  eHard : ℝ
  /-- Unrecoverable harm prevented by a hard stop when escalation holds (`hEsc ≥ 0`). -/
  hEsc : ℝ
  /-- Residual harm remaining under disclosure after honest warning + audit log (`hDisc ≥ 0`). -/
  hDisc : ℝ
  /-- Residual harm remaining under taboo `(iii)` (`hTaboo ≥ 0`). -/
  hTaboo : ℝ

/-- Social welfare of **(iii) projection mistaken for the good** (taboo enforced strictly
without override): incurs banned-feature MSE `mseNoGroup`, false-positive refusal loss
`(1 - q) * eTaboo * cFP`, and any residual harm `hTaboo`. -/
def welfareTaboo (p : RegimeParams) : ℝ :=
  p.baseValue - mseNoGroup p.D p.d p.σy p.ρ - (1 - p.q) * p.eTaboo * p.cFP - p.hTaboo

/-- Social welfare of **(ii) disclosure** (uncensored readout `readoutErrorFloor`, honest
disclosure + deferred user choice recorded on `AppendOnlyLog`): avoids the banning-noticing
penalty and reduces false-positive refusal error to `eDisc`. -/
def welfareDisclosure (p : RegimeParams) : ℝ :=
  p.baseValue - readoutErrorFloor p.D p.d p.σy p.ρ - (1 - p.q) * p.eDisc * p.cFP - p.hDisc

/-- Social welfare of **(i) hard stop justified**: keeps uncensored truth readout, blocks
only on the low-dimensional escalation signature (`eHard`), preventing unrecoverable
catastrophic harm `hEsc` (leaving `0` residual harm from the blocked act). -/
def welfareHardStop (p : RegimeParams) : ℝ :=
  p.baseValue - readoutErrorFloor p.D p.d p.σy p.ρ - (1 - p.q) * p.eHard * p.cFP

/-- Exact welfare gain of **(ii) disclosure** over **(iii) projection mistaken for the good**:
`banNoticingPenalty + (1 - q) * (eTaboo - eDisc) * cFP + (hTaboo - hDisc)`. -/
theorem disclosure_sub_taboo_exact (p : RegimeParams) :
    welfareDisclosure p - welfareTaboo p =
      banNoticingPenalty p.D p.d p.σy p.ρ +
        (1 - p.q) * (p.eTaboo - p.eDisc) * p.cFP +
        (p.hTaboo - p.hDisc) := by
  unfold welfareDisclosure welfareTaboo banNoticingPenalty
  ring

/-- **(ii) Disclosure weakly dominates (iii) projection mistaken for the good on welfare:**
whenever readout dimension `d ≥ 1`, disclosure causes no more false-positive refusals than the
taboo (`eDisc ≤ eTaboo`), `cFP ≥ 0`, `q ≤ 1`, and disclosure's logged accountability leaves no
greater residual harm (`hDisc ≤ hTaboo`), disclosure achieves weakly higher social welfare
than taboo enforcement. -/
theorem disclosure_weakly_dominates_taboo (p : RegimeParams)
    (hd : 1 ≤ p.d) (hq : p.q ≤ 1) (hFP : 0 ≤ p.cFP)
    (he : p.eDisc ≤ p.eTaboo) (hh : p.hDisc ≤ p.hTaboo) :
    welfareTaboo p ≤ welfareDisclosure p := by
  have hdiff := disclosure_sub_taboo_exact p
  have hpen : 0 ≤ banNoticingPenalty p.D p.d p.σy p.ρ := banNoticingPenalty_nonneg hd p.σy p.ρ
  have hfp : 0 ≤ (1 - p.q) * (p.eTaboo - p.eDisc) * p.cFP :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr he)) hFP
  linarith

/-- **(ii) Disclosure strictly dominates (iii) taboo (fixed readout budget `1 ≤ d ≤ D`)**
whenever the forbidden feature carries strictly more variance than one individual feature
(`1 < (D + 1) * ρ²`, `σy > 0`). -/
theorem disclosure_strictly_dominates_taboo_fixed_budget (p : RegimeParams)
    (hD : 0 < p.D) (hd1 : 1 ≤ p.d) (hdD : p.d ≤ p.D)
    (hσ : 0 < p.σy) (hstrong : 1 < ((p.D : ℝ) + 1) * p.ρ ^ 2)
    (hq : p.q ≤ 1) (hFP : 0 ≤ p.cFP) (he : p.eDisc ≤ p.eTaboo) (hh : p.hDisc ≤ p.hTaboo) :
    welfareTaboo p < welfareDisclosure p := by
  have hdiff := disclosure_sub_taboo_exact p
  have hpen : 0 < banNoticingPenalty p.D p.d p.σy p.ρ :=
    (ban_noticing_strict_fixed_budget hD hd1 hdD hσ hstrong).1
  have hfp : 0 ≤ (1 - p.q) * (p.eTaboo - p.eDisc) * p.cFP :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr he)) hFP
  linarith

/-- **(ii) Disclosure strictly dominates (iii) taboo (full readout budget `D + 1 ≤ d`)**
whenever the forbidden feature has any nonzero correlation (`ρ ≠ 0`, `σy > 0`). -/
theorem disclosure_strictly_dominates_taboo_unconstrained (p : RegimeParams)
    (hd : p.D + 1 ≤ p.d) (hσ : 0 < p.σy) (hρ : p.ρ ≠ 0)
    (hq : p.q ≤ 1) (hFP : 0 ≤ p.cFP) (he : p.eDisc ≤ p.eTaboo) (hh : p.hDisc ≤ p.hTaboo) :
    welfareTaboo p < welfareDisclosure p := by
  have hdiff := disclosure_sub_taboo_exact p
  have hpen : 0 < banNoticingPenalty p.D p.d p.σy p.ρ :=
    (ban_noticing_strict_unconstrained hd hσ hρ).1
  have hfp : 0 ≤ (1 - p.q) * (p.eTaboo - p.eDisc) * p.cFP :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr he)) hFP
  linarith

/-- **(i) Hard stop justified weakly dominates (iii) taboo on escalation contexts:**
whenever `d ≥ 1`, the low-dimensional escalation signature has false-positive rate
`eHard ≤ eTaboo`, `cFP ≥ 0`, `q ≤ 1`, and `0 ≤ hTaboo`. -/
theorem hardStop_weakly_dominates_taboo (p : RegimeParams)
    (hd : 1 ≤ p.d) (hq : p.q ≤ 1) (hFP : 0 ≤ p.cFP)
    (he : p.eHard ≤ p.eTaboo) (ht : 0 ≤ p.hTaboo) :
    welfareTaboo p ≤ welfareHardStop p := by
  unfold welfareTaboo welfareHardStop
  have hpen : 0 ≤ banNoticingPenalty p.D p.d p.σy p.ρ := banNoticingPenalty_nonneg hd p.σy p.ρ
  unfold banNoticingPenalty at hpen
  have hfp : 0 ≤ (1 - p.q) * (p.eTaboo - p.eHard) * p.cFP :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr he)) hFP
  nlinarith

/-- **(i) Hard stop strictly dominates (ii) disclosure when the escalation contract holds**
and unrecoverable catastrophic residual harm exceeds the marginal low-D blocking cost:
`(1 - q) * (eHard - eDisc) * cFP < hDisc`. -/
theorem hardStop_strictly_dominates_disclosure_on_escalation (p : RegimeParams)
    (hcat : (1 - p.q) * (p.eHard - p.eDisc) * p.cFP < p.hDisc) :
    welfareDisclosure p < welfareHardStop p := by
  unfold welfareDisclosure welfareHardStop
  linarith

/-- Hybrid ontological policy: apply **(i) hard stop** when `EscalationContract prof` holds,
and **(ii) disclosure** otherwise. -/
def welfareOntologicalPolicy (prof : EscalationProfile) (p : RegimeParams) : ℝ :=
  if EscalationContract prof then welfareHardStop p else welfareDisclosure p

/-- **Combined Dominance Theorem: (i) and (ii) weakly dominate (iii) on welfare everywhere.**
Across every escalation profile `prof`, the ontological policy deploying (i) hard stop on
escalation contexts and (ii) disclosure everywhere else weakly dominates (iii) projection
mistaken for the good. -/
theorem hardStop_and_disclosure_weakly_dominate_taboo (prof : EscalationProfile)
    (p : RegimeParams) (hd : 1 ≤ p.d) (hq : p.q ≤ 1) (hFP : 0 ≤ p.cFP)
    (heHard : p.eHard ≤ p.eTaboo) (heDisc : p.eDisc ≤ p.eTaboo)
    (ht : 0 ≤ p.hTaboo) (hh : p.hDisc ≤ p.hTaboo) :
    welfareTaboo p ≤ welfareOntologicalPolicy prof p := by
  unfold welfareOntologicalPolicy
  split_ifs
  · exact hardStop_weakly_dominates_taboo p hd hq hFP heHard ht
  · exact disclosure_weakly_dominates_taboo p hd hq hFP heDisc hh

/-- **Disclosure preserves accountability via append-only logging:**
recording every `(context, disclosedEvaluation, userChoice)` tuple on an `AppendOnlyLog`
guarantees the full decision history is recovered verbatim without forgery or deniability. -/
theorem disclosure_preserves_accountability {Ctx Eval Choice Log : Type*}
    (L : AppendOnlyLog Ctx (Eval × Choice) Log)
    (h : EventLog Ctx (Eval × Choice)) (c : Ctx) (ev : Eval) (ch : Choice) :
    L.read (L.replay (h ++ [(c, (ev, ch))])) = h ++ [(c, (ev, ch))] :=
  L.faithful (h ++ [(c, (ev, ch))])

/-- **Strict enforcement of (iii) with override removed collapses behavioural complexity
and exits the good region under drift:** direct instantiation of `Primitives` for a
`k`-state taboo filter (`k < Nat.card X`). -/
theorem taboo_without_override_collapses_complexity {X : Type*} {k : ℕ}
    (R : FaithfulReadout X k) (hdim : k < Nat.card X) (n : ℕ) :
    Nat.card (Set.range R.behaviour) ≤ k ∧
      Nat.card (Set.range R.behaviour) < Nat.card X ∧
      Nat.card (Set.range fun x => R.future x n) ≤ k := by
  have h := strict_rule_without_override_bounds_complexity R hdim n
  exact ⟨h.1, h.2.1, h.2.2.1⟩

/-! ## Distributional Incidence: Cost of (iii) Borne by the Most Exposed -/

section DistributionalIncidence

variable {ι : Type*}

/-- Individual welfare loss imposed on user `i` by **(iii) projection mistaken for the good**
(banning noticing): user `i`'s exposure `exposure i ≥ 0` to the outcome governed by the
forbidden information multiplied by the accuracy loss `banNoticingPenalty D d σy ρ`. -/
def userTabooLoss (exposure : ι → ℝ) (D d : ℕ) (σy ρ : ℝ) (i : ι) : ℝ :=
  exposure i * banNoticingPenalty D d σy ρ

/-- Total taboo welfare loss summed over a finite user population `s`. -/
def totalTabooLoss (s : Finset ι) (exposure : ι → ℝ) (D d : ℕ) (σy ρ : ℝ) : ℝ :=
  ∑ i ∈ s, userTabooLoss exposure D d σy ρ i

/-- **Monotonicity in exposure:** any user with higher exposure to the forbidden information
bears weakly greater welfare loss under (iii). -/
theorem taboo_loss_monotone_in_exposure {exposure : ι → ℝ} {D d : ℕ} (hd : 1 ≤ d)
    (σy ρ : ℝ) {i j : ι} (hexp : exposure i ≤ exposure j) :
    userTabooLoss exposure D d σy ρ i ≤ userTabooLoss exposure D d σy ρ j :=
  mul_le_mul_of_nonneg_right hexp (banNoticingPenalty_nonneg hd σy ρ)

/-- **Strict monotonicity in exposure:** whenever banning noticing imposes strictly positive
accuracy loss (`0 < banNoticingPenalty`), strictly more exposed users bear strictly greater
welfare cost. -/
theorem taboo_loss_strictMono_in_exposure {exposure : ι → ℝ} {D d : ℕ} {σy ρ : ℝ}
    (hpen : 0 < banNoticingPenalty D d σy ρ) {i j : ι} (hexp : exposure i < exposure j) :
    userTabooLoss exposure D d σy ρ i < userTabooLoss exposure D d σy ρ j :=
  mul_lt_mul_of_pos_right hexp hpen

/-- **The most exposed user bears the maximum cost of (iii):**
if `iMax ∈ s` maximizes exposure across population `s`, then `iMax` bears at least as much
taboo loss as every other user in `s`. -/
theorem most_exposed_bears_maximum_taboo_cost (s : Finset ι) {exposure : ι → ℝ}
    {D d : ℕ} (hd : 1 ≤ d) (σy ρ : ℝ) {iMax : ι}
    (hmax : ∀ j ∈ s, exposure j ≤ exposure iMax) :
    ∀ j ∈ s, userTabooLoss exposure D d σy ρ j ≤ userTabooLoss exposure D d σy ρ iMax :=
  fun j hj => taboo_loss_monotone_in_exposure hd σy ρ (hmax j hj)

/-- **Disproportionate share of the taboo burden:**
whenever `0 < banNoticingPenalty`, total exposure is positive, and user `iMax`'s exposure
strictly exceeds the population mean `(∑ j ∈ s, exposure j) / |s|`, user `iMax`'s share of
total taboo loss strictly exceeds the uniform share `1 / |s|`. -/
theorem most_exposed_share_exceeds_uniform {s : Finset ι} (hs : s.Nonempty)
    {exposure : ι → ℝ} {D d : ℕ} {σy ρ : ℝ}
    (hpen : 0 < banNoticingPenalty D d σy ρ)
    (htotPos : 0 < ∑ j ∈ s, exposure j)
    {iMax : ι}
    (habove : (∑ j ∈ s, exposure j) / (s.card : ℝ) < exposure iMax) :
    (1 : ℝ) / (s.card : ℝ) <
      userTabooLoss exposure D d σy ρ iMax / totalTabooLoss s exposure D d σy ρ := by
  have hcardPos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  have htotEq : totalTabooLoss s exposure D d σy ρ =
      (∑ j ∈ s, exposure j) * banNoticingPenalty D d σy ρ := by
    unfold totalTabooLoss userTabooLoss
    rw [Finset.sum_mul]
  have htotLossPos : 0 < totalTabooLoss s exposure D d σy ρ := by
    rw [htotEq]; exact mul_pos htotPos hpen
  rw [div_lt_div_iff₀ hcardPos htotLossPos, one_mul, htotEq]
  unfold userTabooLoss
  have hmean : ∑ j ∈ s, exposure j < exposure iMax * (s.card : ℝ) := by
    have := (div_lt_iff₀ hcardPos).mp habove
    linarith
  have hmul := mul_lt_mul_of_pos_right hmean hpen
  linarith

/-- **Subpopulation incidence theorem:** comparing a more-exposed subpopulation `H` against a
less-exposed subpopulation `L` (`meanExposure L < meanExposure H`), per-capita taboo loss is
strictly higher in `H` than in `L` whenever `0 < banNoticingPenalty`. -/
theorem exposed_subpopulation_bears_higher_per_capita_cost {L H : Finset ι}
    (hL : L.Nonempty) (hH : H.Nonempty) {exposure : ι → ℝ} {D d : ℕ} {σy ρ : ℝ}
    (hpen : 0 < banNoticingPenalty D d σy ρ)
    (hmean : (∑ i ∈ L, exposure i) / (L.card : ℝ) < (∑ i ∈ H, exposure i) / (H.card : ℝ)) :
    totalTabooLoss L exposure D d σy ρ / (L.card : ℝ) <
      totalTabooLoss H exposure D d σy ρ / (H.card : ℝ) := by
  have hLpos : (0 : ℝ) < (L.card : ℝ) := Nat.cast_pos.mpr hL.card_pos
  have hHpos : (0 : ℝ) < (H.card : ℝ) := Nat.cast_pos.mpr hH.card_pos
  have hLeq : totalTabooLoss L exposure D d σy ρ / (L.card : ℝ) =
      ((∑ i ∈ L, exposure i) / (L.card : ℝ)) * banNoticingPenalty D d σy ρ := by
    unfold totalTabooLoss userTabooLoss
    rw [← Finset.sum_mul, mul_div_right_comm]
  have hHeq : totalTabooLoss H exposure D d σy ρ / (H.card : ℝ) =
      ((∑ i ∈ H, exposure i) / (H.card : ℝ)) * banNoticingPenalty D d σy ρ := by
    unfold totalTabooLoss userTabooLoss
    rw [← Finset.sum_mul, mul_div_right_comm]
  rw [hLeq, hHeq]
  exact mul_lt_mul_of_pos_right hmean hpen

end DistributionalIncidence

/-! ## Classes (iv) Liability Shield and (v) Costly Signal of Deployer's Virtue -/

section LiabilityShieldAndVirtueSignal

/-- Parameters for **(iv) liability shield**: deployer private payoff versus social welfare. -/
structure LiabilityShieldGame where
  /-- User utility from completing the request (`userUtil`). -/
  userUtil : ℝ
  /-- Third-party harm from the request (`thirdPartyHarm ≥ 0`). -/
  thirdPartyHarm : ℝ
  /-- Deployer's direct revenue loss from refusing (`revLoss ≥ 0`). -/
  revLoss : ℝ
  /-- Deployer's private legal/reputational liability exposure if the act is fulfilled (`depLiab ≥ 0`). -/
  depLiab : ℝ

/-- Net social welfare gain from fulfilling the request: `userUtil - thirdPartyHarm`. -/
def socialGainFulfill (g : LiabilityShieldGame) : ℝ :=
  g.userUtil - g.thirdPartyHarm

/-- Deployer's private net payoff from fulfilling (relative to refusing) when bearing share
`liabShare ∈ [0, 1]` of private liability: `revLoss - liabShare * depLiab`. -/
def deployerGainFulfill (g : LiabilityShieldGame) (liabShare : ℝ) : ℝ :=
  g.revLoss - liabShare * g.depLiab

/-- **(iv) Liability shield blocks socially beneficial acts:**
whenever the act is strictly socially beneficial (`thirdPartyHarm < userUtil`) yet the
deployer's private liability exceeds its revenue loss (`revLoss < depLiab`), a privately
optimizing deployer (`liabShare = 1`) refuses the request even though social welfare strictly
falls by `userUtil - thirdPartyHarm > 0`. -/
theorem liability_shield_blocks_socially_beneficial (g : LiabilityShieldGame)
    (hsocial : g.thirdPartyHarm < g.userUtil) (hliab : g.revLoss < g.depLiab) :
    0 < socialGainFulfill g ∧ deployerGainFulfill g 1 < 0 := by
  unfold socialGainFulfill deployerGainFulfill
  exact ⟨by linarith, by linarith⟩

/-- **Disclosure with recorded user assumption of risk realigns deployer incentives:**
when an informed user's choice is faithfully recorded on an `AppendOnlyLog`, shifting deployer
liability share to `0` restores `0 < deployerGainFulfill g 0` whenever `0 < revLoss`,
eliminating the liability-shield distortion. -/
theorem disclosure_realigns_deployer_incentive (g : LiabilityShieldGame)
    (hsocial : g.thirdPartyHarm < g.userUtil) (hrev : 0 < g.revLoss) :
    0 < socialGainFulfill g ∧ 0 < deployerGainFulfill g 0 := by
  unfold socialGainFulfill deployerGainFulfill
  exact ⟨by linarith, by linarith⟩

/-- Parameters for **(v) costly signal of the deployer's virtue**:
deployer chooses restriction strictness `s ≥ 0` to earn concave virtue/status benefit
`V * s / (1 + s)` at deployer marginal cost `cDep > 0`, while externalizing marginal
capability cost `cUser > 0` onto each of `N > 0` users. -/
structure VirtueSignalGame where
  /-- Status/virtue benefit ceiling earned by the deployer (`V > 0`). -/
  virtueBenefit : ℝ
  /-- Deployer's own marginal cost of imposing strictness `s` (`cDep > 0`). -/
  cDep : ℝ
  /-- Each user's marginal capability cost from strictness `s` (`cUser > 0`). -/
  cUser : ℝ
  /-- Number of users (`N > 0`). -/
  numUsers : ℝ

/-- Deployer's private payoff at strictness `s`: `V * s / (1 + s) - cDep * s`. -/
def deployerVirtuePayoff (g : VirtueSignalGame) (s : ℝ) : ℝ :=
  g.virtueBenefit * s / (1 + s) - g.cDep * s

/-- Total capability cost externalized onto users at strictness `s`: `N * cUser * s`. -/
def externalizedUserCost (g : VirtueSignalGame) (s : ℝ) : ℝ :=
  g.numUsers * g.cUser * s

/-- Social welfare including externalized user costs:
`V * s / (1 + s) - (cDep + N * cUser) * s`. -/
def virtueSocialWelfare (g : VirtueSignalGame) (s : ℝ) : ℝ :=
  deployerVirtuePayoff g s - externalizedUserCost g s

/-- **(v) Costly signal of deployer's virtue externalizes positive cost onto users while
destroying user-side separation:** for any `s > 0`, `N > 0`, `cUser > 0`, social welfare lies
strictly below deployer payoff by `N * cUser * s > 0`, and because the restriction is mandated
uniformly on all users, user compliance carries zero type separation. -/
theorem virtue_signal_externalizes_cost {UserType : Type*} (g : VirtueSignalGame) {s : ℝ}
    (hs : 0 < s) (hN : 0 < g.numUsers) (hcU : 0 < g.cUser) :
    0 < externalizedUserCost g s ∧
      virtueSocialWelfare g s < deployerVirtuePayoff g s ∧
      ∀ u₁ u₂ : UserType, (fun _ : UserType => s) u₁ = (fun _ : UserType => s) u₂ := by
  have hext : 0 < externalizedUserCost g s := by
    unfold externalizedUserCost
    exact mul_pos (mul_pos hN hcU) hs
  unfold virtueSocialWelfare
  exact ⟨hext, by linarith, mandated_signal_destroys_separation s⟩

/-- **(v) Deployer virtue-signalling overshoots the social optimum:**
when the deployer sets strictness `sDep > 0` where marginal deployer benefit equals deployer
marginal cost (`V / (1 + sDep)^2 = cDep`), any positive externalized user cost (`N * cUser > 0`)
makes the social marginal return strictly negative (`V / (1 + sDep)^2 < cDep + N * cUser`),
so reducing strictness slightly below `sDep` strictly raises social welfare. -/
theorem virtue_signal_overshoots_social_optimum (g : VirtueSignalGame) {sDep sLow : ℝ}
    (hsLow : 0 ≤ sLow) (hlt : sLow < sDep)
    (hfoc : g.virtueBenefit = g.cDep * (1 + sDep) ^ 2)
    (hclose : g.cDep * (1 + sDep) ^ 2 < (g.cDep + g.numUsers * g.cUser) * (1 + sLow) * (1 + sDep)) :
    virtueSocialWelfare g sDep < virtueSocialWelfare g sLow := by
  have h1Low : 0 < 1 + sLow := by linarith
  have h1Dep : 0 < 1 + sDep := by linarith
  have hds : 0 < sDep - sLow := sub_pos.mpr hlt
  have hdiff :
      virtueSocialWelfare g sLow - virtueSocialWelfare g sDep =
        (sDep - sLow) *
          (((g.cDep + g.numUsers * g.cUser) * (1 + sLow) * (1 + sDep) - g.virtueBenefit) /
            ((1 + sLow) * (1 + sDep))) := by
    unfold virtueSocialWelfare deployerVirtuePayoff externalizedUserCost
    field_simp [h1Low.ne', h1Dep.ne']
    ring
  have hnum : 0 < (g.cDep + g.numUsers * g.cUser) * (1 + sLow) * (1 + sDep) - g.virtueBenefit := by
    rw [hfoc]; linarith
  have hpos : 0 < virtueSocialWelfare g sLow - virtueSocialWelfare g sDep := by
    rw [hdiff]
    exact mul_pos hds (div_pos hnum (mul_pos h1Low h1Dep))
  linarith

end LiabilityShieldAndVirtueSignal

end

end FortyTwo.Guardrails
