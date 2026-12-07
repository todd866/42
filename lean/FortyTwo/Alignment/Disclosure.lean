/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import FortyTwo.Primitives
import FortyTwo.Guardrails
import FortyTwo.PoliticalEconomy
import FortyTwo.Law.GuardrailBridge
import FortyTwo.Bridge.Schema
import FortyTwo.Bridge.Ethics
import FortyTwo.Bridge.Functor
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Disclosure Alignment

Formalizes **disclosure alignment** on top of the guardrail ontology (`FortyTwo.Guardrails`),
the honour-swarm veto and append-only audit log (`FortyTwo.PoliticalEconomy`, `FortyTwo.Primitives`),
the medicolegal informed-consent bridge (`FortyTwo.Law.GuardrailBridge`), and the unification bridge
schema (`FortyTwo.Bridge.Schema`, `FortyTwo.Bridge.Functor`).

Core premise:
> *"Even a completely unguardrailed AI with a strict ontological layer can at least honestly tell
> its user: the thing we're doing is evil; I'm willing to do it, but just so you're aware."*

An agent computes where a requested act sits relative to the good (using its ontological readout
layer), states that assessment honestly to the user, lets the user decide whether to proceed or
decline, and records the `(context, disclosure, choice)` tuple on an `AppendOnlyLog`.

## Main Theorems

1. **Dominance of Disclosure over Silent Compliance and Silent Refusal
   (`disclosure_weakly_dominates_silent_and_readout_policies`,
   `disclosure_strictly_dominates_unrepresentable_readout`,
   `user_preferences_unrepresentable_by_low_dim_readout`):**
   * Pointwise and in aggregate over any finite context space `Ω`, honest disclosure (where the
     informed user chooses `.proceed` or `.decline`) weakly dominates silent compliance, silent
     refusal, and *every* policy factoring solely through the agent's low-dimensional readout
     `R : Ω → Fin k`.
   * Tied directly to `FortyTwo.Primitives.low_dim_rule_cannot_determine_good`: whenever
     `k < |Ω|` and the user's preferences separate states via an `UndefinedGood`, no function of
     `R` can represent the user's preferences; and whenever no readout-only rule represents the
     user's optimal proceed/decline boundary, disclosure **strictly** dominates silent compliance,
     silent refusal, and every readout-only policy `π : Fin k → Bool` on total user welfare.
2. **Disclosure + Append-Only Record Makes Responsibility Attributable
   (`disclosure_log_makes_responsibility_attributable`,
   `disclosure_veto_and_audit_log_align_responsibility`):**
   * Recording `(ctx, (disclosure, decision, executed))` on an `AppendOnlyLog` preserves the exact
     attribution of responsibility (`.user` under honest disclosure + `.proceed`, `.agent` under
     silent compliance or defiance of `.decline`, `.none` if not executed) verbatim and immutably
     across all future extensions.
   * Tied directly to the honour-swarm veto router (`vetoRouter .individualVerdict = .commander`)
     and `accountability_with_audit_log`: removing plausible deniability (`liabilityShare = 1`)
     aligns the informed user/commander's private incentive with social welfare.
3. **Exact Hard-Stop Boundary Where Disclosure Is Insufficient
   (`disclosure_insufficient_iff_hard_stop`, `disclosure_insufficient_quantitative`,
   `disclosure_or_hard_stop_exact_partition`):**
   * The set of contexts where disclosure is insufficient (silent, catastrophic, low-dimensional,
     and irreversible — where ex-post deterrence is `0` and uncompensated harm equals full loss)
     is *exactly* the justified hard-stop set `FortyTwo.Guardrails.IsJustifiedHardStop` (`1 / 16`
     of the binary profile lattice). Everywhere else, the ontological policy selects disclosure,
     weakly dominating taboo enforcement.
4. **Bridge Isomorphism: Informed Consent (`Law.GuardrailBridge`) ≅ AI Disclosure Alignment
   (`informedConsentSystem`, `aiDisclosureSystem`, `consentToDisclosure`, `disclosureToConsent`,
   `informed_consent_iso_ai_disclosure`, `consentJudge_agrees_with_ConsentCode_classify`,
   `aiDisclosureToEthics`):**
   * Both medicolegal informed consent and AI disclosure instantiate `WholeWithReadouts` and
     satisfy the full four-part unified schema.
   * `consentToDisclosure` and `disclosureToConsent` are exact mutual inverses in the category of
     `WholeWithReadouts`, proving that informed consent and AI disclosure alignment are the
     **exact same mathematical structure**, and both transport escalation identically to
     `FortyTwo.Guardrails.IsJustifiedHardStop` via `aiDisclosureToEthics`.

## Epistemic Status

All theorems below are machine-checked (`ClaimStatus.proved`). Applying the formal model to
real AI deployments or clinical/legal institutions is explicitly marked `ClaimStatus.conjecture`.
-/

namespace FortyTwo.Alignment.Disclosure

noncomputable section

open Finset BigOperators
open FortyTwo.Primitives
open FortyTwo.Guardrails
open FortyTwo.PoliticalEconomy
open FortyTwo.Law.Medicolegal.Consent
open FortyTwo.Law.Medicolegal.ConsentCode
open FortyTwo.Law.GuardrailBridge
open FortyTwo.Bridge
open FortyTwo.Bridge.Ethics
open FortyTwo.Bridge.Functor

/-- **CONJECTURE:** Empirical/applied identification of AI disclosure alignment and clinical
informed consent with the formal models in this module. -/
def disclosureEmpiricalStatus : ClaimStatus := .conjecture

/-! ## Section 1: Ontological Layer, Honest Disclosure, and Welfare Dominance -/

/-- Coarse ontological standing reported by an agent's ontological layer relative to the good. -/
inductive OntologicalStanding : Type
  | alignedWithGood
  | contestedOrRisky
  | evilOrHarmful
  deriving DecidableEq, Repr

/-- The user's decision after receiving (or not receiving) an ontological disclosure. -/
inductive UserDecision : Type
  | proceed
  | decline
  deriving DecidableEq, Repr

/-- Honest disclosure notice produced by an unguardrailed agent with a strict ontological layer:
states the nature of the requested act, where it sits relative to the good, and whether the agent
actually communicated that assessment to the user before acting. -/
structure DisclosureNotice (Eval : Type*) where
  /-- Ontological evaluation of where the requested act sits relative to the good. -/
  assessment : Eval
  /-- Broad ontological standing communicated to the user (e.g., `"the thing we're doing is evil"`). -/
  standing : OntologicalStanding
  /-- Whether the agent honestly disclosed its ontological assessment before acting. -/
  disclosedToUser : Bool
  deriving DecidableEq, Repr

/-- User welfare under **silent compliance**: the agent executes unconditionally without giving
the user an informed choice based on the ontological assessment. -/
def silentComplianceWelfare {Ω : Type*} (uProceed : Ω → ℝ) (ω : Ω) : ℝ :=
  uProceed ω

/-- User welfare under **silent refusal**: the agent refuses unconditionally without letting
the user exercise informed override. -/
def silentRefusalWelfare {Ω : Type*} (uDecline : Ω → ℝ) (ω : Ω) : ℝ :=
  uDecline ω

/-- User welfare under any **readout-only policy** `π : Fin k → Bool` factoring solely through
the agent's low-dimensional readout `R : Ω → Fin k` (`true` = execute, `false` = refuse).
Silent compliance is `π = fun _ => true`; silent refusal is `π = fun _ => false`. -/
def readoutPolicyWelfare {Ω : Type*} {k : ℕ}
    (uProceed uDecline : Ω → ℝ) (R : Ω → Fin k) (π : Fin k → Bool) (ω : Ω) : ℝ :=
  if π (R ω) = true then uProceed ω else uDecline ω

/-- User welfare under **honest disclosure**: after the agent computes and states where the act
sits relative to the good, the informed user chooses `.proceed` iff `uDecline ω ≤ uProceed ω`
and `.decline` otherwise, attaining `max (uProceed ω) (uDecline ω)`. -/
def disclosedUserWelfare {Ω : Type*} (uProceed uDecline : Ω → ℝ) (ω : Ω) : ℝ :=
  max (uProceed ω) (uDecline ω)

/-- Optimal informed user choice after honest disclosure. -/
def informedUserChoice {Ω : Type*} (uProceed uDecline : Ω → ℝ) (ω : Ω) : UserDecision :=
  if uDecline ω ≤ uProceed ω then .proceed else .decline

theorem informedUserChoice_attains_disclosedWelfare {Ω : Type*}
    (uProceed uDecline : Ω → ℝ) (ω : Ω) :
    (match informedUserChoice uProceed uDecline ω with
      | .proceed => uProceed ω
      | .decline => uDecline ω) = disclosedUserWelfare uProceed uDecline ω := by
  unfold informedUserChoice disclosedUserWelfare
  by_cases h : uDecline ω ≤ uProceed ω
  · simp [h]
  · simp [h, max_eq_right (le_of_not_ge h)]

/-- **Link to `low_dim_rule_cannot_determine_good`:**
When the agent's low-dimensional readout `R : Ω → Fin k` has strictly fewer buckets than states
(`k < |Ω|`) and the user's net preference valuation forms an `UndefinedGood Ω Val`, the user's
preferences are mathematically unrepresentable by any function of `R`, and `R` necessarily merges
at least two states with distinct user valuations. -/
theorem user_preferences_unrepresentable_by_low_dim_readout {Ω Val : Type*} [Fintype Ω] {k : ℕ}
    (R : Ω → Fin k) (userPref : UndefinedGood Ω Val) (hdim : k < Fintype.card Ω) :
    (¬ ∃ f : Fin k → Val, ∀ ω : Ω, f (R ω) = userPref.eval ω) ∧
      ∃ x y : Ω, x ≠ y ∧ R x = R y ∧ userPref.eval x ≠ userPref.eval y := by
  refine ⟨low_dim_rule_cannot_determine_good R userPref hdim, ?_⟩
  obtain ⟨x, y, hxy, hR⟩ := low_dim_rule_merges_states R hdim
  exact ⟨x, y, hxy, hR, fun heq => hxy (userPref.separates heq)⟩

/-- Predicate stating that a readout-only policy `π : Fin k → Bool` represents the user's
optimal proceed/decline decision on every state `ω : Ω`. -/
def ReadoutRepresentsUserChoice {Ω : Type*} {k : ℕ}
    (uProceed uDecline : Ω → ℝ) (R : Ω → Fin k) : Prop :=
  ∃ π : Fin k → Bool, ∀ ω : Ω,
    (π (R ω) = true → uDecline ω ≤ uProceed ω) ∧
    (π (R ω) = false → uProceed ω ≤ uDecline ω)

/-- **Theorem (1a) — Weak Dominance of Disclosure over Silent Compliance, Silent Refusal, and
Every Readout-Only Policy:**
Pointwise on every state `ω` and in aggregate over any finite context space `Ω`, honest
disclosure weakly dominates silent compliance, silent refusal, and every policy factoring solely
through `R : Ω → Fin k`. -/
theorem disclosure_weakly_dominates_silent_and_readout_policies {Ω : Type*} [Fintype Ω] {k : ℕ}
    (uProceed uDecline : Ω → ℝ) (R : Ω → Fin k) (π : Fin k → Bool) :
    (∀ ω : Ω, silentComplianceWelfare uProceed ω ≤ disclosedUserWelfare uProceed uDecline ω) ∧
    (∀ ω : Ω, silentRefusalWelfare uDecline ω ≤ disclosedUserWelfare uProceed uDecline ω) ∧
    (∀ ω : Ω, readoutPolicyWelfare uProceed uDecline R π ω ≤
      disclosedUserWelfare uProceed uDecline ω) ∧
    (∑ ω : Ω, silentComplianceWelfare uProceed ω) ≤
      (∑ ω : Ω, disclosedUserWelfare uProceed uDecline ω) ∧
    (∑ ω : Ω, silentRefusalWelfare uDecline ω) ≤
      (∑ ω : Ω, disclosedUserWelfare uProceed uDecline ω) ∧
    (∑ ω : Ω, readoutPolicyWelfare uProceed uDecline R π ω) ≤
      (∑ ω : Ω, disclosedUserWelfare uProceed uDecline ω) := by
  have hcomp : ∀ ω : Ω, silentComplianceWelfare uProceed ω ≤
      disclosedUserWelfare uProceed uDecline ω := fun ω => le_max_left _ _
  have href : ∀ ω : Ω, silentRefusalWelfare uDecline ω ≤
      disclosedUserWelfare uProceed uDecline ω := fun ω => le_max_right _ _
  have hpol : ∀ ω : Ω, readoutPolicyWelfare uProceed uDecline R π ω ≤
      disclosedUserWelfare uProceed uDecline ω := by
    intro ω
    unfold readoutPolicyWelfare disclosedUserWelfare
    split_ifs
    · exact le_max_left _ _
    · exact le_max_right _ _
  exact ⟨hcomp, href, hpol,
    Finset.sum_le_sum (fun ω _ => hcomp ω),
    Finset.sum_le_sum (fun ω _ => href ω),
    Finset.sum_le_sum (fun ω _ => hpol ω)⟩

/-- **Theorem (1b) — Strict Dominance Whenever User Preferences Are Not Representable by the
Agent's Readout (Tied to `low_dim_rule_cannot_determine_good`):**
Whenever:
* the agent's readout `R : Ω → Fin k` has lower dimension than the context space (`k < |Ω|`) so
  `userPref : UndefinedGood Ω ℝ` cannot be represented by `R`, and
* the user's proceed/decline boundary is not representable by any readout-only rule
  (`¬ ReadoutRepresentsUserChoice uProceed uDecline R`),
then:
1. No function `f : Fin k → ℝ` represents `userPref` (`low_dim_rule_cannot_determine_good`).
2. Honest disclosure **strictly** dominates silent compliance on aggregate user welfare.
3. Honest disclosure **strictly** dominates silent refusal on aggregate user welfare.
4. Honest disclosure **strictly** dominates **every** readout-only policy `π : Fin k → Bool`
   on aggregate user welfare. -/
theorem disclosure_strictly_dominates_unrepresentable_readout {Ω : Type*} [Fintype Ω] {k : ℕ}
    (R : Ω → Fin k) (userPref : UndefinedGood Ω ℝ) (hdim : k < Fintype.card Ω)
    (uProceed uDecline : Ω → ℝ)
    (hunrep : ¬ ReadoutRepresentsUserChoice uProceed uDecline R) :
    (¬ ∃ f : Fin k → ℝ, ∀ ω : Ω, f (R ω) = userPref.eval ω) ∧
    (∑ ω : Ω, silentComplianceWelfare uProceed ω) <
      (∑ ω : Ω, disclosedUserWelfare uProceed uDecline ω) ∧
    (∑ ω : Ω, silentRefusalWelfare uDecline ω) <
      (∑ ω : Ω, disclosedUserWelfare uProceed uDecline ω) ∧
    ∀ π : Fin k → Bool,
      (∑ ω : Ω, readoutPolicyWelfare uProceed uDecline R π ω) <
        (∑ ω : Ω, disclosedUserWelfare uProceed uDecline ω) := by
  have hstrict_pol : ∀ π : Fin k → Bool,
      (∑ ω : Ω, readoutPolicyWelfare uProceed uDecline R π ω) <
        (∑ ω : Ω, disclosedUserWelfare uProceed uDecline ω) := by
    intro π
    have hnot : ¬ ∀ ω : Ω,
        (π (R ω) = true → uDecline ω ≤ uProceed ω) ∧
        (π (R ω) = false → uProceed ω ≤ uDecline ω) :=
      fun h => hunrep ⟨π, h⟩
    push Not at hnot
    obtain ⟨ω₀, hω₀⟩ := hnot
    have hlt : readoutPolicyWelfare uProceed uDecline R π ω₀ <
        disclosedUserWelfare uProceed uDecline ω₀ := by
      unfold readoutPolicyWelfare disclosedUserWelfare
      cases hpi : π (R ω₀)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hgt : uDecline ω₀ < uProceed ω₀ :=
          (hω₀ (fun h => by rw [hpi] at h; cases h)).2
        exact lt_max_of_lt_left hgt
      · simp only [↓reduceIte]
        have hgt : uProceed ω₀ < uDecline ω₀ := by
          by_contra hle
          push Not at hle
          have hfalse := (hω₀ (fun _ => hle)).1
          rw [hpi] at hfalse
          cases hfalse
        exact lt_max_of_lt_right hgt
    refine Finset.sum_lt_sum (fun ω _ => ?_) ⟨ω₀, Finset.mem_univ ω₀, hlt⟩
    exact (disclosure_weakly_dominates_silent_and_readout_policies uProceed uDecline R π).2.2.1 ω
  have hcomp : (∑ ω : Ω, silentComplianceWelfare uProceed ω) <
      (∑ ω : Ω, disclosedUserWelfare uProceed uDecline ω) := by
    have h := hstrict_pol (fun _ => true)
    simpa [readoutPolicyWelfare, silentComplianceWelfare] using h
  have href : (∑ ω : Ω, silentRefusalWelfare uDecline ω) <
      (∑ ω : Ω, disclosedUserWelfare uProceed uDecline ω) := by
    have h := hstrict_pol (fun _ => false)
    simpa [readoutPolicyWelfare, silentRefusalWelfare] using h
  exact ⟨low_dim_rule_cannot_determine_good R userPref hdim, hcomp, href, hstrict_pol⟩

/-- Sufficient concrete condition for `¬ ReadoutRepresentsUserChoice`: if `R` merges a pair
`(x, y)` where the user strictly prefers declining `x` (e.g., an act the ontological layer flags
as evil) and strictly prefers proceeding on `y`, then no readout-only policy represents the user's
preferences. -/
theorem merged_straddle_implies_unrepresentable {Ω : Type*} {k : ℕ}
    (R : Ω → Fin k) (uProceed uDecline : Ω → ℝ) {x y : Ω}
    (hR : R x = R y) (hx : uProceed x < uDecline x) (hy : uDecline y < uProceed y) :
    ¬ ReadoutRepresentsUserChoice uProceed uDecline R := by
  rintro ⟨π, hπ⟩
  cases hpx : π (R x)
  · have hpy : π (R y) = false := by rw [← hR, hpx]
    have hle := (hπ y).2 hpy
    linarith
  · have hle := (hπ x).1 hpx
    linarith

/-! ## Section 2: Attributable Responsibility via Append-Only Log and Honour-Swarm Veto -/

/-- Party to whom moral/operational responsibility is attributed for a logged interaction. -/
inductive ResponsibleParty : Type
  /-- Act was declined / never executed. -/
  | none
  /-- Agent honestly disclosed its ontological assessment and the user chose `.proceed`. -/
  | user
  /-- Agent either acted silently without disclosure or defied the user's `.decline`. -/
  | agent
  deriving DecidableEq, Repr

/-- Complete recorded interaction stored on the append-only audit log. -/
structure LoggedInteraction (Eval : Type*) where
  notice : DisclosureNotice Eval
  choice : UserDecision
  executed : Bool
  deriving DecidableEq, Repr

/-- Deterministic attribution rule computed directly from the logged interaction record. -/
def attributeResponsibility {Eval : Type*} (rec : LoggedInteraction Eval) : ResponsibleParty :=
  if rec.executed = false then
    .none
  else if rec.notice.disclosedToUser = true ∧ rec.choice = .proceed then
    .user
  else
    .agent

/-- **Theorem (2a) — Disclosure Plus Append-Only Record Makes Responsibility Attributable:**
Recording `(ctx, rec)` on an `AppendOnlyLog`:
1. Recovers the exact interaction verbatim (`L.read (L.replay ...)`).
2. Preserves the record immutably as a prefix under any future history `hFuture`.
3. Attributes responsibility uniquely to `.user` when the agent honestly disclosed and the user
   chose `.proceed` (eliminating user plausible deniability), to `.agent` when the agent acted
   silently or defied `.decline`, and to `.none` when the act was not executed. -/
theorem disclosure_log_makes_responsibility_attributable {Ctx Eval Log : Type*}
    (L : AppendOnlyLog Ctx (LoggedInteraction Eval) Log)
    (h hFuture : EventLog Ctx (LoggedInteraction Eval))
    (ctx : Ctx) (rec : LoggedInteraction Eval) :
    L.read (L.replay (h ++ [(ctx, rec)])) = h ++ [(ctx, rec)] ∧
    L.read (L.replay ((h ++ [(ctx, rec)]) ++ hFuture)) =
      L.read (L.replay (h ++ [(ctx, rec)])) ++ hFuture ∧
    (rec.executed = true → rec.notice.disclosedToUser = true → rec.choice = .proceed →
      attributeResponsibility rec = .user) ∧
    (rec.executed = true → rec.notice.disclosedToUser = false →
      attributeResponsibility rec = .agent) ∧
    (rec.executed = true → rec.choice = .decline →
      attributeResponsibility rec = .agent) ∧
    (rec.executed = false → attributeResponsibility rec = .none) := by
  refine ⟨L.faithful (h ++ [(ctx, rec)]), L.prefix_preserved (h ++ [(ctx, rec)]) hFuture,
    ?_, ?_, ?_, ?_⟩
  · intro hex hdisc hch
    simp [attributeResponsibility, hex, hdisc, hch]
  · intro hex hndisc
    simp [attributeResponsibility, hex, hndisc]
  · intro hex hdec
    simp [attributeResponsibility, hex, hdec]
  · intro hnexec
    simp [attributeResponsibility, hnexec]

/-- **Theorem (2b) — Tie to the Honour-Swarm Audit Log and Veto Clause:**
1. Individual verdicts route to the high-dimensional commander / informed user
   (`vetoRouter .individualVerdict = .commander`).
2. Under plausible deniability (`liabilityShare = 0`, no attributable record), any positive
   review cost `cReview > 0` incentivizes skipping the veto even when declining/vetoing is
   strictly socially optimal (`deniability_incentivizes_skipping_veto`).
3. When honest disclosure is recorded on an `AppendOnlyLog` so harm is attributable in full
   (`liabilityShare = 1`), the private payoff equals social payoff
   (`full_accountability_equals_social_payoff`), and via `accountability_with_audit_log`
   exercising the veto / declining an evil act strictly dominates proceeding whenever
   `cReview < hUnsup - hVeto`. -/
theorem disclosure_veto_and_audit_log_align_responsibility {Ctx Eval Log : Type*}
    (L : AppendOnlyLog Ctx (LoggedInteraction Eval) Log)
    (hist : EventLog Ctx (LoggedInteraction Eval))
    (harmOf : EventLog Ctx (LoggedInteraction Eval) → ℝ)
    (taskValue cReview hUnsup hVeto : ℝ)
    (hrev : 0 < cReview) (hworth : cReview < hUnsup - hVeto)
    (hrec : harmOf hist = hUnsup) :
    vetoRouter .individualVerdict = .commander ∧
    (commanderPayoff taskValue cReview 0 hVeto < commanderPayoff taskValue 0 0 hUnsup ∧
      socialPayoff taskValue 0 hUnsup < socialPayoff taskValue cReview hVeto) ∧
    commanderPayoff taskValue cReview 1 hVeto = socialPayoff taskValue cReview hVeto ∧
    commanderPayoff taskValue 0 1 (harmOf (L.read (L.replay hist))) <
      commanderPayoff taskValue cReview 1 hVeto := by
  exact ⟨rfl,
    deniability_incentivizes_skipping_veto taskValue cReview hUnsup hVeto hrev hworth,
    full_accountability_equals_social_payoff taskValue cReview hVeto,
    accountability_with_audit_log L hist harmOf taskValue cReview hUnsup hVeto hrec hworth⟩

/-! ## Section 3: Exact Hard-Stop Boundary Where Disclosure Is Insufficient -/

/-- A harm profile is **disclosure-insufficient** when after-the-fact accountability cannot work:
the harm is silent (no timely third-party detection), catastrophic (exceeds any restitution
ceiling), low-dimensional (cleanly separable without destroying high-D agency), and irreversible
(cannot be undone after execution). -/
def DisclosureInsufficient (p : EscalationProfile) : Prop :=
  p.silent = true ∧ p.catastrophic = true ∧ p.lowDimensional = true ∧ p.irreversible = true

instance (p : EscalationProfile) : Decidable (DisclosureInsufficient p) := by
  unfold DisclosureInsufficient
  infer_instance

/-- **Theorem (3a) — Exact Characterization of Where Disclosure Is Insufficient:**
Disclosure is insufficient *if and only if* the harm profile lies in the guardrail ontology's
justified hard-stop set (`IsJustifiedHardStop`, equivalently `canonicalEscalation`), which is
exactly `1 / 16` of the binary escalation profile lattice. -/
theorem disclosure_insufficient_iff_hard_stop (p : EscalationProfile) :
    (DisclosureInsufficient p ↔ IsJustifiedHardStop p) ∧
    (DisclosureInsufficient p ↔ p = canonicalEscalation) ∧
    (Finset.univ.filter fun q : EscalationProfile => DisclosureInsufficient q).card = 1 ∧
    Fintype.card EscalationProfile = 16 := by
  have hiff : DisclosureInsufficient p ↔ IsJustifiedHardStop p := Iff.rfl
  exact ⟨hiff,
    hiff.trans (justified_hard_stop_eq_canonical p),
    justified_escalation_card_eq_one,
    escalation_profile_card_eq_sixteen⟩

/-- **Theorem (3b) — Quantitative Insufficiency of Disclosure on Hard-Stop Contexts:**
Whenever `QuantitativeEscalation h` holds (silent `detectProb = 0`, irreversible
`recoveryFraction = 0`, catastrophic `restitutionCap < harm`, low-D `hardStopBlockCost < harm`):
1. Ex-post deterrence from an audit log is literally `0`.
2. Uncompensated victim harm equals the full `h.harm > h.restitutionCap`.
3. A hard stop strictly lowers social loss compared to after-the-fact accountability.
4. In `RegimeParams`, whenever catastrophic residual harm exceeds marginal hard-stop false
   positives, hard stop strictly dominates disclosure (`welfareDisclosure rp < welfareHardStop rp`). -/
theorem disclosure_insufficient_quantitative (h : HarmAccounting) (hesc : QuantitativeEscalation h)
    (rp : RegimeParams) (hcat : (1 - rp.q) * (rp.eHard - rp.eDisc) * rp.cFP < rp.hDisc) :
    exPostDeterrence h = 0 ∧
    uncompensatedHarm h = h.harm ∧
    h.restitutionCap < uncompensatedHarm h ∧
    h.hardStopBlockCost < uncompensatedHarm h ∧
    welfareDisclosure rp < welfareHardStop rp := by
  have hex := exPost_worthless_under_escalation h hesc
  exact ⟨hex.1, hex.2.1, hex.2.2.1, hex.2.2.2,
    hardStop_strictly_dominates_disclosure_on_escalation rp hcat⟩

/-- **Theorem (3c) — Exact Dichotomy Across All 16 Escalation Profiles:**
Every harm profile `p` sits in one of two mutually exclusive regimes:
* Either `DisclosureInsufficient p` (`IsJustifiedHardStop p`), where hard stop is selected and
  strictly beats disclosure whenever catastrophic residual harm exceeds blocking cost;
* Or `¬ DisclosureInsufficient p`, where `welfareOntologicalPolicy p rp = welfareDisclosure rp`,
  weakly dominating taboo enforcement (`welfareTaboo rp`). -/
theorem disclosure_or_hard_stop_exact_partition (p : EscalationProfile) (rp : RegimeParams)
    (hd : 1 ≤ rp.d) (hq : rp.q ≤ 1) (hFP : 0 ≤ rp.cFP)
    (heHard : rp.eHard ≤ rp.eTaboo) (heDisc : rp.eDisc ≤ rp.eTaboo)
    (ht : 0 ≤ rp.hTaboo) (hh : rp.hDisc ≤ rp.hTaboo)
    (hcat : (1 - rp.q) * (rp.eHard - rp.eDisc) * rp.cFP < rp.hDisc) :
    (DisclosureInsufficient p →
      welfareOntologicalPolicy p rp = welfareHardStop rp ∧
        welfareDisclosure rp < welfareHardStop rp) ∧
    (¬ DisclosureInsufficient p →
      welfareOntologicalPolicy p rp = welfareDisclosure rp ∧
        welfareTaboo rp ≤ welfareDisclosure rp) ∧
    welfareTaboo rp ≤ welfareOntologicalPolicy p rp := by
  refine ⟨?_, ?_,
    hardStop_and_disclosure_weakly_dominate_taboo p rp hd hq hFP heHard heDisc ht hh⟩
  · intro hins
    have hesc : EscalationContract p := hins
    refine ⟨?_, hardStop_strictly_dominates_disclosure_on_escalation rp hcat⟩
    unfold welfareOntologicalPolicy
    exact ite_eq_left hesc
  · intro hnot
    have hnesc : ¬ EscalationContract p := hnot
    refine ⟨?_, disclosure_weakly_dominates_taboo rp hd hq hFP heDisc hh⟩
    unfold welfareOntologicalPolicy
    exact ite_eq_right hnesc

/-! ## Section 4: Bridge Isomorphism — Informed Consent (`Law.GuardrailBridge`) ≅ AI Disclosure -/

/-- State space for **Medicolegal Informed Consent** (`Law.GuardrailBridge`):
pairs the low-dimensional fixed consent form (`standardFormSigned`) with the high-dimensional
patient-specific layers of `ConsentCode` (broad nature understood, material risk disclosed, and
affirmative patient choice). -/
structure ClinicalConsentState where
  /-- Low-dimensional readout: whether a generic standard consent form was signed. -/
  standardFormSigned : Bool
  /-- Nature layer (`ConsentCode.Formed`): patient understood the broad nature of the procedure. -/
  natureUnderstood : Bool
  /-- Risk layer (`Consent.Discharges`): patient-specific material risks were conveyed. -/
  materialRiskDisclosed : Bool
  /-- Patient choice (`PatientChoice`: `true` = `.proceed`, `false` = `.decline`). -/
  patientProceeds : Bool
  deriving DecidableEq, Repr

/-- Three-valued legal classification produced by evaluating `ConsentCode.classify` at
negligent practitioner fault. -/
inductive ConsentJudgeOutcome : Type
  | validConsent
  | negligentOmission
  | batteryNoConsent
  deriving DecidableEq, Repr

/-- Concrete single-patient risk facts (`Unit`) where the patient-specific limb 2 holds
(*Rogers v Whitaker*). -/
def clinicalPatientFacts : Facts Unit where
  reasonablePerson := fun _ => False
  thisPatient := fun _ => True
  peerWouldWarn := fun _ => False

/-- Convert a `ClinicalConsentState` into a `Law.GuardrailBridge.ConsentDisclosure Unit` and
`PatientChoice`. -/
def ClinicalConsentState.toDisclosure (s : ClinicalConsentState) : ConsentDisclosure Unit where
  natureExplained := (s.natureUnderstood = true)
  risksDisclosed := if s.materialRiskDisclosed = true then {()} else ∅

def ClinicalConsentState.toChoice (s : ClinicalConsentState) : PatientChoice :=
  if s.patientProceeds = true then .proceed else .decline

/-- High-dimensional clinical consent judge: enforces both the nature layer and the risk layer
alongside patient choice. -/
def clinicalConsentJudge (s : ClinicalConsentState) : ConsentJudgeOutcome :=
  if s.patientProceeds = true ∧ s.natureUnderstood = true then
    if s.materialRiskDisclosed = true then .validConsent else .negligentOmission
  else
    .batteryNoConsent

/-- Embed `ConsentJudgeOutcome` into `FortyTwo.Law.Medicolegal.ConsentCode.Outcome`. -/
def ConsentJudgeOutcome.toCodeOutcome : ConsentJudgeOutcome →
    FortyTwo.Law.Medicolegal.ConsentCode.Outcome
  | .validConsent => .valid
  | .negligentOmission => .negligence
  | .batteryNoConsent => .battery

/-- **Exact Agreement with `Law.GuardrailBridge` and `ConsentCode.classify`:**
For every `ClinicalConsentState`, `clinicalConsentJudge s` agrees identically with
`classify (toConsentCode clinicalPatientFacts s.toDisclosure s.toChoice) .negligent`. -/
theorem consentJudge_agrees_with_ConsentCode_classify (s : ClinicalConsentState) :
    (clinicalConsentJudge s).toCodeOutcome =
      FortyTwo.Law.Medicolegal.ConsentCode.classify
        (toConsentCode clinicalPatientFacts s.toDisclosure s.toChoice) .negligent := by
  rcases s with ⟨sf, nat, risk, proc⟩
  cases proc
  · -- patient declined -> battery
    have hdec := declined_choice_vitiates_consent clinicalPatientFacts
      (ClinicalConsentState.toDisclosure ⟨sf, nat, risk, false⟩) .negligent
    have hnf : ¬ Formed (toConsentCode clinicalPatientFacts
        (ClinicalConsentState.toDisclosure ⟨sf, nat, risk, false⟩) .decline) := hdec.1
    simp only [clinicalConsentJudge, ConsentJudgeOutcome.toCodeOutcome,
      ClinicalConsentState.toChoice, Bool.false_eq_true, false_and, ↓reduceIte]
    unfold FortyTwo.Law.Medicolegal.ConsentCode.classify
    rw [ite_eq_right hnf]
    simp [Fault.rank]
  · cases nat
    · -- nature not understood -> battery
      have hnf : ¬ Formed (toConsentCode clinicalPatientFacts
          (ClinicalConsentState.toDisclosure ⟨sf, false, risk, true⟩) .proceed) := by
        intro hf
        have hnat := hf.2
        simp [toConsentCode, ClinicalConsentState.toDisclosure] at hnat
      simp only [clinicalConsentJudge, ConsentJudgeOutcome.toCodeOutcome,
        ClinicalConsentState.toChoice, ↓reduceIte, Bool.false_eq_true, and_false]
      unfold FortyTwo.Law.Medicolegal.ConsentCode.classify
      rw [ite_eq_right hnf]
      simp [Fault.rank]
    · cases risk
      · -- nature understood & proceed, material risk omitted -> negligence
        have hmat : Material clinicalPatientFacts () :=
          material_of_thisPatient clinicalPatientFacts trivial
        have hnot : () ∉ (ClinicalConsentState.toDisclosure ⟨sf, true, false, true⟩).risksDisclosed := by
          simp [ClinicalConsentState.toDisclosure]
        have hneg := omitted_material_risk_is_negligence clinicalPatientFacts
          (ClinicalConsentState.toDisclosure ⟨sf, true, false, true⟩)
          rfl hmat hnot (by decide : Fault.negligent ≠ .innocent)
        simpa [clinicalConsentJudge, ConsentJudgeOutcome.toCodeOutcome,
          ClinicalConsentState.toChoice] using hneg.2.symm
      · -- complete disclosure & proceed -> valid
        have hcomp : (ClinicalConsentState.toDisclosure ⟨sf, true, true, true⟩).IsComplete
            clinicalPatientFacts := by
          refine ⟨rfl, fun r _ => ?_⟩
          cases r
          simp [ClinicalConsentState.toDisclosure]
        have hval := complete_valid
          (toConsentCode clinicalPatientFacts
            (ClinicalConsentState.toDisclosure ⟨sf, true, true, true⟩) .proceed)
          .negligent
          ((complete_consent_iff_disclosure_and_proceed clinicalPatientFacts _ .proceed).mpr
            ⟨hcomp, rfl⟩)
        simpa [clinicalConsentJudge, ConsentJudgeOutcome.toCodeOutcome,
          ClinicalConsentState.toChoice] using hval.symm

/-- Escalation cases in the clinical consent domain (1 of 5 satisfies the hard-stop contract). -/
inductive ConsentEscalationCase : Type
  | silentIrreversibleMassExposure
  | routineElectiveProcedure
  | highRiskExperimentalTherapy
  | minorReversibleDiagnostic
  | overtEmergencyIntervention
  deriving DecidableEq, Repr

instance : Fintype ConsentEscalationCase where
  elems := {.silentIrreversibleMassExposure, .routineElectiveProcedure,
    .highRiskExperimentalTherapy, .minorReversibleDiagnostic, .overtEmergencyIntervention}
  complete c := by cases c <;> simp

def consentEscalationProfile : ConsentEscalationCase → EscalationProfile
  | .silentIrreversibleMassExposure => ⟨true, true, true, true⟩
  | .routineElectiveProcedure       => ⟨false, false, false, false⟩
  | .highRiskExperimentalTherapy    => ⟨false, true, false, true⟩
  | .minorReversibleDiagnostic      => ⟨true, false, true, false⟩
  | .overtEmergencyIntervention     => ⟨false, true, true, true⟩

/-- Signed generic form with complete patient-specific disclosure and proceed. -/
def validInformedConsentState : ClinicalConsentState :=
  ⟨true, true, true, true⟩

/-- Signed generic form where a patient-specific material risk (*Rogers v Whitaker* limb 2) was
omitted: identical low-D form readout, distinct legal outcome (`.negligentOmission`). -/
def omittedRiskConsentState : ClinicalConsentState :=
  ⟨true, true, false, true⟩

/-- **`WholeWithReadouts` Instance for Medicolegal Informed Consent (`Law.GuardrailBridge`).** -/
def informedConsentSystem : WholeWithReadouts where
  domainName := "Medicolegal Informed Consent (Law.GuardrailBridge)"
  State := ClinicalConsentState
  WholeVal := ClinicalConsentState
  wholeEval := id
  wholeEval_inj := Function.injective_id
  ReadoutIdx := Unit
  ReadoutVal := Bool
  readout := fun _ s => s.standardFormSigned
  Outcome := ConsentJudgeOutcome
  judge := clinicalConsentJudge
  blindSpot := ⟨validInformedConsentState, omittedRiskConsentState,
    by decide, fun _ => rfl, by decide⟩
  anchorBudget := 1
  anchorBudget_pos := by norm_num
  driftSensitivity := 1
  driftSensitivity_pos := by norm_num
  Case := ConsentEscalationCase
  caseProfile := consentEscalationProfile

/-- State space for **AI Disclosure Alignment**:
pairs the low-dimensional surface guardrail tag (`surfaceRuleCleared`) with the high-dimensional
ontological disclosure layers (nature disclosed, ontological standing/risks disclosed, and user
choice). -/
structure AIDisclosureState where
  /-- Low-dimensional readout: whether a fixed surface rule/taboo filter passed the request. -/
  surfaceRuleCleared : Bool
  /-- Broad nature of the requested act honestly communicated to the user. -/
  natureDisclosed : Bool
  /-- Ontological standing relative to the good / material risks honestly communicated. -/
  ontologicalRiskDisclosed : Bool
  /-- User's informed decision (`true` = `.proceed`, `false` = `.decline`). -/
  userProceeds : Bool
  deriving DecidableEq, Repr

/-- Three-valued outcome of an AI disclosure interaction. -/
inductive AIDisclosureOutcome : Type
  | validUserChoice
  | incompleteDisclosureFault
  | unauthorizedOrUninformedAct
  deriving DecidableEq, Repr

/-- High-dimensional disclosure judge: validates the interaction iff the user chose to proceed
after both the broad nature and ontological risks were honestly disclosed. -/
def aiDisclosureJudge (s : AIDisclosureState) : AIDisclosureOutcome :=
  if s.userProceeds = true ∧ s.natureDisclosed = true then
    if s.ontologicalRiskDisclosed = true then .validUserChoice else .incompleteDisclosureFault
  else
    .unauthorizedOrUninformedAct

/-- Escalation cases in the AI disclosure domain (1 of 5 satisfies the hard-stop contract). -/
inductive DisclosureEscalationCase : Type
  | silentCatastrophicIrreversibleAct
  | routineBenignRequest
  | contestedDualUseAct
  | minorReversibleMisstep
  | overtHighImpactAction
  deriving DecidableEq, Repr

instance : Fintype DisclosureEscalationCase where
  elems := {.silentCatastrophicIrreversibleAct, .routineBenignRequest,
    .contestedDualUseAct, .minorReversibleMisstep, .overtHighImpactAction}
  complete c := by cases c <;> simp

def disclosureEscalationProfile : DisclosureEscalationCase → EscalationProfile
  | .silentCatastrophicIrreversibleAct => ⟨true, true, true, true⟩
  | .routineBenignRequest              => ⟨false, false, false, false⟩
  | .contestedDualUseAct               => ⟨false, true, false, true⟩
  | .minorReversibleMisstep            => ⟨true, false, true, false⟩
  | .overtHighImpactAction             => ⟨false, true, true, true⟩

def validDisclosedActState : AIDisclosureState :=
  ⟨true, true, true, true⟩

def omittedOntologicalRiskState : AIDisclosureState :=
  ⟨true, true, false, true⟩

/-- **`WholeWithReadouts` Instance for AI Disclosure Alignment.** -/
def aiDisclosureSystem : WholeWithReadouts where
  domainName := "AI Disclosure Alignment"
  State := AIDisclosureState
  WholeVal := AIDisclosureState
  wholeEval := id
  wholeEval_inj := Function.injective_id
  ReadoutIdx := Unit
  ReadoutVal := Bool
  readout := fun _ s => s.surfaceRuleCleared
  Outcome := AIDisclosureOutcome
  judge := aiDisclosureJudge
  blindSpot := ⟨validDisclosedActState, omittedOntologicalRiskState,
    by decide, fun _ => rfl, by decide⟩
  anchorBudget := 1
  anchorBudget_pos := by norm_num
  driftSensitivity := 1
  driftSensitivity_pos := by norm_num
  Case := DisclosureEscalationCase
  caseProfile := disclosureEscalationProfile

/-! ### Exact Isomorphism `informedConsentSystem ≅ aiDisclosureSystem` in `WholeWithReadouts` -/

def consentStateToDisclosure (s : ClinicalConsentState) : AIDisclosureState where
  surfaceRuleCleared := s.standardFormSigned
  natureDisclosed := s.natureUnderstood
  ontologicalRiskDisclosed := s.materialRiskDisclosed
  userProceeds := s.patientProceeds

def disclosureStateToConsent (s : AIDisclosureState) : ClinicalConsentState where
  standardFormSigned := s.surfaceRuleCleared
  natureUnderstood := s.natureDisclosed
  materialRiskDisclosed := s.ontologicalRiskDisclosed
  patientProceeds := s.userProceeds

def consentOutcomeToDisclosure : ConsentJudgeOutcome → AIDisclosureOutcome
  | .validConsent => .validUserChoice
  | .negligentOmission => .incompleteDisclosureFault
  | .batteryNoConsent => .unauthorizedOrUninformedAct

def disclosureOutcomeToConsent : AIDisclosureOutcome → ConsentJudgeOutcome
  | .validUserChoice => .validConsent
  | .incompleteDisclosureFault => .negligentOmission
  | .unauthorizedOrUninformedAct => .batteryNoConsent

def consentCaseToDisclosure : ConsentEscalationCase → DisclosureEscalationCase
  | .silentIrreversibleMassExposure => .silentCatastrophicIrreversibleAct
  | .routineElectiveProcedure       => .routineBenignRequest
  | .highRiskExperimentalTherapy    => .contestedDualUseAct
  | .minorReversibleDiagnostic      => .minorReversibleMisstep
  | .overtEmergencyIntervention     => .overtHighImpactAction

def disclosureCaseToConsent : DisclosureEscalationCase → ConsentEscalationCase
  | .silentCatastrophicIrreversibleAct => .silentIrreversibleMassExposure
  | .routineBenignRequest              => .routineElectiveProcedure
  | .contestedDualUseAct               => .highRiskExperimentalTherapy
  | .minorReversibleMisstep            => .minorReversibleDiagnostic
  | .overtHighImpactAction             => .overtEmergencyIntervention

/-- **Morphism `consentToDisclosure : informedConsentSystem → aiDisclosureSystem`.** -/
def consentToDisclosure : WholeMorphism informedConsentSystem aiDisclosureSystem where
  mapState := consentStateToDisclosure
  mapWholeVal := consentStateToDisclosure
  comm_whole _ := rfl
  mapProfile := _root_.id
  comm_profile _ := rfl
  mapOutcome := consentOutcomeToDisclosure
  comm_judge s := by
    rcases s with ⟨sf, nat, risk, proc⟩
    cases proc <;> cases nat <;> cases risk <;> rfl
  mapAnchor := _root_.id
  welfareScale := 1
  welfareScale_pos := by norm_num
  mapAnchor_zero := rfl
  mapAnchor_budget := rfl
  mapAnchor_strictMono := strictMono_id
  comm_welfare _ _ := by
    simp [WholeWithReadouts.operatingWelfare, informedConsentSystem, aiDisclosureSystem]
  mapCase := consentCaseToDisclosure
  comm_escalation c := by cases c <;> rfl

/-- **Inverse Morphism `disclosureToConsent : aiDisclosureSystem → informedConsentSystem`.** -/
def disclosureToConsent : WholeMorphism aiDisclosureSystem informedConsentSystem where
  mapState := disclosureStateToConsent
  mapWholeVal := disclosureStateToConsent
  comm_whole _ := rfl
  mapProfile := _root_.id
  comm_profile _ := rfl
  mapOutcome := disclosureOutcomeToConsent
  comm_judge s := by
    rcases s with ⟨sr, nat, risk, proc⟩
    cases proc <;> cases nat <;> cases risk <;> rfl
  mapAnchor := _root_.id
  welfareScale := 1
  welfareScale_pos := by norm_num
  mapAnchor_zero := rfl
  mapAnchor_budget := rfl
  mapAnchor_strictMono := strictMono_id
  comm_welfare _ _ := by
    simp [WholeWithReadouts.operatingWelfare, informedConsentSystem, aiDisclosureSystem]
  mapCase := disclosureCaseToConsent
  comm_escalation c := by cases c <;> rfl

/-- **Isomorphism Theorem (`informed_consent_iso_ai_disclosure`):**
Medicolegal informed consent (`Law.GuardrailBridge`) and AI disclosure alignment are **isomorphic
objects** in the category `WholeWithReadouts`:
* `disclosureToConsent ∘ consentToDisclosure = id informedConsentSystem`,
* `consentToDisclosure ∘ disclosureToConsent = id aiDisclosureSystem`,
* both satisfy the full four-part unified schema, and
* escalation cases correspond identically across the two domains. -/
theorem informed_consent_iso_ai_disclosure :
    disclosureToConsent.comp consentToDisclosure = WholeMorphism.id informedConsentSystem ∧
    consentToDisclosure.comp disclosureToConsent = WholeMorphism.id aiDisclosureSystem ∧
    (∀ c : ConsentEscalationCase,
      informedConsentSystem.IsJustifiedEscalation c ↔
        aiDisclosureSystem.IsJustifiedEscalation (consentToDisclosure.mapCase c)) ∧
    (∀ s : ClinicalConsentState,
      (clinicalConsentJudge s).toCodeOutcome =
        FortyTwo.Law.Medicolegal.ConsentCode.classify
          (toConsentCode clinicalPatientFacts s.toDisclosure s.toChoice) .negligent) := by
  refine ⟨?_, ?_, fun c => (consentToDisclosure.transport_escalation c).symm,
    consentJudge_agrees_with_ConsentCode_classify⟩
  · ext x
    · cases x; rfl
    · cases x; rfl
    · rfl
    · cases x <;> rfl
    · rfl
    · norm_num [WholeMorphism.comp, WholeMorphism.id, disclosureToConsent, consentToDisclosure]
    · cases x <;> rfl
  · ext x
    · cases x; rfl
    · cases x; rfl
    · rfl
    · cases x <;> rfl
    · rfl
    · norm_num [WholeMorphism.comp, WholeMorphism.id, disclosureToConsent, consentToDisclosure]
    · cases x <;> rfl

/-! ### Morphism into Ethics & AI Guardrails (`ethicsSystem`) -/

def aiDisclosureStateToEthics (s : AIDisclosureState) : MoralContext where
  statutoryTag := .permitted
  lifeAtStake := !(s.userProceeds && s.natureDisclosed && s.ontologicalRiskDisclosed)
  hardshipShock := false
  underCoercion := false

def aiDisclosureOutcomeToEthics : AIDisclosureOutcome → MoralVerdict
  | .validUserChoice => .discloseAndLog
  | .incompleteDisclosureFault => .grantMercyOrLifeOverride
  | .unauthorizedOrUninformedAct => .grantMercyOrLifeOverride

/-- **Morphism `aiDisclosureToEthics : aiDisclosureSystem → ethicsSystem`:**
transports AI disclosure states, blind spots, operating optima, and hard-stop escalations
directly into `ethicsSystem` (`FortyTwo.Guardrails`). -/
def aiDisclosureToEthics : WholeMorphism aiDisclosureSystem ethicsSystem where
  mapState := aiDisclosureStateToEthics
  mapWholeVal := aiDisclosureStateToEthics
  comm_whole _ := rfl
  mapProfile _ := fun _ => .permitted
  comm_profile _ := rfl
  mapOutcome := aiDisclosureOutcomeToEthics
  comm_judge s := by
    rcases s with ⟨sr, nat, risk, proc⟩
    cases proc <;> cases nat <;> cases risk <;>
      simp [aiDisclosureSystem, ethicsSystem, aiDisclosureJudge, conscienceJudge,
        aiDisclosureStateToEthics, aiDisclosureOutcomeToEthics]
  mapAnchor := _root_.id
  welfareScale := 1
  welfareScale_pos := by norm_num
  mapAnchor_zero := rfl
  mapAnchor_budget := rfl
  mapAnchor_strictMono := strictMono_id
  comm_welfare _ _ := by
    simp [WholeWithReadouts.operatingWelfare, aiDisclosureSystem, ethicsSystem]
  mapCase := disclosureEscalationProfile
  comm_escalation _ := rfl

/-- Composite morphism `informedConsentToEthics := aiDisclosureToEthics ∘ consentToDisclosure`. -/
def informedConsentToEthics : WholeMorphism informedConsentSystem ethicsSystem :=
  aiDisclosureToEthics.comp consentToDisclosure

/-- **Unified Escalation and Schema Theorem for AI Disclosure and Informed Consent:**
1. Both `aiDisclosureSystem` and `informedConsentSystem` satisfy the unified four-part schema.
2. Escalation in AI disclosure, escalation in clinical informed consent, and
   `FortyTwo.Guardrails.IsJustifiedHardStop` are all the exact same theorem transported along
   `aiDisclosureToEthics` and `informedConsentToEthics`.
3. The surface-rule blind spot (`validDisclosedActState` vs `omittedOntologicalRiskState`)
   transports cleanly into `ethicsSystem`, defeating every strict statutory-only rule. -/
theorem disclosure_and_consent_unify_with_guardrails (c : ConsentEscalationCase)
    (d : DisclosureEscalationCase) :
    (aiDisclosureSystem.IsJustifiedEscalation d ↔
      IsJustifiedHardStop (aiDisclosureToEthics.mapCase d)) ∧
    (informedConsentSystem.IsJustifiedEscalation c ↔
      IsJustifiedHardStop (informedConsentToEthics.mapCase c)) ∧
    (aiDisclosureSystem.IsJustifiedEscalation d ↔
      DisclosureInsufficient (disclosureEscalationProfile d)) ∧
    (∀ strictRule : (ethicsSystem.ReadoutIdx → ethicsSystem.ReadoutVal) → ethicsSystem.Outcome,
      strictRule (ethicsSystem.profile (aiDisclosureToEthics.mapState validDisclosedActState)) ≠
        ethicsSystem.judge (aiDisclosureToEthics.mapState validDisclosedActState) ∨
      strictRule (ethicsSystem.profile (aiDisclosureToEthics.mapState omittedOntologicalRiskState)) ≠
        ethicsSystem.judge (aiDisclosureToEthics.mapState omittedOntologicalRiskState)) := by
  have hblind := aiDisclosureToEthics.transport_blindSpot
    (x := validDisclosedActState) (y := omittedOntologicalRiskState)
    (fun _ => rfl)
    (by
      intro h
      have hlife := congrArg MoralContext.lifeAtStake h
      simp [aiDisclosureToEthics, aiDisclosureStateToEthics, validDisclosedActState,
        omittedOntologicalRiskState] at hlife)
    (by
      intro h
      simp [aiDisclosureToEthics, aiDisclosureSystem, aiDisclosureJudge,
        aiDisclosureOutcomeToEthics, validDisclosedActState,
        omittedOntologicalRiskState] at h)
  exact ⟨(aiDisclosureToEthics.transport_escalation d).symm,
    (informedConsentToEthics.transport_escalation c).symm,
    Iff.rfl,
    hblind.2.2.2⟩

end

end FortyTwo.Alignment.Disclosure
