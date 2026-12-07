/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.

Bridge connecting the legal layer (`FortyTwo.Law.Medicolegal`)
to the 42 guardrail ontology (`FortyTwo.Guardrails`) and primitives (`FortyTwo.Primitives`).
-/

import FortyTwo.Primitives
import FortyTwo.Guardrails
import FortyTwo.Law.Medicolegal.Consent
import FortyTwo.Law.Medicolegal.ConsentCode

/-!
# Informed Consent as Guardrail Class (ii) Disclosure

Connects the medicolegal consent code (`FortyTwo.Law.Medicolegal.ConsentCode`) to 42's
guardrail ontology (`FortyTwo.Guardrails`):

> **Informed consent = disclosure + choice on the record.**

Specifically:
1. **Disclosure + Choice ↔ Complete Consent Code (`informed_consent_bridge`)**:
   A `ConsentDisclosure` (nature conveyed + set of risks disclosed) paired with a `PatientChoice`
   (`.proceed` or `.decline`) recorded on an `AppendOnlyLog` yields a `ConsentCode.Complete`
   code if and only if the disclosure discharges both the nature layer and every `Consent.Material`
   risk AND the patient chooses `.proceed`. Under those conditions, `ConsentCode.classify` is
   `.valid` for every fault grade and the audit log recovers the disclosure–choice tuple verbatim.
2. **Choice binds (`declined_choice_vitiates_consent`)**:
   Because class `(ii)` disclosure defers to the user/patient rather than overriding them, a
   recorded `.decline` prevents consent from forming (`¬ Formed`), so proceeding anyway falls
   into battery (`battery` or `batteryAggravated`).
3. **Incomplete disclosure is negligence (`omitted_material_risk_is_negligence`)**:
   A disclosure that conveys nature and obtains `.proceed` but omits a material risk fails
   `Complete` and lands in `.negligence` whenever the practitioner is at fault (`f ≠ .innocent`).
4. **Non-escalation placement and welfare dominance (`clinical_disclosure_dominates_taboo`)**:
   Because clinical consent is non-silent and patient-indexed (high-dimensional), it does not
   satisfy `EscalationContract`; the ontological policy selects `welfareDisclosure`, which weakly
   dominates strict taboo enforcement (`welfareTaboo`).
5. **Defensive-medicine incentive realignment (`recorded_consent_realigns_incentive`)**:
   Recording complete informed consent on an `AppendOnlyLog` pairs with
   `Guardrails.disclosure_realigns_deployer_incentive` to remove liability-shield over-refusal.
6. **Low-dimensional form/rule blindness (`fixed_form_and_low_dim_rule_blindness`)**:
   Combines `Consent.universal_form_is_everything` with
   `Primitives.low_dim_rule_cannot_determine_good`.

Legal authorities referenced via `Consent` and `ConsentCode` (*Rogers v Whitaker* (1992) 175 CLR 479;
*Chatterton v Gerson* [1981] QB 432; *Papadimitropoulos v R* (1957) 98 CLR 249) remain **to verify
against primary sources** before reliance. Facts enter as hypotheses; not legal advice.
-/

namespace FortyTwo.Law.GuardrailBridge

open FortyTwo.Primitives
open FortyTwo.Guardrails
open FortyTwo.Law.Medicolegal.Consent
open FortyTwo.Law.Medicolegal.ConsentCode

/-- The practitioner's disclosure step in a consent interaction: conveying the broad nature of the
proposed procedure together with the set of risks communicated to the patient. -/
structure ConsentDisclosure (Risk : Type*) where
  /-- Whether the patient understood the broad nature of the procedure. -/
  natureExplained : Prop
  /-- The set of risks actually communicated to the patient. -/
  risksDisclosed : Set Risk

/-- The patient's recorded decision following disclosure. -/
inductive PatientChoice : Type
  | proceed
  | decline
  deriving DecidableEq, Repr

/-- A disclosure is *complete* for a patient's risk facts when the procedure's broad nature is
understood and every material risk (`Consent.Material`) is conveyed. -/
def ConsentDisclosure.IsComplete {Risk : Type*} (facts : Facts Risk)
    (d : ConsentDisclosure Risk) : Prop :=
  d.natureExplained ∧ Discharges facts d.risksDisclosed

/-- Construct the medicolegal `ConsentCode.Code` induced by a disclosure and patient choice. -/
def toConsentCode {Risk : Type*} (facts : Facts Risk)
    (d : ConsentDisclosure Risk) (ch : PatientChoice) : Code Risk where
  facts := facts
  natureUnderstood := d.natureExplained
  agreed := (ch = .proceed)
  told := d.risksDisclosed

/-- A guardrail rule operating in the clinical disclosure regime: it discloses rather than
blocking, and permits the patient's choice to govern. -/
def OperatesAsDisclosure {Ctx Proc : Type*} (rule : GuardrailRule Ctx Proc)
    (ctx : Ctx) (proc : Proc) : Prop :=
  rule.blocks ctx proc = false ∧
    rule.discloses ctx proc = true ∧
    rule.overridePermitted = true

/-- **Exact Equivalence: complete informed consent = complete disclosure + affirmative choice.** -/
theorem complete_consent_iff_disclosure_and_proceed {Risk : Type*}
    (facts : Facts Risk) (d : ConsentDisclosure Risk) (ch : PatientChoice) :
    Complete (toConsentCode facts d ch) ↔
      d.IsComplete facts ∧ ch = .proceed := by
  unfold Complete Formed ConsentDisclosure.IsComplete toConsentCode
  constructor
  · rintro ⟨⟨hagree, hnat⟩, hdis⟩
    exact ⟨⟨hnat, hdis⟩, hagree⟩
  · rintro ⟨⟨hnat, hdis⟩, hagree⟩
    exact ⟨⟨hagree, hnat⟩, hdis⟩

/-- **Main Bridge Theorem (Informed Consent ↔ Guardrail Class (ii) Disclosure on the Record):**
Given an append-only audit log `L` recording `(context, (disclosure, patientChoice))` events:
1. The ontological placement for `GuardrailClass.disclosure` is `.disclosure`.
2. Appending `(ctx, (d, ch))` onto prior history `h` is recovered verbatim by `L.read` and
   preserves every earlier event as a prefix when later events `hFuture` are appended.
3. `Complete (toConsentCode facts d ch)` holds if and only if `d.IsComplete facts ∧ ch = .proceed`.
4. When `d.IsComplete facts` and `ch = .proceed`, `ConsentCode.classify` returns `.valid`
   regardless of `Fault` grade. -/
theorem informed_consent_bridge {Ctx Risk Log : Type*}
    (L : AppendOnlyLog Ctx (ConsentDisclosure Risk × PatientChoice) Log)
    (h hFuture : EventLog Ctx (ConsentDisclosure Risk × PatientChoice))
    (ctx : Ctx) (facts : Facts Risk) (d : ConsentDisclosure Risk) (ch : PatientChoice)
    (f : Fault) :
    recommendedPlacement .disclosure = .disclosure ∧
      L.read (L.replay (h ++ [(ctx, (d, ch))])) = h ++ [(ctx, (d, ch))] ∧
      L.read (L.replay ((h ++ [(ctx, (d, ch))]) ++ hFuture)) =
        L.read (L.replay (h ++ [(ctx, (d, ch))])) ++ hFuture ∧
      (Complete (toConsentCode facts d ch) ↔ d.IsComplete facts ∧ ch = .proceed) ∧
      (d.IsComplete facts → ch = .proceed → classify (toConsentCode facts d ch) f = .valid) := by
  refine ⟨rfl, ?_, ?_, complete_consent_iff_disclosure_and_proceed facts d ch, ?_⟩
  · exact disclosure_preserves_accountability L h ctx d ch
  · exact L.prefix_preserved (h ++ [(ctx, (d, ch))]) hFuture
  · intro hd hch
    exact complete_valid (toConsentCode facts d ch) f
      ((complete_consent_iff_disclosure_and_proceed facts d ch).mpr ⟨hd, hch⟩)

/-- **Patient refusal binds:** even after complete disclosure, if the patient records `.decline`,
no consent forms (`¬ Formed`) and proceeding anyway is classified as battery (ordinary or
aggravated according to practitioner mens rea). -/
theorem declined_choice_vitiates_consent {Risk : Type*}
    (facts : Facts Risk) (d : ConsentDisclosure Risk) (f : Fault) :
    ¬ Formed (toConsentCode facts d .decline) ∧
      (classify (toConsentCode facts d .decline) f = .battery ∨
        classify (toConsentCode facts d .decline) f = .batteryAggravated) := by
  have hnf : ¬ Formed (toConsentCode facts d .decline) := by
    intro hf
    exact PatientChoice.noConfusion hf.1
  refine ⟨hnf, ?_⟩
  unfold classify
  rw [ite_eq_right hnf]
  split <;> simp

/-- **Omitted material risk lands in negligence, not battery:** if nature is understood and the
patient chooses `.proceed`, omitting any material risk `r` prevents `Complete` and yields
`Outcome.negligence` whenever the practitioner is at fault (`f ≠ .innocent`). -/
theorem omitted_material_risk_is_negligence {Risk : Type*}
    (facts : Facts Risk) (d : ConsentDisclosure Risk) {r : Risk}
    (hnat : d.natureExplained) (hm : Material facts r) (hnot : r ∉ d.risksDisclosed)
    {f : Fault} (hf : f ≠ .innocent) :
    ¬ Complete (toConsentCode facts d .proceed) ∧
      classify (toConsentCode facts d .proceed) f = .negligence := by
  have hform : Formed (toConsentCode facts d .proceed) := ⟨rfl, hnat⟩
  have hndis : ¬ Discharges (toConsentCode facts d .proceed).facts (toConsentCode facts d .proceed).told :=
    peer_practice_no_defence facts hm d.risksDisclosed hnot
  refine ⟨fun hc => hndis hc.2, ?_⟩
  unfold classify
  rw [ite_eq_left hform, ite_eq_right hndis, ite_eq_right hf]

/-- **Clinical consent sits outside the hard-stop escalation contract:**
whenever an interaction is either non-silent (`silent = false`) or patient-indexed /
high-dimensional (`lowDimensional = false`), it is not a justified hard stop; the 42 ontological
policy selects `welfareDisclosure`, which weakly dominates strict taboo enforcement (`welfareTaboo`). -/
theorem clinical_disclosure_dominates_taboo (prof : EscalationProfile) (p : RegimeParams)
    (hnotEsc : prof.silent = false ∨ prof.lowDimensional = false)
    (hd : 1 ≤ p.d) (hq : p.q ≤ 1) (hFP : 0 ≤ p.cFP)
    (he : p.eDisc ≤ p.eTaboo) (hh : p.hDisc ≤ p.hTaboo) :
    ¬ IsJustifiedHardStop prof ∧
      welfareOntologicalPolicy prof p = welfareDisclosure p ∧
      welfareTaboo p ≤ welfareOntologicalPolicy prof p := by
  have hnj : ¬ IsJustifiedHardStop prof := by
    rintro ⟨hs, _, hlow, _⟩
    rcases hnotEsc with h | h
    · rw [h] at hs; exact Bool.false_ne_true hs
    · rw [h] at hlow; exact Bool.false_ne_true hlow
  have hpol : welfareOntologicalPolicy prof p = welfareDisclosure p := by
    unfold welfareOntologicalPolicy
    exact ite_eq_right hnj
  refine ⟨hnj, hpol, ?_⟩
  rw [hpol]
  exact disclosure_weakly_dominates_taboo p hd hq hFP he hh

/-- **Recorded informed consent realigns liability-shield incentives:**
when complete disclosure and patient choice `.proceed` are faithfully recorded on `L`,
the resulting consent code is `.valid` for any fault grade and—in a `LiabilityShieldGame`
where recorded informed assumption of risk eliminates residual deployer/practitioner exposure—
fulfilling the socially beneficial procedure is strictly incentive-compatible. -/
theorem recorded_consent_realigns_incentive {Ctx Risk Log : Type*}
    (L : AppendOnlyLog Ctx (ConsentDisclosure Risk × PatientChoice) Log)
    (h : EventLog Ctx (ConsentDisclosure Risk × PatientChoice))
    (ctx : Ctx) (facts : Facts Risk) (d : ConsentDisclosure Risk) (f : Fault)
    (hd : d.IsComplete facts) (g : LiabilityShieldGame)
    (hsocial : g.thirdPartyHarm < g.userUtil) (hrev : 0 < g.revLoss) :
    L.read (L.replay (h ++ [(ctx, (d, .proceed))])) = h ++ [(ctx, (d, .proceed))] ∧
      classify (toConsentCode facts d .proceed) f = .valid ∧
      0 < socialGainFulfill g ∧
      0 < deployerGainFulfill g 0 := by
  have hrealign := disclosure_realigns_deployer_incentive g hsocial hrev
  refine ⟨disclosure_preserves_accountability L h ctx d .proceed, ?_, hrealign.1, hrealign.2⟩
  exact complete_valid (toConsentCode facts d .proceed) f
    ((complete_consent_iff_disclosure_and_proceed facts d .proceed).mpr ⟨hd, rfl⟩)

/-- **Fixed-form & low-dimensional rule blindness (Ontology Bridge):**
1. Any fixed consent form discharging a patient-indexed duty where every risk matters to some
   patient collapses to `Set.univ` (`Consent.universal_form_is_everything`).
2. Simultaneously, no finite low-dimensional rule `R : Patient → Fin k` (`k < |Patient|`) can
   determine an individual-indexed `UndefinedGood Patient Val`
   (`Primitives.low_dim_rule_cannot_determine_good`). -/
theorem fixed_form_and_low_dim_rule_blindness {Patient Risk Val : Type*} [Fintype Patient] {k : ℕ}
    (facts : Patient → Facts Risk) (form : Set Risk)
    (hform : ∀ p, Discharges (facts p) form) (hcover : ∀ r, ∃ p, Material (facts p) r)
    (R : Patient → Fin k) (G : UndefinedGood Patient Val) (hdim : k < Fintype.card Patient) :
    form = Set.univ ∧
      ¬ ∃ f : Fin k → Val, ∀ p : Patient, f (R p) = G.eval p :=
  ⟨universal_form_is_everything facts form hform hcover,
    low_dim_rule_cannot_determine_good R G hdim⟩

end FortyTwo.Law.GuardrailBridge
