/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.

Extension of the medicolegal track following docs/LAW_ROADMAP.md
step 2: Causation for failure to warn.
-/

import FortyTwo.Law.Medicolegal.Consent
import FortyTwo.Law.Medicolegal.ConsentCode

/-!
# Causation for Failure to Warn

Follows `docs/LAW_ROADMAP.md` Track 1, item 2: causation in medical failure-to-warn negligence
claims (Australia, WA focus).

Authorities **to verify against primary sources** before any reliance:
* *Rogers v Whitaker* (1992) 175 CLR 479 (duty to warn of material risks; to verify);
* *Chappel v Hart* (1998) (High Court of Australia; factual causation when warning of the
  materialised risk would have led the patient to decline or defer; to verify);
* *Wallace v Kam* (2013) (High Court of Australia; two-stage causation distinguishing factual
  causation from normative scope of liability when multiple undisclosed material risks exist and
  the patient would have accepted the risk that actually materialised; to verify);
* Civil Liability Act 2002 (WA) causation provisions (two-stage test: factual causation as
  necessary condition + scope of liability; exact section numbers to verify against
  legislation.wa.gov.au).

## Structure Encoded

A failure-to-warn claim (`Claim Risk`) specifies:
* `facts : Consent.Facts Risk` — materiality facts for this patient;
* `told : Set Risk` — risks actually disclosed;
* `materialised : Risk` — the inherent risk that actually eventuated;
* `wouldDecline : Set Risk → Prop` — counterfactual finding of fact stating whether this patient
  would have declined (or deferred so as to avoid the exposure on this occasion) given a set of
  disclosed risks.

From these hypotheses we define:
1. `Breach`: `¬ Discharges c.facts c.told`.
2. `FactualCausation` ("but-for" / necessary condition): had every material risk been disclosed
   alongside what was told (`c.told ∪ materialSet c.facts`), this patient would have declined.
3. `WithinScope` (normative scope of liability, encoding the *Wallace v Kam* acceptability filter):
   the risk that materialised was material, was not disclosed, and was a risk this patient would
   not have been prepared to run had it been disclosed alongside `c.told`. (Cumulative multi-risk
   aversion where each risk alone is acceptable is a distinct edge case outside this simple filter.)
4. `Liability`: `Breach c ∧ FactualCausation c ∧ WithinScope c`.

## Main Theorems

* `full_disclosure_defeats_liability`: discharging the duty to warn defeats breach, scope, and
  (when the patient proceeded given `told`) factual causation.
* `would_proceed_anyway_defeats_liability`: if full material disclosure would not have changed
  this patient's decision, factual causation and liability fail even when the practitioner breached.
* `disclosed_risk_outside_scope` & `non_material_risk_outside_scope`: a materialised risk that
  was either disclosed or non-material lies outside the scope of liability, even if another
  material risk was omitted.
* `chappel_v_hart_liability`: under monotone risk aversion (`MonotoneDecline`), if the
  materialised risk is an undisclosed material risk that would have caused this patient to decline,
  then breach, factual causation, scope of liability, and full `Liability` all hold.
* `wallace_v_kam_separation`: constructive two-risk witness proving that `Breach` and
  `FactualCausation` can both hold while `WithinScope` (and hence `Liability`) fails — proving
  that factual causation is strictly weaker than legal causation for failure to warn.
* `complete_code_defeats_liability` & `negligence_code_does_not_imply_liability`: connects
  causation back to `ConsentCode.classify`, proving that `.valid` (complete code) bars
  failure-to-warn liability while `.negligence` establishes breach only and does not by itself
  establish causation.

Facts enter as hypotheses, never axioms. Not legal advice.
-/

namespace FortyTwo.Law.Medicolegal.Causation

open FortyTwo.Law.Medicolegal.Consent
open FortyTwo.Law.Medicolegal.ConsentCode

variable {Risk : Type*}

/-- The set of all risks that are material to this patient under `Consent.Material`. -/
def materialSet (f : Facts Risk) : Set Risk :=
  {r | Material f r}

/-- Counterfactual warning set obtained by discharging the duty to warn while retaining any risks
already disclosed (`told ∪ materialSet f`). -/
def fullWarningSet (f : Facts Risk) (told : Set Risk) : Set Risk :=
  told ∪ materialSet f

/-- A failure-to-warn claim for one patient and one procedure. Every field is a finding-of-fact
hypothesis rather than an axiom. -/
structure Claim (Risk : Type*) where
  /-- Materiality facts for this patient. -/
  facts : Facts Risk
  /-- The risks actually communicated to the patient. -/
  told : Set Risk
  /-- The inherent risk that actually materialised and caused injury. -/
  materialised : Risk
  /-- Counterfactual finding of fact: given a set `warned` of disclosed risks, would this patient
  have declined (or deferred so as to avoid the exposure on this occasion)? -/
  wouldDecline : Set Risk → Prop

/-- Monotonicity of a patient's declining decision: disclosing additional risks never makes a
patient who would have declined decide to proceed. -/
def MonotoneDecline (wouldDecline : Set Risk → Prop) : Prop :=
  ∀ ⦃s t : Set Risk⦄, s ⊆ t → wouldDecline s → wouldDecline t

/-- Breach of the duty to warn: at least one material risk was omitted from `told`. -/
def Breach (c : Claim Risk) : Prop :=
  ¬ Discharges c.facts c.told

/-- Stage 1 — Factual causation ("necessary condition" / subjective "would this patient have
declined?" test): had the practitioner discharged the duty to warn (`told ∪ materialSet facts`),
this patient would have declined. -/
def FactualCausation (c : Claim Risk) : Prop :=
  c.wouldDecline (fullWarningSet c.facts c.told)

/-- Stage 2 — Normative scope of liability (*Wallace v Kam* acceptability filter; authority to
verify): the risk that actually materialised was material, was omitted from `told`, and adding
a warning of that risk to `told` would have caused this patient to decline. -/
def WithinScope (c : Claim Risk) : Prop :=
  Material c.facts c.materialised ∧
    c.materialised ∉ c.told ∧
    c.wouldDecline (insert c.materialised c.told)

/-- Full legal liability for negligent failure to warn requires breach, factual causation, and
normative scope of liability. -/
def Liability (c : Claim Risk) : Prop :=
  Breach c ∧ FactualCausation c ∧ WithinScope c

/-- When the duty to warn is discharged, `fullWarningSet` adds nothing beyond `told`. -/
theorem fullWarningSet_eq_told_of_discharges {f : Facts Risk} {told : Set Risk}
    (h : Discharges f told) :
    fullWarningSet f told = told := by
  ext r
  simp only [fullWarningSet, materialSet, Set.mem_union, Set.mem_ofPred_eq]
  exact ⟨fun hr => hr.elim id (h r), Or.inl⟩

/-- Discharging the duty to warn defeats breach, scope of liability, and full liability; and
whenever the patient actually proceeded given `told` (`¬ c.wouldDecline c.told`), factual
causation fails as well. -/
theorem full_disclosure_defeats_liability (c : Claim Risk) (hdis : Discharges c.facts c.told) :
    ¬ Breach c ∧ ¬ WithinScope c ∧ ¬ Liability c ∧
      (¬ c.wouldDecline c.told → ¬ FactualCausation c) := by
  have hnb : ¬ Breach c := fun hb => hb hdis
  have hns : ¬ WithinScope c := fun ⟨hm, hnot, _⟩ => hnot (hdis c.materialised hm)
  refine ⟨hnb, hns, fun hl => hnb hl.1, ?_⟩
  intro hproc hfc
  unfold FactualCausation at hfc
  rw [fullWarningSet_eq_told_of_discharges hdis] at hfc
  exact hproc hfc

/-- If this patient would still have proceeded even after full material disclosure, factual
causation and failure-to-warn liability fail regardless of breach. -/
theorem would_proceed_anyway_defeats_liability (c : Claim Risk)
    (hproc : ¬ c.wouldDecline (fullWarningSet c.facts c.told)) :
    ¬ FactualCausation c ∧ ¬ Liability c :=
  ⟨hproc, fun hl => hproc hl.2.1⟩

/-- If the risk that materialised was actually disclosed, scope of liability and full liability
fail even if other material risks were omitted. -/
theorem disclosed_risk_outside_scope (c : Claim Risk) (htold : c.materialised ∈ c.told) :
    ¬ WithinScope c ∧ ¬ Liability c :=
  ⟨fun hs => hs.2.1 htold, fun hl => hl.2.2.2.1 htold⟩

/-- If the risk that materialised was not material, scope of liability and full liability fail. -/
theorem non_material_risk_outside_scope (c : Claim Risk) (hnm : ¬ Material c.facts c.materialised) :
    ¬ WithinScope c ∧ ¬ Liability c :=
  ⟨fun hs => hnm hs.1, fun hl => hnm hl.2.2.1⟩

/-- If the patient was prepared to accept the materialised risk (warning of it alongside `told`
would not have led the patient to decline), scope of liability fails. -/
theorem accepted_risk_outside_scope (c : Claim Risk)
    (hacc : ¬ c.wouldDecline (insert c.materialised c.told)) :
    ¬ WithinScope c ∧ ¬ Liability c :=
  ⟨fun hs => hacc hs.2.2, fun hl => hacc hl.2.2.2.2⟩

/-- Under monotone risk aversion, any single material risk whose warning (added to `told`) would
lead the patient to decline suffices for factual causation under full material disclosure. -/
theorem factual_causation_of_single_deterrent (c : Claim Risk)
    (hmono : MonotoneDecline c.wouldDecline) {r : Risk}
    (hm : Material c.facts r) (hdec : c.wouldDecline (insert r c.told)) :
    FactualCausation c := by
  apply hmono _ hdec
  intro x hx
  rcases hx with rfl | hxt
  · exact Or.inr hm
  · exact Or.inl hxt

/-- ***Chappel v Hart* sufficient condition** (authority to verify against primary source):
under monotone risk aversion, whenever the materialised risk is an undisclosed material risk that
would have led this patient to decline (or defer to avoid the exposure), breach, factual causation,
scope of liability, and full `Liability` all hold. -/
theorem chappel_v_hart_liability (c : Claim Risk)
    (hmono : MonotoneDecline c.wouldDecline)
    (hm : Material c.facts c.materialised)
    (hnot : c.materialised ∉ c.told)
    (hdec : c.wouldDecline (insert c.materialised c.told)) :
    Liability c := by
  refine ⟨peer_practice_no_defence c.facts hm c.told hnot, ?_, ⟨hm, hnot, hdec⟩⟩
  exact factual_causation_of_single_deterrent c hmono hm hdec

/-- Under monotone risk aversion, `WithinScope` implies both `Breach` and `FactualCausation`,
so `Liability` reduces to `WithinScope`. -/
theorem liability_iff_withinScope_of_monotone (c : Claim Risk)
    (hmono : MonotoneDecline c.wouldDecline) :
    Liability c ↔ WithinScope c := by
  constructor
  · exact fun hl => hl.2.2
  · rintro ⟨hm, hnot, hdec⟩
    exact chappel_v_hart_liability c hmono hm hnot hdec

/-! ## *Wallace v Kam* Separation Theorem

Authority to verify against primary source: *Wallace v Kam* (2013) (High Court of Australia).

Proves constructively that **factual causation does not imply normative scope of liability**:
there exists a two-risk consultation with monotone risk aversion where the practitioner omitted
two material risks, the patient would have declined had both been disclosed (`FactualCausation`),
yet the risk that actually materialised is one the patient was willing to bear (`¬ WithinScope`),
so `Liability` does not attach.
-/

/-- Minimal two-risk space witnessing the *Wallace v Kam* separation between factual causation
and scope of liability. -/
inductive TwoRisk : Type
  /-- A material risk the patient would still have accepted if warned of it (e.g. minor/transient). -/
  | acceptedRisk
  /-- A distinct material risk whose disclosure would have caused the patient to decline. -/
  | unacceptableRisk
  deriving DecidableEq, Repr

/-- Explicit two-risk claim instantiating the *Wallace v Kam* separation structure. -/
def wallaceClaim : Claim TwoRisk where
  facts := {
    reasonablePerson := fun _ => True
    thisPatient := fun _ => True
    peerWouldWarn := fun _ => True
  }
  told := ∅
  materialised := .acceptedRisk
  wouldDecline := fun warned => TwoRisk.unacceptableRisk ∈ warned

/-- The *Wallace v Kam* witness satisfies monotone risk aversion. -/
theorem wallaceClaim_monotone : MonotoneDecline wallaceClaim.wouldDecline :=
  fun _ _ hst hmem => hst hmem

/-- **Separation Theorem (*Wallace v Kam* structure; authority to verify):**
Even under monotone risk aversion where the patient proceeded given `told = ∅`:
1. `Breach` holds (both material risks were undisclosed);
2. `FactualCausation` holds (full disclosure would have warned of `unacceptableRisk`, so the
   patient would have declined);
3. `WithinScope` FAILS (the materialised risk `acceptedRisk` is one the patient would have
   accepted);
4. Therefore `¬ Liability`: factual causation is strictly weaker than legal causation for failure
   to warn. -/
theorem wallace_v_kam_separation :
    MonotoneDecline wallaceClaim.wouldDecline ∧
      ¬ wallaceClaim.wouldDecline wallaceClaim.told ∧
      Breach wallaceClaim ∧
      FactualCausation wallaceClaim ∧
      ¬ WithinScope wallaceClaim ∧
      ¬ Liability wallaceClaim := by
  have hproc : ¬ wallaceClaim.wouldDecline wallaceClaim.told := by
    simp [wallaceClaim]
  have hbreach : Breach wallaceClaim := by
    apply peer_practice_no_defence wallaceClaim.facts (r := .acceptedRisk)
    · exact Or.inl trivial
    · simp [wallaceClaim]
  have hfc : FactualCausation wallaceClaim := by
    unfold FactualCausation fullWarningSet materialSet
    exact Or.inr (Or.inl trivial)
  have hns : ¬ WithinScope wallaceClaim := by
    rintro ⟨_, _, hdec⟩
    rcases hdec with h | h
    · exact TwoRisk.noConfusion h
    · exact h
  exact ⟨wallaceClaim_monotone, hproc, hbreach, hfc, hns, fun hl => hns hl.2.2⟩

/-! ## Connection to `ConsentCode` -/

/-- A `ConsentCode.Complete` code (`classify = .valid`) bars failure-to-warn liability for any
claim sharing the same facts and disclosed risk set. -/
theorem complete_code_defeats_liability (code : Code Risk) (c : Claim Risk)
    (hf : c.facts = code.facts) (ht : c.told = code.told) (hc : Complete code) :
    ¬ Liability c := by
  have hdis : Discharges c.facts c.told := by
    rw [hf, ht]
    exact hc.2
  exact (full_disclosure_defeats_liability c hdis).2.2.1

/-- Establishing `ConsentCode.Outcome.negligence` proves breach at the risk layer, NOT yet
compensable failure-to-warn liability: there exists a formed consent code classified as
`.negligence` paired with a matching claim where `Breach` and `FactualCausation` hold yet
`¬ Liability`. -/
theorem negligence_code_does_not_imply_liability :
    ∃ (code : Code TwoRisk) (c : Claim TwoRisk),
      c.facts = code.facts ∧
      c.told = code.told ∧
      classify code .negligent = .negligence ∧
      Breach c ∧
      FactualCausation c ∧
      ¬ Liability c := by
  let code : Code TwoRisk := {
    facts := wallaceClaim.facts
    natureUnderstood := True
    agreed := True
    told := wallaceClaim.told
  }
  have hform : Formed code := ⟨trivial, trivial⟩
  have hndis : ¬ Discharges code.facts code.told := wallace_v_kam_separation.2.2.1
  have hneg : classify code .negligent = .negligence := by
    unfold classify
    rw [ite_eq_left hform, ite_eq_right hndis]
    simp
  exact ⟨code, wallaceClaim, rfl, rfl, hneg,
    wallace_v_kam_separation.2.2.1,
    wallace_v_kam_separation.2.2.2.1,
    wallace_v_kam_separation.2.2.2.2.2⟩

end FortyTwo.Law.Medicolegal.Causation
