/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.

-/

import Mathlib.Data.Set.Basic

/-!
# Duty to warn of material risks (*Rogers v Whitaker*)

Source to verify before any reliance: *Rogers v Whitaker* (1992) 175 CLR 479 (High Court of Australia).
The doctrine encoded here, as commonly stated: a medical practitioner has a duty to warn a patient of a
*material* risk inherent in proposed treatment. A risk is material if (1) a reasonable person in the
patient's position, warned of it, would be likely to attach significance to it; or (2) the practitioner
is or should reasonably be aware that this particular patient, warned of it, would be likely to attach
significance to it. Whether a body of practitioners would have warned does not decide the question.

This file proves the logical consequences of that statement. It does not decide whether any fact holds
in a real case: those enter as hypotheses, exactly as physical premises do in nine-fourths.
Not legal advice.
-/

namespace FortyTwo.Law.Medicolegal.Consent

variable {Risk : Type*}

/-- The facts a court would find about each risk of a proposed treatment, for one patient. -/
structure Facts (Risk : Type*) where
  /-- Limb 1: a reasonable person in the patient's position would be likely to attach significance. -/
  reasonablePerson : Risk → Prop
  /-- Limb 2: the practitioner knew, or should reasonably have known, this patient would. -/
  thisPatient : Risk → Prop
  /-- Peer practice: a responsible body of practitioners would have warned of it. -/
  peerWouldWarn : Risk → Prop

/-- A risk is material when either limb holds. -/
def Material (f : Facts Risk) (r : Risk) : Prop :=
  f.reasonablePerson r ∨ f.thisPatient r

/-- A disclosure (the set of risks the patient was told) discharges the duty when every material risk is in it. -/
def Discharges (f : Facts Risk) (told : Set Risk) : Prop :=
  ∀ r, Material f r → r ∈ told

/-- Limb 2 alone suffices: a risk no reasonable person would weigh is still material for a patient
the practitioner knows would weigh it. -/
theorem material_of_thisPatient (f : Facts Risk) {r : Risk} (h : f.thisPatient r) : Material f r :=
  Or.inr h

/-- Peer practice is irrelevant to materiality: two findings that agree on both limbs give the same
duty, whatever they say about what other practitioners would have done. -/
theorem material_independent_of_peer (f g : Facts Risk)
    (h₁ : f.reasonablePerson = g.reasonablePerson) (h₂ : f.thisPatient = g.thisPatient) (r : Risk) :
    Material f r ↔ Material g r := by
  simp [Material, h₁, h₂]

/-- So "a responsible body of practitioners would not have warned" cannot by itself discharge the duty. -/
theorem peer_practice_no_defence (f : Facts Risk) {r : Risk} (hm : Material f r) (told : Set Risk)
    (hr : r ∉ told) : ¬ Discharges f told :=
  fun h => hr (h r hm)

/-- Telling more never breaches the duty. -/
theorem discharges_mono {f : Facts Risk} {s t : Set Risk} (hst : s ⊆ t) (h : Discharges f s) :
    Discharges f t :=
  fun r hr => hst (h r hr)

/-- Telling every risk always discharges it. -/
theorem discharges_univ (f : Facts Risk) : Discharges f Set.univ :=
  fun _ _ => trivial

/-! ## A fixed form cannot carry a patient-indexed duty

The ontology's aperture point (ROADMAP target 2 in `papers`): a consent form is a fixed, low-dimensional
record, while limb 2 is indexed by the individual patient. If every risk matters to *some* patient the
practitioner could know about, the only form that discharges the duty for every such patient lists every risk.
-/

/-- A standard form that discharges the duty for every patient in a population must contain every risk
that is material to at least one of them. -/
theorem form_contains_every_material {Patient : Type*} (facts : Patient → Facts Risk) (form : Set Risk)
    (h : ∀ p, Discharges (facts p) form) {r : Risk} {p : Patient} (hr : Material (facts p) r) : r ∈ form :=
  h p r hr

/-- If each risk is material to some patient, a form good for all patients is the whole list of risks. -/
theorem universal_form_is_everything {Patient : Type*} (facts : Patient → Facts Risk) (form : Set Risk)
    (h : ∀ p, Discharges (facts p) form) (hcover : ∀ r, ∃ p, Material (facts p) r) : form = Set.univ := by
  ext r
  obtain ⟨p, hp⟩ := hcover r
  exact ⟨fun _ => trivial, fun _ => form_contains_every_material facts form h hp⟩

end FortyTwo.Law.Medicolegal.Consent
