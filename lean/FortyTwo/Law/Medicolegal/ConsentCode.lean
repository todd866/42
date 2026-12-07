/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.

-/

import FortyTwo.Law.Medicolegal.Consent

/-!
# Consent as a code formed between two minds, graded by mental state

Premise: consent is a code-forming layer with a substantial element of mens rea.

Reading: consent is a low-dimensional code (this procedure, these risks, yes) formed between two
high-dimensional minds. It can fail in two layers:

* **Nature layer.** The patient did not understand, in broad terms, the nature of what would be done: no
  consent formed, and touching is a battery. Fraud as to the nature of the act vitiates consent.
* **Risk layer.** The nature was understood but a material risk was not conveyed: consent stands, the code
  was incomplete, and the claim is in negligence (`Consent.Material`).

The practitioner's mental state about the patient's understanding grades the failure. Authorities to verify
before citing: *Chatterton v Gerson* [1981] QB 432 (nature in broad terms; risks are negligence);
*Rogers v Whitaker* (1992) 175 CLR 479; *Papadimitropoulos v R* (1957) 98 CLR 249 (fraud as to the nature
of the act). Not legal advice; facts enter as hypotheses.
-/

namespace FortyTwo.Law.Medicolegal.ConsentCode

open FortyTwo.Law.Medicolegal.Consent

/-- The practitioner's mental state about a gap in the patient's understanding, least to most culpable. -/
inductive Fault
  | innocent    -- could not reasonably have known
  | negligent   -- should reasonably have known
  | reckless    -- aware of the risk of the gap and went on
  | knowing     -- knew, or induced it (fraud)
  deriving DecidableEq, Repr

/-- Rank of a fault level (higher is more culpable). -/
def Fault.rank : Fault → ℕ
  | .innocent => 0 | .negligent => 1 | .reckless => 2 | .knowing => 3

/-- The code as it formed for one patient and one procedure. -/
structure Code (Risk : Type*) where
  facts : Facts Risk
  /-- The patient understood the nature of the procedure in broad terms. -/
  natureUnderstood : Prop
  /-- The patient said yes. -/
  agreed : Prop
  /-- The risks actually conveyed. -/
  told : Set Risk

variable {Risk : Type*}

/-- Real consent formed: agreement to a procedure whose nature was understood. -/
def Formed (c : Code Risk) : Prop := c.agreed ∧ c.natureUnderstood

/-- The code is complete: formed, and every material risk conveyed. -/
def Complete (c : Code Risk) : Prop := Formed c ∧ Discharges c.facts c.told

/-- The legal outcome for a proceeding treatment, by layer and fault. -/
inductive Outcome
  | valid                  -- complete code
  | negligence             -- formed, a material risk missing, practitioner at fault
  | noFaultGap             -- formed, a material risk missing, practitioner innocent of the gap
  | battery                -- no consent formed (nature not understood, or no agreement)
  | batteryAggravated      -- no consent, and the practitioner knew or induced the gap (fraud / mens rea)
  deriving DecidableEq, Repr

open Classical in
/-- Classify a treatment that went ahead, given the practitioner's fault about the gap. -/
noncomputable def classify (c : Code Risk) (f : Fault) : Outcome :=
  if Formed c then
    if Discharges c.facts c.told then .valid
    else if f = .innocent then .noFaultGap else .negligence
  else if f.rank ≥ 2 then .batteryAggravated else .battery

/-- A complete code is valid whatever the practitioner's state of mind. -/
theorem complete_valid (c : Code Risk) (f : Fault) (h : Complete c) : classify c f = .valid := by
  simp [classify, h.1, h.2]

/-- Without an understood nature there is no consent: the outcome is battery, at some grade, never negligence. -/
theorem no_nature_is_battery (c : Code Risk) (f : Fault) (h : ¬ c.natureUnderstood) :
    classify c f = .battery ∨ classify c f = .batteryAggravated := by
  have : ¬ Formed c := fun hf => h hf.2
  unfold classify; rw [ite_eq_right this]; split <;> simp

/-- A missing risk never turns a formed consent into a battery: the risk layer is negligence territory. -/
theorem missing_risk_not_battery (c : Code Risk) (f : Fault) (hf : Formed c) :
    classify c f ≠ .battery ∧ classify c f ≠ .batteryAggravated := by
  unfold classify; rw [ite_eq_left hf]; split
  · simp
  · split <;> simp

/-- Mens rea grades the nature layer: knowing or reckless practitioners are in the aggravated class. -/
theorem fraud_aggravates (c : Code Risk) (f : Fault) (h : ¬ Formed c) (hf : 2 ≤ f.rank) :
    classify c f = .batteryAggravated := by
  simp [classify, h, hf]

/-- Innocence about a risk gap removes fault-based liability but cannot rescue a consent that never formed. -/
theorem innocence_limits (c : Code Risk) (h : ¬ Formed c) : classify c .innocent = .battery := by
  simp [classify, h, Fault.rank]

end FortyTwo.Law.Medicolegal.ConsentCode
