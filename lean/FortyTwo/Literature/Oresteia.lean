/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import FortyTwo.PoliticalEconomy

/-!
# Aeschylus, *Oresteia* (*Eumenides*): Blood Feud Relocated to a State Court

**CONJECTURE (`oresteiaConjecture`):** Reading the *Eumenides* — where Athena establishes
the Court of the Areopagus to try Orestes for matricide, ending the generational vendetta
of the House of Atreus and installing the Furies (Erinyes) as Eumenides beneath the Hill
of Ares — as an instance of `FortyTwo.PoliticalEconomy` monopoly-on-violence relocation.

## What the Formal Model Proves

1. **Conservation, not annihilation (`oresteia_furies_integrated_not_erased`):**
   Athena does not abolish enforcement (the Furies' terror is retained inside the civic
   order); transferring enforcement between kin-feud tiers and the Areopagus court
   conserves total enforcement demand (`embodied_violence_revealed`).
2. **Exact pacification condition (`areopagus_reduces_violence_iff`):**
   Moving escalated kin-feud enforcement (`κ ≥ 1`) to the Areopagus court strictly lowers
   realized violence iff `v .state < κ * lowerViolenceRate v w`.
3. **Breaking vendetta escalation (`areopagus_pacifies_under_vendetta_escalation`):**
   Whenever generational retaliation amplifies kin violence (`1 < κ`) and court violence per
   unit enforcement does not exceed kin violence (`0 < v .band`, `v .state ≤ v .band`),
   relocating enforcement to the court strictly lowers total realized violence.
-/

namespace FortyTwo.Literature.Oresteia

noncomputable section

open FortyTwo.Primitives
open FortyTwo.PoliticalEconomy

/-- Epistemic tag: identifying the *Eumenides* trial with tier relocation is a conjecture. -/
def oresteiaConjecture : ClaimStatus := .conjecture

/-- Pure band/kin-tier relocation weights (`w .band = 1`, all other lower tiers `0`). -/
def kinFeudWeights : Tier → ℝ
  | .band => 1
  | _ => 0

theorem kinFeudWeights_sum_one : lowerWeightSum kinFeudWeights = 1 := by
  unfold lowerWeightSum kinFeudWeights
  ring

theorem lowerViolenceRate_kinFeud (v : Tier → ℝ) :
    lowerViolenceRate v kinFeudWeights = v .band := by
  unfold lowerViolenceRate kinFeudWeights
  ring

/-- Enforcement allocation under the Areopagus court: enforcement demand `E` sits at `.state`. -/
def areopagusCourtAlloc (E : ℝ) : Unit → Tier → ℝ
  | (), .state => E
  | (), _ => 0

/-- Enforcement allocation under the pre-court blood feud (Furies / House of Atreus vendetta):
state enforcement is absent (`0`) and enforcement sits at the kin/band tier with vendetta
escalation multiplier `κ ≥ 1`. -/
def bloodFeudAlloc (E κ : ℝ) : Unit → Tier → ℝ :=
  relocatedAlloc (areopagusCourtAlloc E) kinFeudWeights κ

/-- **Conservation of enforcement (the Furies are housed, not erased):**
At `κ = 1` (no escalation), the difference between blood-feud lower-tier enforcement and
Areopagus lower-tier enforcement equals the exact state court capacity `E`. -/
theorem oresteia_furies_integrated_not_erased (E : ℝ) :
    lowerEnforcement (bloodFeudAlloc E 1) () - lowerEnforcement (areopagusCourtAlloc E) () = E := by
  have htight : totalEnforcement (areopagusCourtAlloc E) () = E := by
    rw [totalEnforcement_eq_lower_add_state]
    unfold lowerEnforcement areopagusCourtAlloc
    ring
  have htight' : totalEnforcement (bloodFeudAlloc E 1) () = E := by
    rw [totalEnforcement_eq_lower_add_state]
    unfold lowerEnforcement bloodFeudAlloc relocatedAlloc areopagusCourtAlloc kinFeudWeights
    ring
  have hnostate : bloodFeudAlloc E 1 () .state = 0 := rfl
  exact embodied_violence_revealed (d := fun _ => E) htight htight' hnostate

/-- **Blood feud covers demand only through escalated kin enforcement:**
for any `E ≥ 0` and vendetta escalation `κ ≥ 1`, `bloodFeudAlloc E κ` has zero state
enforcement while meeting demand `E` via lower-tier force. -/
theorem bloodFeud_covers_without_court {E κ : ℝ} (hE : 0 ≤ E) (hκ : 1 ≤ κ) :
    bloodFeudAlloc E κ () .state = 0 ∧
      E ≤ totalEnforcement (bloodFeudAlloc E κ) () := by
  have hcover : E ≤ totalEnforcement (areopagusCourtAlloc E) () := by
    rw [totalEnforcement_eq_lower_add_state]
    unfold lowerEnforcement areopagusCourtAlloc
    linarith
  exact relocated_meets_demand (d := fun _ => E) kinFeudWeights_sum_one hκ hE hcover

/-- **Exact Areopagus pacification theorem:**
For positive enforcement demand `E > 0`, relocating enforcement from the kin blood feud
(`bloodFeudAlloc E κ`) to Athena's state court (`areopagusCourtAlloc E`) strictly reduces
realized violence iff `v .state < κ * v .band`. -/
theorem areopagus_reduces_violence_iff {v : Tier → ℝ} {E κ : ℝ} (hE : 0 < E) :
    realizedViolence v (areopagusCourtAlloc E) () <
        realizedViolence v (bloodFeudAlloc E κ) () ↔
      v .state < κ * v .band := by
  have h := court_relocation_reduces_violence_iff
    (v := v) (eCourt := areopagusCourtAlloc E) (w := kinFeudWeights) (κ := κ) (i := ()) hE
  rw [lowerViolenceRate_kinFeud] at h
  exact h

/-- **Breaking the vendetta multiplier strictly pacifies:**
Even if court coercion per unit enforcement equals kin coercion (`v .state ≤ v .band`),
eliminating generational retaliation escalation (`1 < κ`, `0 < v .band`, `0 < E`) ensures
the Areopagus court strictly lowers realized violence. -/
theorem areopagus_pacifies_under_vendetta_escalation {v : Tier → ℝ} {E κ : ℝ}
    (hE : 0 < E) (hvPos : 0 < v .band) (hvLe : v .state ≤ v .band) (hκ : 1 < κ) :
    realizedViolence v (areopagusCourtAlloc E) () <
      realizedViolence v (bloodFeudAlloc E κ) () := by
  rw [areopagus_reduces_violence_iff hE]
  nlinarith

/-- **Predatory-court caveat:** if a corrupt state court's violence per unit enforcement
exceeds the escalated kin-feud rate (`κ * v .band < v .state`), state monopolization
strictly increases violence instead of reducing it. -/
theorem predatory_court_increases_violence {v : Tier → ℝ} {E κ : ℝ}
    (hE : 0 < E) (hpred : κ * v .band < v .state) :
    realizedViolence v (bloodFeudAlloc E κ) () <
      realizedViolence v (areopagusCourtAlloc E) () := by
  have h := violence_falls_iff
    (v := v) (e := areopagusCourtAlloc E) (w := kinFeudWeights) (κ := κ) (i := ()) hE
  rw [lowerViolenceRate_kinFeud] at h
  exact h.mpr hpred

end

end FortyTwo.Literature.Oresteia
