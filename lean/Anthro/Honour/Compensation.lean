/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Anthro.Honour.Feud

/-!
# Compensation tariffs as a shared code (wergild, blood money)

A killing (or another offence) has happened. The victim's kin can retaliate, starting or
continuing a feud, or accept a payment `t` from the offender's kin. A tariff fixes `t` in
advance for each kind of offence: a code that both sides, and everyone else, know.

Stylised model. Retaliation is worth `v` to the victim's kin. A feud has expected length
`ℓ = 1/(1 - ρ)` killings (`Feud.expected_length`), and each killing costs the victim's kin
`c_V` and the offender's kin `c_O` in expectation. So the victim's kin's net value of retaliation
is `R = v - c_V·ℓ`, and the offender's kin's expected feud cost is `F = c_O·ℓ`.

## Results

* `settles_iff`: the payment `t` is accepted by the victim's kin and preferred to the feud by the
  offender's kin iff `R ≤ t ≤ F`.
* `window_nonempty_iff`: some tariff settles iff `v ≤ (c_V + c_O)·ℓ`: the total expected feud
  cost to both sides is at least the value of retaliation.
* `window_nonempty_iff_rho`: the same with `ℓ = 1/(1-ρ)`; `window_grows`: a larger answering
  probability `ρ` can only open the window.
* `common_tariff_iff`: one tariff settles every dispute in a finite nonempty set iff every
  dispute's `R` is at most every dispute's `F`; then `max R` works.
-/

namespace Unification.Anthro.Honour.Compensation

open Finset

noncomputable section

/-- The victim's kin accept `t`; the offender's kin prefer paying `t` to the feud. -/
def Settles (R F t : ℝ) : Prop := R ≤ t ∧ t ≤ F

theorem settles_iff (R F t : ℝ) : Settles R F t ↔ R ≤ t ∧ t ≤ F := Iff.rfl

/-- **The settlement window is nonempty iff total feud cost covers the value of retaliation.** -/
theorem window_nonempty_iff (v cV cO ℓ : ℝ) :
    (∃ t, Settles (v - cV * ℓ) (cO * ℓ) t) ↔ v ≤ (cV + cO) * ℓ := by
  constructor
  · rintro ⟨t, h1, h2⟩; linarith
  · intro h; exact ⟨cO * ℓ, by linarith, le_rfl⟩

/-- The same with `ℓ = 1/(1-ρ)`, `ρ < 1`: nonempty iff `v·(1-ρ) ≤ c_V + c_O`. -/
theorem window_nonempty_iff_rho {v cV cO ρ : ℝ} (hρ : ρ < 1) :
    (∃ t, Settles (v - cV * (1 / (1 - ρ))) (cO * (1 / (1 - ρ))) t) ↔ v * (1 - ρ) ≤ cV + cO := by
  rw [window_nonempty_iff, ← mul_div_assoc, mul_one, le_div_iff₀ (by linarith)]

/-- **A feud more likely to be answered can only open the window** (`v ≥ 0`). -/
theorem window_grows {v cV cO ρ ρ' : ℝ} (hv : 0 ≤ v) (hρρ : ρ ≤ ρ') (hρ' : ρ' < 1)
    (h : ∃ t, Settles (v - cV * (1 / (1 - ρ))) (cO * (1 / (1 - ρ))) t) :
    ∃ t, Settles (v - cV * (1 / (1 - ρ'))) (cO * (1 / (1 - ρ'))) t := by
  rw [window_nonempty_iff_rho (lt_of_le_of_lt hρρ hρ')] at h
  rw [window_nonempty_iff_rho hρ']
  nlinarith

/-- **A common tariff.** For a finite nonempty set `S` of disputes, one payment settles all of
them iff every `R i` is at most every `F j`. -/
theorem common_tariff_iff {ι : Type*} {S : Finset ι} (hS : S.Nonempty) (R F : ι → ℝ) :
    (∃ t, ∀ i ∈ S, Settles (R i) (F i) t) ↔ ∀ i ∈ S, ∀ j ∈ S, R i ≤ F j := by
  constructor
  · rintro ⟨t, ht⟩ i hi j hj
    exact (ht i hi).1.trans (ht j hj).2
  · intro h
    refine ⟨S.sup' hS R, fun i hi => ⟨le_sup' R hi, ?_⟩⟩
    exact (sup'_le_iff hS R).2 fun k hk => h k hk i hi

end

end Unification.Anthro.Honour.Compensation


open Lean in
run_cmd do
  let declarations := (← getEnv).constants.foldStage2
    (fun names name _ => names.push name) (#[] : Array Name)
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut used : Array Name := #[]
  for name in declarations do
    let axioms ← collectAxioms name
    let unexpected := axioms.filter fun axiomName => !allowed.contains axiomName
    unless unexpected.isEmpty do
      throwError "collectAxioms {name}: unexpected axioms {unexpected.toList}"
    for axiomName in axioms do
      unless used.contains axiomName do
        used := used.push axiomName
  let found := allowed.filter used.contains
  logInfo m!"Lean.collectAxioms: {declarations.size} declarations, axioms {found.toList}, 0 unexpected"
