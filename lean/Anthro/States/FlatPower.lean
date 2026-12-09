/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Anthro.Power.ReverseDominance

/-!
# A flat measure of power is not a flat order of power

Egalitarian bands, in C. Boehm's account (`Anthro.Power.ReverseDominance`), suppress *dominance
displays*: bragging, bullying, attempts to command. That is what an observer measures: who wins
open contests, who gives orders. It does not follow that everyone has equal influence.

Each person `i` has two coordinates of status:

* `d i`: dominance display (what the person would show if unchecked), the measured coordinate;
* `f i`: influence (persuasion, reputation, being listened to), not capped by anyone.

A coalition that forms (premise `hcoord` of `egalitarian_iff`) caps displays at a level `c` that
does not exceed anyone's display. Measured displays are `min (d i) c` if it forms and `d i` if not
(`shown`).

## Results

* `displays_flat_iff_responds`: if displays are not already all equal, measured displays are flat
  iff the coalition responds.
* `displays_flat_iff_stable`: under the coordination premise, measured displays are flat iff
  `kmin ≤ n` and `c ≤ g`, the exact condition for a stable suppressing coalition.
* The influence coordinate is never touched by the coalition, so its order is the same whether
  or not the coalition forms. This holds **by construction** (`shown` reads only `d`): it is the
  model's NAMED PREMISE that the coalition caps one coordinate only, not a result.
* `influence_order_not_identifiable`: among societies whose displays track influence (`Tracks`),
  when the coalition responds **no** rule that reads the measured displays can recover the
  influence order between two people: two such societies with opposite influence orders produce
  identical measurements.
* `influence_order_identifiable_without_coalition`: for the same societies, if no coalition forms,
  comparing measured displays recovers the order exactly. So it is the coalition, not the absence
  of an influence order, that makes the measure flat.

This is the power-side companion of the life-history statement that a flat measure does not
imply a flat order.
-/

namespace Unification.Anthro.States.FlatPower

open Unification.Anthro.Power.ReverseDominance

variable {ι : Type*}

open Classical in
/-- Measured displays: capped at `c` if the coalition responds. -/
noncomputable def shown (responds : Prop) (c : ℝ) (d : ι → ℝ) (i : ι) : ℝ :=
  if responds then min (d i) c else d i

/-- All measured values equal. -/
def Flat (D : ι → ℝ) : Prop := ∀ i j, D i = D j

/-- **Displays are flat iff the coalition responds** (given `c ≤ d i` for all `i` and displays not
already all equal). -/
theorem displays_flat_iff_responds {responds : Prop} {c : ℝ} {d : ι → ℝ} (hc : ∀ i, c ≤ d i)
    (hvar : ∃ i j, d i ≠ d j) : Flat (shown responds c d) ↔ responds := by
  unfold Flat shown
  by_cases h : responds
  · simp [h, min_eq_right (hc _)]
  · simp only [h, ↓reduceIte, iff_false]
    intro hflat
    obtain ⟨i, j, hij⟩ := hvar
    exact hij (hflat i j)

/-- **Flat displays iff a stable suppressing coalition exists** (premise `hcoord`; `E ≥ 0`,
`e > 0`, cost `c₀ > 0` as in `stable_winning_iff`). -/
theorem displays_flat_iff_stable (p : Params) (hE : 0 ≤ p.E) (he : 0 < p.e) (hc₀ : 0 < p.c)
    {responds : Prop} (hcoord : responds ↔ ∃ k, Winning p.E p.e k ∧ Stable p k)
    {c : ℝ} {d : ι → ℝ} (hc : ∀ i, c ≤ d i) (hvar : ∃ i j, d i ≠ d j) :
    Flat (shown responds c d) ↔ kmin p.E p.e ≤ p.n ∧ p.c ≤ p.g := by
  rw [displays_flat_iff_responds hc hvar, hcoord, stable_winning_iff p hE he hc₀]

/-- Displays track influence: one person out-displays another iff they have more influence. -/
def Tracks (d f : ι → ℝ) : Prop := ∀ i j, d i < d j ↔ f i < f j

/-- **With the coalition, the influence order cannot be read from the measurements.** Suppose the
coalition responds and caps at `c`. For two distinct people `a ≠ b`, no rule `R` reading the
measured displays decides `f a < f b` correctly for every society whose displays are at least
`c` and track influence. -/
theorem influence_order_not_identifiable {responds : Prop} (hr : responds) (c : ℝ) {a b : ι}
    (hab : a ≠ b) :
    ¬ ∃ R : (ι → ℝ) → Prop, ∀ d f : ι → ℝ, (∀ i, c ≤ d i) → Tracks d f →
      (R (shown responds c d) ↔ f a < f b) := by
  classical
  rintro ⟨R, hR⟩
  let f₁ : ι → ℝ := fun i => if i = b then 1 else 0
  let f₂ : ι → ℝ := fun i => if i = a then 1 else 0
  let d₁ : ι → ℝ := fun i => c + f₁ i
  let d₂ : ι → ℝ := fun i => c + f₂ i
  have hpos₁ : ∀ i, c ≤ d₁ i := fun i => by simp only [d₁, f₁]; split_ifs <;> linarith
  have hpos₂ : ∀ i, c ≤ d₂ i := fun i => by simp only [d₂, f₂]; split_ifs <;> linarith
  have htr₁ : Tracks d₁ f₁ := fun i j => by simp only [d₁]; constructor <;> intro h <;> linarith
  have htr₂ : Tracks d₂ f₂ := fun i j => by simp only [d₂]; constructor <;> intro h <;> linarith
  have hsame : shown responds c d₁ = shown responds c d₂ := by
    funext i
    simp only [shown, hr, ↓reduceIte, min_eq_right (hpos₁ i), min_eq_right (hpos₂ i)]
  have h1 := hR d₁ f₁ hpos₁ htr₁
  have h2 := hR d₂ f₂ hpos₂ htr₂
  have hf₁ : f₁ a < f₁ b := by simp [f₁, hab]
  have hf₂ : ¬ f₂ a < f₂ b := by simp [f₂, Ne.symm hab]
  rw [hsame] at h1
  exact hf₂ (h2.1 (h1.2 hf₁))

/-- **Without the coalition, the same measurements reveal the order.** If no coalition forms, for
every society whose displays track influence, comparing measured displays decides `f a < f b`
correctly. -/
theorem influence_order_identifiable_without_coalition {responds : Prop} (hr : ¬ responds)
    (c : ℝ) {d f : ι → ℝ} (htr : Tracks d f) (a b : ι) :
    shown responds c d a < shown responds c d b ↔ f a < f b := by
  unfold shown
  simp only [hr, ↓reduceIte]
  exact htr a b

end Unification.Anthro.States.FlatPower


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
