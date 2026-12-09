/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Tactic

/-!
# Believed monitoring as cheap enforcement (stylised)

In the spirit of D. D. P. Johnson and J. M. Bering (2006), "Hand of God, mind of man: punishment
and cognition in the evolution of cooperation", *Evolutionary Psychology* 4(1), doi 10.1177/147470490600400119;
the deterrence condition is G. S. Becker (1968), "Crime and punishment: an economic approach",
*Journal of Political Economy* 76(2):169–217, doi 10.1086/259394. Only the incentive structure is
modelled.

A person can take a gain `G` by breaking a rule. Officials (persons) detect a breach with
probability `p` and impose a sanction `f > 0`. The person also believes, on top of that, that a
breach is detected with probability `p_b` (by an unseen watcher), with the same sanction.

## Results

* `comply_iff`: the person complies iff `(p + p_b)·f ≥ G`, i.e. iff `p ≥ G/f - p_b`. With
  `p_b = 0` this is Becker's deterrence condition (BRIDGE).
* `substitution`: belief substitutes for paid monitoring one-for-one: moving `δ` of detection
  probability from officials to belief leaves the compliance decision unchanged.
* `minPaid_least`: the least paid detection probability that secures compliance is
  `max 0 (G/f - p_b)`; `belief_alone`: if `p_b·f ≥ G` none is needed.
* `monitoring_saving`: at cost `m` per unit of paid detection, belief saves exactly
  `m·min(p_b, G/f)` (for `0 ≤ G`).
* `belief_as_internal_cost`: the condition is `G - p_b·f ≤ p·f`: belief acts exactly as an
  internal cost `h = p_b·f` subtracted from the gain, which is the form of the compliance
  condition in `Anthro/Culture/Internalisation.lean` (`Comply`, not imported here).

Readings (that belief in watching gods lowers the cost of
enforcing cooperation among strangers) are THESIS.
-/

namespace Unification.Anthro.Ritual.BelievedMonitoring

noncomputable section

/-- The person complies: expected sanction at least the gain. -/
def Comply (p pb f G : ℝ) : Prop := G ≤ (p + pb) * f

/-- **Compliance condition.** -/
theorem comply_iff {p pb f G : ℝ} (hf : 0 < f) : Comply p pb f G ↔ G / f - pb ≤ p := by
  unfold Comply
  rw [sub_le_iff_le_add, div_le_iff₀ hf]

/-- **Becker's deterrence condition** (`p_b = 0`). -/
theorem becker {p f G : ℝ} : Comply p 0 f G ↔ G ≤ p * f := by
  unfold Comply; rw [add_zero]

/-- **One-for-one substitution.** -/
theorem substitution (p pb f G δ : ℝ) : Comply p pb f G ↔ Comply (p - δ) (pb + δ) f G := by
  unfold Comply; ring_nf

/-- Least paid detection probability securing compliance. -/
def minPaid (pb f G : ℝ) : ℝ := max 0 (G / f - pb)

/-- **`minPaid` is the least non-negative paid detection that secures compliance.** -/
theorem minPaid_least {pb f G : ℝ} (hf : 0 < f) :
    Comply (minPaid pb f G) pb f G ∧ 0 ≤ minPaid pb f G ∧
      ∀ p, 0 ≤ p → Comply p pb f G → minPaid pb f G ≤ p := by
  refine ⟨(comply_iff hf).2 (le_max_right _ _), le_max_left _ _, fun p hp h => ?_⟩
  exact max_le hp ((comply_iff hf).1 h)

/-- **Belief alone suffices** when `p_b·f ≥ G`. -/
theorem belief_alone {pb f G : ℝ} (hf : 0 < f) (h : G ≤ pb * f) : minPaid pb f G = 0 := by
  unfold minPaid
  apply max_eq_left
  rw [sub_nonpos, div_le_iff₀ hf]; exact h

/-- **The saving from belief.** At cost `m` per unit of paid detection, belief `p_b` saves
exactly `m·min(p_b, G/f)` (`G ≥ 0`). -/
theorem monitoring_saving {pb f G : ℝ} (m : ℝ) (hf : 0 < f) (hG : 0 ≤ G) :
    m * minPaid 0 f G - m * minPaid pb f G = m * min pb (G / f) := by
  unfold minPaid
  have hGf : 0 ≤ G / f := div_nonneg hG hf.le
  rw [sub_zero, max_eq_right hGf, ← mul_sub]
  congr 1
  rcases le_total pb (G / f) with h | h
  · rw [min_eq_left h, max_eq_right (by linarith)]; ring
  · rw [min_eq_right h, max_eq_left (by linarith)]; ring

/-- **One-for-one in the paid monitoring needed**: raising belief by `δ` lowers the least paid
detection by exactly `δ`, while paid detection is still needed (`0 ≤ δ ≤ G/f - p_b`). -/
theorem minPaid_substitution {pb f G δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ G / f - pb) :
    minPaid (pb + δ) f G = minPaid pb f G - δ := by
  unfold minPaid
  rw [max_eq_right (by linarith), max_eq_right (by linarith)]
  ring

/-- **Belief as an internal cost**: compliance iff `G - p_b·f ≤ p·f`. -/
theorem belief_as_internal_cost (p pb f G : ℝ) : Comply p pb f G ↔ G - pb * f ≤ p * f := by
  unfold Comply; constructor <;> intro h <;> linarith

end

end Unification.Anthro.Ritual.BelievedMonitoring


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
