/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-!
# Feud length, and what compensation does to it

Two lineages are in a feud. Each killing is answered by a retaliatory killing with probability
`ρ ∈ [0, 1]`, independently of the past (NAMED PREMISE: a constant answering probability). So
the feud has length `n + 1` (killings) with probability `ρ^n·(1 - ρ)`.

A compensation option (wergild, blood money): after each killing, independently, the two sides
settle with probability `w ∈ [0, 1]` before any retaliation; the cycle then continues with
probability `ρ·(1 - w)`.

## Results

* `finite_prob_eq_one_iff`: the probability that the feud ends after finitely many killings is
  `1` iff `ρ < 1` (it is `0` at `ρ = 1`).
* `expected_length`: for `0 ≤ ρ < 1` the expected number of killings is exactly `1/(1 - ρ)`
  (as the sum `∑ (n+1)·ρ^n·(1-ρ)`).
* `wergild_expected_length`: with compensation the expected length is `1/(1 - ρ(1 - w))`.
* `wergild_finite`: with `w > 0`, the feud ends almost surely even when `ρ = 1`.
* `wergild_shortens_iff`: for `ρ < 1`, compensation strictly shortens the expected feud iff
  `ρ > 0` and `w > 0`.
-/

namespace Unification.Anthro.Honour.Feud

noncomputable section

/-- Probability that the feud has exactly `n + 1` killings. -/
def lengthProb (ρ : ℝ) (n : ℕ) : ℝ := ρ ^ n * (1 - ρ)

/-- Probability that the feud ends after finitely many killings. -/
def finiteProb (ρ : ℝ) : ℝ := ∑' n, lengthProb ρ n

theorem hasSum_lengthProb {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) : HasSum (lengthProb ρ) 1 := by
  have := (hasSum_geometric_of_lt_one h0 h1).mul_right (1 - ρ)
  rwa [inv_mul_cancel₀ (by linarith : (1 - ρ) ≠ 0)] at this

/-- **The feud ends almost surely iff `ρ < 1`** (`0 ≤ ρ ≤ 1`). -/
theorem finite_prob_eq_one_iff {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) : finiteProb ρ = 1 ↔ ρ < 1 := by
  constructor
  · intro h
    by_contra hc
    have hρ : ρ = 1 := le_antisymm h1 (not_lt.1 hc)
    subst hρ
    simp [finiteProb, lengthProb] at h
  · intro h
    exact (hasSum_lengthProb h0 h).tsum_eq

/-- **Expected feud length** `1/(1-ρ)`, as the sum of `(n+1)·P(length = n+1)`. -/
theorem expected_length {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
    HasSum (fun n : ℕ => ((n : ℝ) + 1) * lengthProb ρ n) (1 / (1 - ρ)) := by
  have hn : ‖ρ‖ < 1 := by rw [Real.norm_eq_abs, abs_lt]; constructor <;> linarith
  have ha := (hasSum_coe_mul_geometric_of_norm_lt_one hn).mul_left (1 - ρ)
  have hb := (hasSum_geometric_of_lt_one h0 h1).mul_left (1 - ρ)
  have hsum := ha.add hb
  have hne : (1 - ρ) ≠ 0 := by linarith
  convert hsum using 1
  · funext n; unfold lengthProb; ring
  · field_simp; ring

/-- Continuation probability with compensation. -/
def contWergild (ρ w : ℝ) : ℝ := ρ * (1 - w)

theorem contWergild_bounds {ρ w : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    0 ≤ contWergild ρ w ∧ contWergild ρ w ≤ 1 := by
  unfold contWergild
  constructor
  · exact mul_nonneg h0 (by linarith)
  · nlinarith

/-- **Expected length with compensation**: `1/(1 - ρ(1-w))` whenever `ρ(1-w) < 1`. -/
theorem wergild_expected_length {ρ w : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (hlt : contWergild ρ w < 1) :
    HasSum (fun n : ℕ => ((n : ℝ) + 1) * lengthProb (contWergild ρ w) n)
      (1 / (1 - ρ * (1 - w))) :=
  expected_length (contWergild_bounds h0 h1 hw0 hw1).1 hlt

/-- **Compensation ends even a certain-retaliation feud**: with `w > 0`, `ρ ≤ 1`, the feud ends
almost surely. -/
theorem wergild_finite {ρ w : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (hw0 : 0 < w) (hw1 : w ≤ 1) :
    finiteProb (contWergild ρ w) = 1 := by
  have hb := contWergild_bounds h0 h1 hw0.le hw1
  refine (finite_prob_eq_one_iff hb.1 hb.2).2 ?_
  unfold contWergild
  nlinarith

/-- **Compensation shortens the feud iff both retaliation and settlement are possible**
(`0 ≤ ρ < 1`, `0 ≤ w ≤ 1`). -/
theorem wergild_shortens_iff {ρ w : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    1 / (1 - ρ * (1 - w)) < 1 / (1 - ρ) ↔ 0 < ρ ∧ 0 < w := by
  have ha : 0 < 1 - ρ := by linarith
  have hb : 0 < 1 - ρ * (1 - w) := by nlinarith
  rw [div_lt_div_iff₀ hb ha, one_mul, one_mul]
  constructor
  · intro h
    have : 0 < ρ * w := by nlinarith
    refine ⟨?_, ?_⟩
    · by_contra hc; push Not at hc; nlinarith
    · by_contra hc; push Not at hc; nlinarith
  · rintro ⟨hρ, hw⟩
    nlinarith [mul_pos hρ hw]

end

end Unification.Anthro.Honour.Feud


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
