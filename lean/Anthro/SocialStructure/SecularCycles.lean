/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Anthro.SocialStructure.StructuralDemographic

/-!
# Oscillations in the structural-demographic model for fast growth (`r > 2`)

`StructuralDemographic` shows that for `0 < r ≤ 1` every periodic orbit is a fixed point.
This module takes `r > 2`, where the discrete logistic step for commoners has a period-2
orbit (the period-doubling of the logistic map, R. M. May (1976), *Simple mathematical models
with very complicated dynamics*, Nature **261**(5560), 459–467, doi `10.1038/261459a0`).
Rescaled by `x = r P / ((1 + r) K)` the commoner step is the quadratic map
`x ↦ (1 + r) x (1 - x)` (`popStep_conjugate`), and `r > 2` is the range where that map's
coefficient exceeds 3.

## Main results

1. **Explicit population 2-cycle** (`popTwoCycle`): for `r > 2` and `K > 0` the commoner
   numbers `P± = K · (r + 2 ± √(r² - 4)) / (2r)` are distinct, positive, and swapped by one
   step.
2. **Full-model 2-cycles exist exactly on the fiscal knife edge** (`two_cycle_iff`): with
   `r > 2`, `K > 0`, `0 < δ < 1`, a state with positive commoner numbers that returns to
   itself after two steps without being fixed exists **iff** `τ · δ = σ · μ`. Over any such
   two-step return, elite numbers sum to `μ/δ` times commoner numbers, so the fiscal ledger
   can return only on that knife edge (`two_periodic_forces_balance`).
3. **Oscillation with fiscal drift** (`oscillation_fisc_drift`, `oscillation_fiscal_crisis`):
   off the knife edge the commoner and elite numbers still oscillate with period 2, while the
   reserve changes by the same amount `Δ = (P₊ + P₋)(τ - σμ/δ)` every two steps; if
   `τ · δ < σ · μ` the reserve goes negative.

## What this does and does not show

The oscillation is a property of the commoner growth step alone (fast growth overshooting
carrying capacity), with elite numbers and the ledger following it. It is not the
secular cycle of structural-demographic theory, in which state breakdown feeds back to cut
population and elites over generations; that feedback is absent from the model, and a cycle
produced by it remains THESIS. Stability of the 2-cycle (which for the logistic map holds
only on a range of `r`) is not proved here.
-/

namespace Unification.Anthro.SocialStructure.StructuralDemographic

noncomputable section

/-- The commoner step alone. DEFINITION. -/
def popStep (r K P : ℝ) : ℝ := P + r * P * (1 - P / K)

lemma step_pop (p : Params) (x : State) : (step p x).pop = popStep p.r p.K x.pop := rfl

/-- Rescaling `x = r P / ((1 + r) K)` turns the commoner step into `x ↦ (1 + r) x (1 - x)`. -/
theorem popStep_conjugate {r K : ℝ} (hr : 1 + r ≠ 0) (hK : K ≠ 0) (P : ℝ) :
    r * popStep r K P / ((1 + r) * K) =
      (1 + r) * (r * P / ((1 + r) * K)) * (1 - r * P / ((1 + r) * K)) := by
  unfold popStep
  field_simp
  ring

/-- The two points of the commoner 2-cycle, `K · (r + 2 ± √(r² - 4)) / (2r)`. DEFINITION. -/
def popPlus (r K : ℝ) : ℝ := K * (r + 2 + Real.sqrt (r ^ 2 - 4)) / (2 * r)
/-- See `popPlus`. DEFINITION. -/
def popMinus (r K : ℝ) : ℝ := K * (r + 2 - Real.sqrt (r ^ 2 - 4)) / (2 * r)

/-- BRIDGE (the logistic period-2 orbit, in this model's coordinates).
**Explicit population 2-cycle.** For `r > 2` and `K > 0`, `P₊ ≠ P₋`, both are positive,
and one commoner step sends each to the other. -/
theorem popTwoCycle {r K : ℝ} (hr : 2 < r) (hK : 0 < K) :
    popMinus r K < popPlus r K ∧ 0 < popMinus r K ∧
      popStep r K (popPlus r K) = popMinus r K ∧ popStep r K (popMinus r K) = popPlus r K := by
  set s := Real.sqrt (r ^ 2 - 4) with hs_def
  have hs2 : s ^ 2 = r ^ 2 - 4 := Real.sq_sqrt (by nlinarith)
  have hs0 : 0 < s := Real.sqrt_pos.mpr (by nlinarith)
  have hr0 : 0 < r := by linarith
  have hslt : s < r + 2 := by nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold popPlus popMinus
    apply div_lt_div_of_pos_right _ (by positivity)
    nlinarith
  · unfold popMinus
    apply div_pos (mul_pos hK (by linarith)) (by positivity)
  · have h : popStep r K (popPlus r K) - popMinus r K = K * (r ^ 2 - 4 - s ^ 2) / (4 * r) := by
      unfold popStep popPlus popMinus; field_simp; ring
    rw [hs2, sub_self, mul_zero, zero_div, sub_eq_zero] at h
    exact h
  · have h : popStep r K (popMinus r K) - popPlus r K = K * (r ^ 2 - 4 - s ^ 2) / (4 * r) := by
      unfold popStep popPlus popMinus; field_simp; ring
    rw [hs2, sub_self, mul_zero, zero_div, sub_eq_zero] at h
    exact h

/-- Over any two-step return, the fiscal ledger returns only if `τ · δ = σ · μ` (given
positive commoner numbers along the way). -/
theorem two_periodic_forces_balance (p : Params) (x : State)
    (h2 : step p (step p x) = x) (hpos : 0 < x.pop + (step p x).pop) :
    p.τ * p.δ = p.σ * p.μ := by
  have hE := congrArg State.elite h2
  have hF := congrArg State.fisc h2
  simp only [step] at hE hF
  set S := x.pop + (step p x).pop
  have hSdef : S = x.pop + (x.pop + p.r * x.pop * (1 - x.pop / p.K)) := rfl
  -- elites over the two steps: δ (E₀ + E₁) = μ S
  have hsumE : p.δ * (x.elite + ((1 - p.δ) * x.elite + p.μ * x.pop)) = p.μ * S := by
    rw [hSdef]; linarith
  -- ledger over the two steps: τ S = σ (E₀ + E₁)
  have hsumF : p.τ * S = p.σ * (x.elite + ((1 - p.δ) * x.elite + p.μ * x.pop)) := by
    rw [hSdef]; linarith
  have : (p.τ * p.δ - p.σ * p.μ) * S = 0 := by
    linear_combination p.δ * hsumF + p.σ * hsumE
  rcases mul_eq_zero.mp this with h | h
  · linarith
  · exact absurd h hpos.ne'

/-- Elite number at the `P₊` phase of the period-2 oscillation:
`E₊ = μ((1 - δ)P₊ + P₋) / (δ(2 - δ))`. DEFINITION. -/
def eliteTwo (p : Params) : ℝ :=
  p.μ * ((1 - p.δ) * popPlus p.r p.K + popMinus p.r p.K) / (p.δ * (2 - p.δ))

/-- The period-2 state at the `P₊` phase with reserve `F`. DEFINITION. -/
def twoState (p : Params) (F : ℝ) : State := ⟨popPlus p.r p.K, eliteTwo p, F⟩

/-- Two steps from the period-2 state: commoners and elites return, and the reserve changes by
`Δ = (P₊ + P₋)(τ - σμ/δ)`. -/
theorem twoState_step_step (p : Params) (hr : 2 < p.r) (hK : 0 < p.K) (hδ0 : 0 < p.δ)
    (hδ1 : p.δ < 1) (F : ℝ) :
    step p (step p (twoState p F)) =
      twoState p (F + (popPlus p.r p.K + popMinus p.r p.K) * (p.τ - p.σ * p.μ / p.δ)) := by
  obtain ⟨-, -, h1, h2⟩ := popTwoCycle hr hK
  have hd : p.δ * (2 - p.δ) ≠ 0 := by
    have : 0 < 2 - p.δ := by linarith
    positivity
  have hδ : p.δ ≠ 0 := hδ0.ne'
  have h2d : 2 - p.δ ≠ 0 := by linarith
  ext
  · change popStep p.r p.K (popStep p.r p.K (popPlus p.r p.K)) = popPlus p.r p.K
    rw [h1, h2]
  · simp only [step, twoState]
    rw [← popStep, h1]
    unfold eliteTwo
    field_simp
    ring
  · simp only [step, twoState]
    rw [← popStep, h1]
    unfold eliteTwo
    field_simp
    ring

/-- **Full-model 2-cycles exist exactly on the fiscal knife edge.** For `r > 2`, `K > 0`,
`0 < δ < 1`: there is a state with positive commoner numbers that returns to itself after two
steps without being a fixed point iff `τ · δ = σ · μ`. -/
theorem two_cycle_iff (p : Params) (hr : 2 < p.r) (hK : 0 < p.K) (hδ0 : 0 < p.δ)
    (hδ1 : p.δ < 1) :
    (∃ x : State, step p (step p x) = x ∧ step p x ≠ x ∧ 0 < x.pop ∧ 0 < (step p x).pop) ↔
      p.τ * p.δ = p.σ * p.μ := by
  constructor
  · rintro ⟨x, h2, -, hp0, hp1⟩
    exact two_periodic_forces_balance p x h2 (by linarith)
  · intro hbal
    obtain ⟨hlt, hmpos, h1, -⟩ := popTwoCycle hr hK
    have hzero : (popPlus p.r p.K + popMinus p.r p.K) * (p.τ - p.σ * p.μ / p.δ) = 0 := by
      have : p.τ - p.σ * p.μ / p.δ = 0 := by
        rw [← hbal]; field_simp; ring
      rw [this, mul_zero]
    refine ⟨twoState p 0, ?_, ?_, ?_, ?_⟩
    · rw [twoState_step_step p hr hK hδ0 hδ1, hzero, add_zero]
    · intro h
      have := congrArg State.pop h
      simp only [twoState] at this
      rw [step_pop, h1] at this
      linarith
    · simp only [twoState]; linarith
    · rw [step_pop]; simp only [twoState]; rw [h1]; exact hmpos

/-- **Oscillation with fiscal drift.** From the period-2 state, after `2n` steps commoners and
elites are back where they started and the reserve has changed by `n · Δ`. -/
theorem oscillation_fisc_drift (p : Params) (hr : 2 < p.r) (hK : 0 < p.K) (hδ0 : 0 < p.δ)
    (hδ1 : p.δ < 1) (F : ℝ) (n : ℕ) :
    orbit p (twoState p F) (2 * n) =
      twoState p (F + n * ((popPlus p.r p.K + popMinus p.r p.K) * (p.τ - p.σ * p.μ / p.δ))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, orbit_succ, orbit_succ, ih,
      twoState_step_step p hr hK hδ0 hδ1]
    congr 1
    push_cast
    ring

/-- **The oscillation does not rescue the ledger.** If `τ · δ < σ · μ`, the reserve of the
period-2 oscillation becomes negative, whatever its initial value. -/
theorem oscillation_fiscal_crisis (p : Params) (hr : 2 < p.r) (hK : 0 < p.K) (hδ0 : 0 < p.δ)
    (hδ1 : p.δ < 1) (himb : p.τ * p.δ < p.σ * p.μ) (F : ℝ) :
    ∃ t, (orbit p (twoState p F) t).fisc < 0 := by
  obtain ⟨hlt, hmpos, -, -⟩ := popTwoCycle hr hK
  set Δ := (popPlus p.r p.K + popMinus p.r p.K) * (p.τ - p.σ * p.μ / p.δ) with hΔ
  have hneg : Δ < 0 := by
    apply mul_neg_of_pos_of_neg (by linarith)
    rw [sub_neg, lt_div_iff₀ hδ0]
    linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (F / (-Δ))
  refine ⟨2 * n, ?_⟩
  rw [oscillation_fisc_drift p hr hK hδ0 hδ1]
  simp only [twoState]
  rw [div_lt_iff₀ (by linarith)] at hn
  nlinarith

end

end Unification.Anthro.SocialStructure.StructuralDemographic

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
