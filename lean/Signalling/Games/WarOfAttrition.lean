/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.MeanValue

set_option linter.unusedSectionVars false

/-!
# The war of attrition: the exponential strategy and full dissipation

Two contestants compete for a prize `V > 0`. Each chooses how long to persist; persisting costs
`c > 0` per unit time. The one who persists longer takes the prize; both pay for the time until
the first one quits. A mixed strategy is described by its survival function `G`: `G t` is the
probability that the opponent is still in at time `t`.

Against an opponent with continuous survival function `G` (`G 0 = 1`, no atoms), planning to
quit at `t` earns (`pay`)

  `V (1 - G t) - c ∫₀ᵗ G`:

the prize when the opponent has quit first, less the cost `c · E[min(T, t)]`, and
`E[min(T, t)] = ∫₀ᵗ G`. This formula is the definition used here; its derivation from the
distribution of `T` (an integration by parts) is not formalised.

* `exp_equalizer` (BRIDGE): against the exponential survival function `G t = exp (-(c/V) t)`
  every persistence time earns `0`.
* `expected_payoff_zero` (BRIDGE): so does every mixed strategy, in particular the exponential
  strategy against itself. The prize is fully dissipated in costs.
* `equalizer_unique` (BRIDGE, Bishop–Cannings): a continuous survival function against which
  every persistence time earns the same payoff (necessarily `pay 0 = 0`) is the exponential
  one. So the exponential is the only candidate for a symmetric mixed equilibrium among
  continuous survival functions.
* `exp_mean` (PROVED): the exponential persistence time has mean `V / c`.
* `beats_pure_mutant` (PROVED-WEAKER: pure-time mutants only): stability against every pure-time mutant `s ≥ 0`: the
  exponential strategy does strictly better against `s` than `s` does against itself (the tie
  at `s` splits the prize), `V (2 e^{-cs/V} - 1) > V/2 - c s`.

Scope (PROVED-WEAKER for the ESS claim): stability against mixed mutants (Bishop–Cannings'
full ESS theorem) is not formalised; nor is the claim that an equilibrium strategy must be
atomless.

Contrast. In an all-pay auction for the same prize, bids are paid in full and the symmetric
equilibrium also dissipates the rent. The war of attrition is the timed version: the loser
pays only up to the moment of quitting, and the winner pays the loser's time, not its own
plan; the dissipation is the same.

## References
* J. Maynard Smith, *The theory of games and the evolution of animal conflicts*, Journal of
  Theoretical Biology 47 (1974), 209–221.
* D. T. Bishop & C. Cannings, *A generalized war of attrition*, Journal of Theoretical
  Biology 70 (1978), 85–124. [verify: volume and pages]
-/

open Real Set MeasureTheory intervalIntegral

namespace Unification.Signalling.GameTheory.WarOfAttrition

noncomputable section

/-- DEFINITION. Payoff of persisting until `t` against an opponent with continuous survival
function `G`. -/
def pay (V c : ℝ) (G : ℝ → ℝ) (t : ℝ) : ℝ := V * (1 - G t) - c * ∫ s in (0 : ℝ)..t, G s

/-- DEFINITION. The exponential survival function with rate `c / V`. -/
def expG (V c : ℝ) (t : ℝ) : ℝ := exp (-(c / V) * t)

/-- PROVED. Auxiliary step. -/
theorem integral_expG {V c : ℝ} (hV : 0 < V) (hc : 0 < c) (t : ℝ) :
    ∫ s in (0 : ℝ)..t, expG V c s = (V / c) * (1 - expG V c t) := by
  have hl : c / V ≠ 0 := (div_pos hc hV).ne'
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) t,
      HasDerivAt (fun s => -(V / c) * exp (-(c / V) * s)) (expG V c x) x := by
    intro x _
    have h1 : HasDerivAt (fun s => -(c / V) * s) (-(c / V)) x := by
      simpa using (hasDerivAt_id x).const_mul (-(c / V))
    have h2 := (h1.exp).const_mul (-(V / c))
    convert h2 using 1
    unfold expG
    field_simp
  rw [integral_eq_sub_of_hasDerivAt hderiv]
  · unfold expG; simp; ring
  · apply Continuous.intervalIntegrable
    unfold expG; fun_prop

/-- BRIDGE (Maynard Smith 1974). Against the exponential strategy every persistence time earns `0`. -/
theorem exp_equalizer {V c : ℝ} (hV : 0 < V) (hc : 0 < c) (t : ℝ) :
    pay V c (expG V c) t = 0 := by
  unfold pay
  rw [integral_expG hV hc]
  field_simp
  ring

/-- BRIDGE (Maynard Smith 1974). Every mixed strategy `μ` over persistence times earns `0` against the exponential
strategy; in particular the exponential strategy against itself. Full rent dissipation. -/
theorem expected_payoff_zero {V c : ℝ} (hV : 0 < V) (hc : 0 < c) (μ : Measure ℝ) :
    ∫ t, pay V c (expG V c) t ∂μ = 0 := by
  simp [exp_equalizer hV hc]

/-- PROVED. The exponential persistence time has mean `∫₀^∞ G = V / c`. -/
theorem exp_mean {V c : ℝ} (hV : 0 < V) (hc : 0 < c) :
    ∫ t in Ioi (0 : ℝ), expG V c t = V / c := by
  unfold expG
  rw [integral_exp_mul_Ioi (by have := div_pos hc hV; linarith) 0]
  simp

/-- BRIDGE (Bishop & Cannings 1978 [verify: which paper carries the uniqueness step]). If `G` is continuous with `G 0 = 1` and every
persistence time `t ≥ 0` earns the same payoff against `G`, then `G` is the exponential
survival function with rate `c / V` on `[0, ∞)`. (The common payoff is `pay 0 = 0`.) -/
theorem equalizer_unique {V c : ℝ} (hV : 0 < V) (hc : 0 < c) {G : ℝ → ℝ} (hG : Continuous G)
    (h0 : G 0 = 1) (heq : ∀ t, 0 ≤ t → pay V c G t = pay V c G 0) :
    ∀ t, 0 ≤ t → G t = expG V c t := by
  set l := c / V with hl
  have hl0 : 0 < l := div_pos hc hV
  -- `H` agrees with `G` on `[0, ∞)` and is differentiable everywhere.
  set H : ℝ → ℝ := fun t => 1 - l * ∫ s in (0 : ℝ)..t, G s with hH
  have hGH : ∀ t, 0 ≤ t → G t = H t := by
    intro t ht
    have := heq t ht
    simp only [pay, h0, sub_self, mul_zero, integral_same] at this
    simp only [hH, hl]
    field_simp
    linarith
  have hHd : ∀ x, HasDerivAt H (-l * G x) x := by
    intro x
    have := (hG.integral_hasStrictDerivAt 0 x).hasDerivAt
    have := (this.const_mul l).const_sub 1
    simpa [hH, neg_mul] using this
  -- `f = H · exp(l t)` has zero derivative on `[0, ∞)`.
  set f : ℝ → ℝ := fun t => H t * exp (l * t) with hf
  have hfd : ∀ x, HasDerivAt f (l * exp (l * x) * (H x - G x)) x := by
    intro x
    have he : HasDerivAt (fun t => exp (l * t)) (exp (l * x) * l) x := by
      have := ((hasDerivAt_id x).const_mul l).exp
      simpa [mul_comm] using this
    convert (hHd x).mul he using 1
    ring
  intro t ht
  have hconst := constant_of_has_deriv_right_zero (f := f) (a := 0) (b := t)
    (fun x _ => (hfd x).continuousAt.continuousWithinAt)
    (fun x hx => by
      have := (hfd x).hasDerivWithinAt (s := Ici x)
      rwa [← hGH x hx.1, sub_self, mul_zero] at this) t ⟨ht, le_rfl⟩
  simp only [hf, hH, integral_same, mul_zero, sub_zero, exp_zero, mul_one] at hconst
  rw [hGH t ht]
  unfold expG
  have hpos := exp_pos (l * t)
  have : H t = exp (-(l * t)) := by
    rw [exp_neg]
    field_simp
    simpa [hH] using hconst
  rw [this, hl]
  ring_nf

/-- PROVED. The tangent bound at `log 2`: `2 e^{-u} ≥ 1 - u + log 2`. -/
theorem two_exp_neg_ge (u : ℝ) : 1 - u + log 2 ≤ 2 * exp (-u) := by
  have h := add_one_le_exp (log 2 - u)
  rw [exp_sub, exp_log (by norm_num : (0 : ℝ) < 2)] at h
  rw [exp_neg]
  have := exp_pos u
  rw [div_eq_mul_inv] at h
  linarith

/-- PROVED-WEAKER (the Bishop & Cannings 1978 ESS condition [verify], against pure-time mutants only). Stability against pure-time mutants. A mutant that always persists exactly `s` earns `V/2 - c s` against itself (a tie splits the prize) and the exponential strategy earns
`V G(s) - c ∫₀ˢ G` against it; the latter is strictly larger. Only `s ≥ 0` is a persistence
time; the inequality is stated, and holds, for every real `s`, and for `s < 0` it is algebra with
no game reading. -/
theorem beats_pure_mutant {V c : ℝ} (hV : 0 < V) (hc : 0 < c) (s : ℝ) :
    V / 2 - c * s < V * expG V c s - c * ∫ x in (0 : ℝ)..s, expG V c x := by
  rw [integral_expG hV hc]
  set u := (c / V) * s with hu
  have hexp : expG V c s = exp (-u) := by unfold expG; rw [hu]; ring_nf
  have hcs : c * s = V * u := by rw [hu]; field_simp
  rw [hexp, hcs]
  have hb := two_exp_neg_ge u
  have hl2 := Real.log_two_gt_d9
  have h3 : c * (V / c * (1 - exp (-u))) = V * (1 - exp (-u)) := by field_simp
  rw [h3]
  have key : 1 / 2 - u < 2 * exp (-u) - 1 := by norm_num at hl2; linarith
  have : V * (1 / 2 - u) < V * (2 * exp (-u) - 1) := mul_lt_mul_of_pos_left key hV
  linarith

end

end Unification.Signalling.GameTheory.WarOfAttrition

#print axioms Unification.Signalling.GameTheory.WarOfAttrition.exp_equalizer
#print axioms Unification.Signalling.GameTheory.WarOfAttrition.expected_payoff_zero
#print axioms Unification.Signalling.GameTheory.WarOfAttrition.exp_mean
#print axioms Unification.Signalling.GameTheory.WarOfAttrition.equalizer_unique
#print axioms Unification.Signalling.GameTheory.WarOfAttrition.beats_pure_mutant
