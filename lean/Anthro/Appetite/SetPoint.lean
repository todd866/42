/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Set point versus settling point, stylised

Speakman et al. (2011, *Set points, settling points and some alternative models:
theoretical options to understand how genes and environments combine to regulate body
adiposity*, Disease Models & Mechanisms 4, 733–745 [verify]); Kennedy (1953, *The role of depot
fat in the hypothalamic control of food intake in the …* [title abridged], Proceedings of
the Royal Society B 140, 578–592 [verify]).

## Model (DEFINITION)

Body energy store `E` changes as `dE/dt = I(E, s) − X(E)`: intake minus expenditure. Intake
depends on the store through a satiety signal of gain `s`. An equilibrium is a zero of
`g(E) = I(E, s) − X(E)`.

General form: `g` continuous and strictly decreasing on `[a, b]` with `g(a) ≥ 0 ≥ g(b)`.
Linear form: `I = α + e − s E` (baseline intake `α`, environmental push `e` such as food
availability) and `X = c + k E` with `k > 0`. A *settling-point* model has no feedback of
the store on intake (`s = 0`). The *loop gain* is `G = s / k`.

## Main results

* `exists_unique_eq` (PROVED): under the general form there is exactly one equilibrium in
  `[a, b]`; `stable_sign` (PROVED): below it the store rises, above it the store falls.
* `eq_strictAnti_gain` (PROVED): if raising `s` strictly lowers intake at every store in
  `[a, b]`, the equilibrium falls strictly. The exact derivative below is for the linear
  form only.
* `Estar` (DEFINITION) `= (α + e − c)/(s + k)`, with `Estar_eq` (PROVED) and
  `hasDerivAt_Estar_gain` (PROVED): `dE*/ds = −E*/(s + k)`.
* `settling_shift` (PROVED): with `s = 0` the equilibrium moves by exactly `Δ = (e₂ − e₁)/k`.
  Measuring the environmental change in store units (`Δ`), as a convention, this is
  one-for-one.
* `feedback_attenuation` (PROVED): with feedback it moves by exactly `Δ / (1 + G)`.
* `trajectory_solves`, `trajectory_tendsto` (PROVED): the store approaches `E*` as
  `E* + (E₀ − E*) e^{−(s+k)t}`.
-/

namespace Anthro.Appetite.SetPoint

open Set Filter Topology Real

/-- PROVED. A continuous, strictly decreasing `g` on `[a, b]` with `g a ≥ 0 ≥ g b` has
exactly one zero in `[a, b]`. -/
theorem exists_unique_eq {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hc : ContinuousOn g (Icc a b))
    (hd : StrictAntiOn g (Icc a b)) (ha : 0 ≤ g a) (hb : g b ≤ 0) :
    ∃! E, E ∈ Icc a b ∧ g E = 0 := by
  obtain ⟨E, hE, hgE⟩ := intermediate_value_Icc' hab hc ⟨hb, ha⟩
  refine ⟨E, ⟨hE, hgE⟩, fun E' ⟨hE', hg'⟩ => ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have := hd hE' hE h; linarith
  · have := hd hE hE' h; linarith

/-- PROVED. Stability: with `g` strictly decreasing and `g E* = 0`, `g > 0` below `E*` and
`g < 0` above it, within `[a, b]`. -/
theorem stable_sign {g : ℝ → ℝ} {a b E E' : ℝ} (hd : StrictAntiOn g (Icc a b))
    (hE : E ∈ Icc a b) (h0 : g E = 0) (hE' : E' ∈ Icc a b) :
    (E' < E → 0 < g E') ∧ (E < E' → g E' < 0) := by
  constructor
  · intro h; have := hd hE' hE h; linarith
  · intro h; have := hd hE hE' h; linarith

/-- PROVED. If raising the gain from `s₁` to `s₂` strictly lowers intake at every store in
`[a, b]`,
the equilibrium falls strictly (both equilibria in `[a, b]`, `g₂` strictly decreasing). -/
theorem eq_strictAnti_gain {I : ℝ → ℝ → ℝ} {X : ℝ → ℝ} {s₁ s₂ a b E₁ E₂ : ℝ}
    (hI : ∀ E ∈ Icc a b, I E s₂ < I E s₁) (hd : StrictAntiOn (fun E => I E s₂ - X E) (Icc a b))
    (hE₁ : E₁ ∈ Icc a b) (hE₂ : E₂ ∈ Icc a b) (h₁ : I E₁ s₁ - X E₁ = 0)
    (h₂ : I E₂ s₂ - X E₂ = 0) : E₂ < E₁ := by
  by_contra hc
  push Not at hc
  have hlt : I E₁ s₂ - X E₁ < 0 := by linarith [hI E₁ hE₁]
  rcases hc.lt_or_eq with h | h
  · have := hd hE₁ hE₂ h; simp only at this; linarith
  · rw [h] at hlt; linarith

/-- DEFINITION. Linear-model equilibrium `(α + e − c)/(s + k)`. -/
noncomputable def Estar (α e c s k : ℝ) : ℝ := (α + e - c) / (s + k)

/-- PROVED. `Estar` balances intake `α + e − s E` and expenditure `c + k E`. -/
theorem Estar_eq {α e c s k : ℝ} (h : 0 < s + k) :
    α + e - s * Estar α e c s k - (c + k * Estar α e c s k) = 0 := by
  unfold Estar; field_simp; ring

/-- PROVED. `dE*/ds = −E*/(s + k)`. -/
theorem hasDerivAt_Estar_gain {α e c s k : ℝ} (h : 0 < s + k) :
    HasDerivAt (fun s => Estar α e c s k) (-(Estar α e c s k) / (s + k)) s := by
  have hd : HasDerivAt (fun s : ℝ => s + k) 1 s := (hasDerivAt_id s).add_const k
  have := (hasDerivAt_const s (α + e - c)).div hd h.ne'
  unfold Estar
  convert this using 1
  field_simp
  ring

/-- PROVED. With `α + e > c`, `E*` falls strictly as the gain rises. -/
theorem Estar_strictAnti_gain {α e c k s₁ s₂ : ℝ} (hpos : c < α + e) (h₁ : 0 < s₁ + k)
    (h12 : s₁ < s₂) : Estar α e c s₂ k < Estar α e c s₁ k :=
  div_lt_div_of_pos_left (by linarith) h₁ (by linarith)

/-- PROVED. Settling point (`s = 0`): the equilibrium moves by exactly `(e₂ − e₁)/k`. -/
theorem settling_shift (α c k e₁ e₂ : ℝ) (hk : 0 < k) :
    Estar α e₂ c 0 k - Estar α e₁ c 0 k = (e₂ - e₁) / k := by
  unfold Estar; rw [zero_add]; field_simp; ring

/-- PROVED. With feedback gain `s ≥ 0`, the equilibrium moves by exactly
`((e₂ − e₁)/k) / (1 + s/k)`: the settling-point shift divided by one plus the loop gain. -/
theorem feedback_attenuation (α c k s e₁ e₂ : ℝ) (hk : 0 < k) (hs : 0 ≤ s) :
    Estar α e₂ c s k - Estar α e₁ c s k = ((e₂ - e₁) / k) / (1 + s / k) := by
  unfold Estar
  have h1 : s + k ≠ 0 := by linarith
  have h2 : 1 + s / k ≠ 0 := by positivity
  field_simp
  ring

/-- DEFINITION. Trajectory from store `E₀`. -/
noncomputable def traj (α e c s k E₀ t : ℝ) : ℝ :=
  Estar α e c s k + (E₀ - Estar α e c s k) * exp (-((s + k) * t))

/-- PROVED. The trajectory solves `dE/dt = (α + e − s E) − (c + k E)` and starts at `E₀`. -/
theorem trajectory_solves {α e c s k E₀ : ℝ} (h : 0 < s + k) (t : ℝ) :
    traj α e c s k E₀ 0 = E₀ ∧
      HasDerivAt (traj α e c s k E₀)
        (α + e - s * traj α e c s k E₀ t - (c + k * traj α e c s k E₀ t)) t := by
  constructor
  · simp [traj]
  · have hin : HasDerivAt (fun t : ℝ => -((s + k) * t)) (-((s + k) * 1)) t :=
      ((hasDerivAt_id' t).const_mul (s + k)).neg
    have := ((hin.exp).const_mul (E₀ - Estar α e c s k)).const_add (Estar α e c s k)
    unfold traj
    convert this using 1
    have he := Estar_eq (α := α) (e := e) (c := c) h
    linear_combination he

/-- PROVED. The trajectory tends to `E*`. -/
theorem trajectory_tendsto {α e c s k E₀ : ℝ} (h : 0 < s + k) :
    Tendsto (traj α e c s k E₀) atTop (𝓝 (Estar α e c s k)) := by
  have h1 : Tendsto (fun t : ℝ => -((s + k) * t)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop h)
  have h2 := (tendsto_exp_atBot.comp h1).const_mul (E₀ - Estar α e c s k)
  have h3 := h2.const_add (Estar α e c s k)
  have e : traj α e c s k E₀ =
      fun t => Estar α e c s k + (E₀ - Estar α e c s k) * exp (-((s + k) * t)) := rfl
  rw [e]
  simpa [Function.comp_def] using h3

end Anthro.Appetite.SetPoint
