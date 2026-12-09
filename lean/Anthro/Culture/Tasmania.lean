/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Population size sustains a skill: the Tasmania effect

Henrich (2004, *Demography and cultural evolution: how adaptive cultural processes can produce
maladaptive losses — the Tasmanian case*, American Antiquity 69, 197–214 [verify]).

## Model (DEFINITION)

`N` learners each copy the most skilled member of the previous generation, whose skill is
`z_h`. Copying is imperfect: a learner's skill is `z_h - α + ε`, where `ε` follows a Gumbel
distribution with location `0` and scale `β > 0` (most copies fall short by about `α`; a few
overshoot). The learners' draws are independent. The new most skilled person is the maximum
of the `N` draws.

The Gumbel distribution with location `μ` and scale `β` has distribution function
`G_{μ,β}(x) = exp(-exp(-(x - μ)/β))`.

## Main results

* `gumbel_max_cdf` (BRIDGE, extreme-value theory): the maximum of `N` independent
  `Gumbel(μ, β)` draws has distribution function `G_{μ,β}(x)^N = G_{μ + β log N, β}(x)`: it is
  again Gumbel, shifted by `β log N`.
* NAMED PREMISE (not proved here): the mean of `Gumbel(μ, β)` is `μ + β γ`, with `γ` the
  Euler–Mascheroni constant. Mathlib does not yet provide this integral. `gumbelMean` records
  it as a definition.
* `deltaZ_eq` (CONDITIONAL on the premise): the expected change in the top skill is
  `Δz = -α + β (γ + log N)`.
* `deltaZ_pos_iff`, `deltaZ_neg_iff` (CONDITIONAL): skill rises iff `N > N*` and declines iff
  `N < N*`, with `N* = exp(α/β - γ)`.
* `nstar_strictMono`, `nstar_add` (PROVED): `N*` rises strictly with the difficulty `α/β`, and
  exponentially: raising `α/β` by `d` multiplies `N*` by `e^d`.
* `deltaZ_strictMono` (CONDITIONAL): a larger population always raises `Δz`.
-/

namespace Anthro.Culture.Tasmania

open Real

noncomputable section

/-- DEFINITION. Gumbel distribution function with location `μ` and scale `β`. -/
def gumbelCDF (μ β x : ℝ) : ℝ := exp (-exp (-(x - μ) / β))

/-- BRIDGE (extreme-value theory). The maximum of `N ≥ 1` independent `Gumbel(μ, β)` draws is
`Gumbel(μ + β log N, β)`: `G_{μ,β}(x)^N = G_{μ + β log N, β}(x)`. -/
theorem gumbel_max_cdf {β : ℝ} (hβ : 0 < β) {N : ℕ} (hN : 1 ≤ N) (μ x : ℝ) :
    gumbelCDF μ β x ^ N = gumbelCDF (μ + β * log N) β x := by
  unfold gumbelCDF
  rw [← exp_nat_mul]
  congr 1
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have e : -(x - (μ + β * log N)) / β = -(x - μ) / β + log N := by
    field_simp; ring
  rw [e, exp_add, exp_log hN']
  ring

/-- DEFINITION, recording the NAMED PREMISE that the mean of `Gumbel(μ, β)` is `μ + β γ`. -/
def gumbelMean (μ β : ℝ) : ℝ := μ + β * eulerMascheroniConstant

/-- DEFINITION. Expected change in the top skill: the mean of the new maximum,
`Gumbel(z_h - α + β log N, β)`, minus `z_h` (using the premise for the mean). -/
def deltaZ (α β : ℝ) (N : ℕ) : ℝ := gumbelMean (-α + β * log N) β

/-- DEFINITION. Critical population size `N* = exp(α/β - γ)`. -/
def nstar (α β : ℝ) : ℝ := exp (α / β - eulerMascheroniConstant)

/-- CONDITIONAL (on the Gumbel-mean premise). `Δz = -α + β (γ + log N)`. -/
theorem deltaZ_eq (α β : ℝ) (N : ℕ) :
    deltaZ α β N = -α + β * (eulerMascheroniConstant + log N) := by
  unfold deltaZ gumbelMean; ring

/-- CONDITIONAL. Skill rises iff the population exceeds `N*`. -/
theorem deltaZ_pos_iff {α β : ℝ} (hβ : 0 < β) {N : ℕ} (hN : 1 ≤ N) :
    0 < deltaZ α β N ↔ nstar α β < N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [deltaZ_eq, nstar, ← lt_log_iff_exp_lt hN', sub_lt_iff_lt_add, div_lt_iff₀ hβ]
  constructor <;> intro h <;> linarith

/-- CONDITIONAL. Skill declines iff the population is below `N*`. -/
theorem deltaZ_neg_iff {α β : ℝ} (hβ : 0 < β) {N : ℕ} (hN : 1 ≤ N) :
    deltaZ α β N < 0 ↔ (N : ℝ) < nstar α β := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [deltaZ_eq, nstar, ← log_lt_iff_lt_exp hN', lt_sub_iff_add_lt, lt_div_iff₀ hβ]
  constructor <;> intro h <;> linarith

/-- PROVED. `N*` rises strictly with the difficulty ratio `α/β`. -/
theorem nstar_strictMono {α₁ α₂ β : ℝ} (h : α₁ / β < α₂ / β) :
    nstar α₁ β < nstar α₂ β := by
  unfold nstar
  exact exp_lt_exp.mpr (by linarith)

/-- PROVED. Raising the difficulty ratio by `d` multiplies `N*` by `e^d`. -/
theorem nstar_add {α β : ℝ} (hβ : 0 < β) (d : ℝ) :
    nstar (α + d * β) β = exp d * nstar α β := by
  unfold nstar
  rw [← exp_add]
  congr 1
  field_simp
  ring

/-- CONDITIONAL. A larger population strictly raises `Δz`. -/
theorem deltaZ_strictMono {α β : ℝ} (hβ : 0 < β) {N₁ N₂ : ℕ} (h1 : 1 ≤ N₁) (h : N₁ < N₂) :
    deltaZ α β N₁ < deltaZ α β N₂ := by
  rw [deltaZ_eq, deltaZ_eq]
  have h1' : (0 : ℝ) < N₁ := by exact_mod_cast h1
  have : log (N₁ : ℝ) < log N₂ := log_lt_log h1' (by exact_mod_cast h)
  nlinarith

end

end Anthro.Culture.Tasmania
