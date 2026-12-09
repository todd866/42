/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.NumberTheory.Harmonic.GammaDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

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
`G_{μ,β}(x) = exp(-exp(-(x - μ)/β))` and density
`g_{μ,β}(x) = β⁻¹ e^{-u} exp(-e^{-u})` with `u = (x - μ)/β` (`gumbelCDF_hasDerivAt`). Its mean is
`∫ x g_{μ,β}(x) dx` (`gumbelMean`).

## Main results

* `gumbel_max_cdf` (BRIDGE, extreme-value theory): the maximum of `N` independent
  `Gumbel(μ, β)` draws has distribution function `G_{μ,β}(x)^N = G_{μ + β log N, β}(x)`: it is
  again Gumbel, shifted by `β log N`.
* `gumbelMean` (DEFINITION): `μ + β γ`, with `γ` the Euler–Mascheroni constant. That this is
  the mean of `Gumbel(μ, β)` is a standard fact not proved here (Mathlib does not yet provide
  the integral) and no proof uses it; it is needed only to read `deltaZ` as the expected change
  in the top skill.
* `deltaZ_eq` (DEFINITION, unfolding): `Δz = -α + β (γ + log N)`.
* `deltaZ_pos_iff`, `deltaZ_neg_iff` (PROVED, about the defined `Δz`): `Δz > 0` iff `N > N*`
  and `Δz < 0` iff `N < N*`, with `N* = exp(α/β - γ)` (skill rises or declines, on the reading
  above).
* `nstar_strictMono`, `nstar_add` (PROVED): `N*` rises strictly with the difficulty `α/β`, and
  exponentially: raising `α/β` by `d` multiplies `N*` by `e^d`.
* `deltaZ_strictMono` (PROVED, about the defined `Δz`): a larger population always raises `Δz`.
* `gumbel_max_cdf` (PROVED, cf. extreme-value theory): the distribution-function identity
  `G_{μ,β}(x)^N = G_{μ + β log N, β}(x)`. Read as the distribution function of the maximum of
  `N` independent `Gumbel(μ, β)` draws (an interpretation; no probability space is formalised),
  the maximum is again Gumbel, shifted by `β log N`.
* `gumbel_mean_eq` (BRIDGE): the mean of `Gumbel(μ, β)` is `μ + β γ`, with `γ` the
  Euler–Mascheroni constant. Proof: the substitution `t = e^{-x}` turns `∫ x e^{-x} e^{-e^{-x}} dx`
  into `-∫₀^∞ log t · e^{-t} dt`, which is `γ` by Mathlib's
  `eulerMascheroniConstant_eq_neg_integral_log` (from `Γ'(1) = -γ`).
* `deltaZ_eq` (PROVED): the expected change in the top skill is `Δz = -α + β (γ + log N)`.
* `deltaZ_pos_iff`, `deltaZ_neg_iff` (PROVED): skill rises iff `N > N*` and declines iff
  `N < N*`, with `N* = exp(α/β - γ)`.
* `nstar_strictMono`, `nstar_add` (PROVED): `N*` rises strictly with the difficulty `α/β`, and
  exponentially: raising `α/β` by `d` multiplies `N*` by `e^d`.
* `deltaZ_strictMono` (PROVED): a larger population always raises `Δz`.
-/

namespace Anthro.Culture.Tasmania

open Real MeasureTheory Set

noncomputable section

/-- DEFINITION. Gumbel distribution function with location `μ` and scale `β`. -/
def gumbelCDF (μ β x : ℝ) : ℝ := exp (-exp (-(x - μ) / β))

/-- PROVED (cf. extreme-value theory). Distribution-function identity for `N ≥ 1`:
`G_{μ,β}(x)^N = G_{μ + β log N, β}(x)`. Its reading as the law of the maximum of `N` independent
`Gumbel(μ, β)` draws is an interpretation; no probability space is formalised here. -/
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

/-- DEFINITION. `μ + β γ`. That this is the mean of `Gumbel(μ, β)` is a standard fact not
proved here; no proof uses it. -/
def gumbelMean (μ β : ℝ) : ℝ := μ + β * eulerMascheroniConstant

/-- DEFINITION. Expected change in the top skill: the mean of the new maximum,
`Gumbel(z_h - α + β log N, β)`, minus `z_h`, read through `gumbelMean`. -/
/-- DEFINITION. Standard Gumbel density `e^{-x} exp(-e^{-x})`. -/
def stdDensity (x : ℝ) : ℝ := exp (-x) * exp (-exp (-x))

/-- DEFINITION. Gumbel density with location `μ` and scale `β`. -/
def gumbelPDF (μ β x : ℝ) : ℝ := β⁻¹ * stdDensity ((x - μ) / β)

/-- PROVED. The density is the derivative of the distribution function (`β ≠ 0`). -/
theorem gumbelCDF_hasDerivAt {β : ℝ} (hβ : β ≠ 0) (μ x : ℝ) :
    HasDerivAt (gumbelCDF μ β) (gumbelPDF μ β x) x := by
  have h1 : HasDerivAt (fun y => -(y - μ) / β) (-1 / β) x := by
    simpa using ((hasDerivAt_id x).sub_const μ).neg.div_const β
  have h2 := ((h1.exp).neg).exp
  simp only [Pi.neg_apply] at h2
  have hf : gumbelCDF μ β = fun y => exp (-exp (-(y - μ) / β)) := rfl
  rw [hf]
  convert h2 using 1
  unfold gumbelPDF stdDensity
  rw [neg_div]
  field_simp

/-- DEFINITION. Mean of `Gumbel(μ, β)`. -/
def gumbelMean (μ β : ℝ) : ℝ := ∫ x, x * gumbelPDF μ β x

/-- PROVED (helper). `∫ x e^{-x} e^{-e^{-x}} dx = γ`. -/
lemma std_mean : ∫ x, x * stdDensity x = eulerMascheroniConstant := by
  have h := integral_comp_exp (E := ℝ) (fun t => -(log t * exp (-t)))
  simp only [smul_eq_mul, log_exp] at h
  calc ∫ x, x * stdDensity x = ∫ y, -y * stdDensity (-y) := (integral_neg_eq_self _ _).symm
    _ = ∫ y, exp y * -(y * exp (-exp y)) := by
        congr 1; funext y; simp only [stdDensity, neg_neg]; ring
    _ = ∫ t in Ioi 0, -(log t * exp (-t)) := h
    _ = eulerMascheroniConstant := by
        rw [integral_neg, ← eulerMascheroniConstant_eq_neg_integral_log]

/-- PROVED (helper). The standard density has total mass `1`. -/
lemma std_mass : ∫ x, stdDensity x = 1 := by
  have h := integral_comp_exp (E := ℝ) (fun t => exp (-t))
  simp only [smul_eq_mul] at h
  calc ∫ x, stdDensity x = ∫ y, stdDensity (-y) := (integral_neg_eq_self _ _).symm
    _ = ∫ y, exp y * exp (-exp y) := by simp only [stdDensity, neg_neg]
    _ = ∫ t in Ioi 0, exp (-t) := h
    _ = 1 := integral_exp_neg_Ioi_zero

/-- PROVED (helper). Integrability, from the integral being non-zero (`γ > 1/2`). -/
lemma std_mean_integrable : Integrable (fun x => x * stdDensity x) := by
  apply Integrable.of_integral_ne_zero
  rw [std_mean]; linarith [one_half_lt_eulerMascheroniConstant]

/-- PROVED (helper). Integrability of the standard density. -/
lemma std_mass_integrable : Integrable stdDensity :=
  Integrable.of_integral_ne_zero (by rw [std_mass]; norm_num)

/-- BRIDGE. The mean of `Gumbel(μ, β)` is `μ + β γ` (`β > 0`). -/
theorem gumbel_mean_eq {β : ℝ} (hβ : 0 < β) (μ : ℝ) :
    gumbelMean μ β = μ + β * eulerMascheroniConstant := by
  unfold gumbelMean
  set G : ℝ → ℝ := fun x => x * gumbelPDF μ β x
  have h1 : ∫ z, G (β * z + μ) = β⁻¹ * ∫ x, G x := by
    have := Measure.integral_comp_mul_left (fun y => G (y + μ)) β
    simp only [smul_eq_mul, abs_inv, abs_of_pos hβ] at this
    rw [this, integral_add_right_eq_self]
  have h2 : (fun z => G (β * z + μ)) =
      fun z => β⁻¹ * (β * (z * stdDensity z) + μ * stdDensity z) := by
    funext z
    have : (β * z + μ - μ) / β = z := by field_simp; ring
    simp only [G, gumbelPDF, this]; field_simp
  rw [h2, integral_const_mul,
    integral_add (std_mean_integrable.const_mul β) (std_mass_integrable.const_mul μ),
    integral_const_mul, integral_const_mul, std_mean, std_mass] at h1
  have := mul_left_cancel₀ (inv_ne_zero hβ.ne') h1
  linarith

/-- DEFINITION. Expected change in the top skill: the mean of the new maximum,
`Gumbel(z_h - α + β log N, β)` (`gumbel_max_cdf`), minus `z_h`. -/
def deltaZ (α β : ℝ) (N : ℕ) : ℝ := gumbelMean (-α + β * log N) β

/-- DEFINITION. Critical population size `N* = exp(α/β - γ)`. -/
def nstar (α β : ℝ) : ℝ := exp (α / β - eulerMascheroniConstant)

/-- DEFINITION (unfolding the definition). `Δz = -α + β (γ + log N)`. -/
theorem deltaZ_eq (α β : ℝ) (N : ℕ) :
/-- PROVED. `Δz = -α + β (γ + log N)` (`β > 0`). -/
theorem deltaZ_eq (α : ℝ) {β : ℝ} (hβ : 0 < β) (N : ℕ) :
    deltaZ α β N = -α + β * (eulerMascheroniConstant + log N) := by
  unfold deltaZ; rw [gumbel_mean_eq hβ]; ring

/-- PROVED. `Δz > 0` (skill rises) iff the population exceeds `N*`. -/
/-- PROVED. Skill rises iff the population exceeds `N*`. -/
theorem deltaZ_pos_iff {α β : ℝ} (hβ : 0 < β) {N : ℕ} (hN : 1 ≤ N) :
    0 < deltaZ α β N ↔ nstar α β < N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [deltaZ_eq α hβ, nstar, ← lt_log_iff_exp_lt hN', sub_lt_iff_lt_add, div_lt_iff₀ hβ]
  constructor <;> intro h <;> linarith

/-- PROVED. `Δz < 0` (skill declines) iff the population is below `N*`. -/
/-- PROVED. Skill declines iff the population is below `N*`. -/
theorem deltaZ_neg_iff {α β : ℝ} (hβ : 0 < β) {N : ℕ} (hN : 1 ≤ N) :
    deltaZ α β N < 0 ↔ (N : ℝ) < nstar α β := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [deltaZ_eq α hβ, nstar, ← log_lt_iff_lt_exp hN', lt_sub_iff_add_lt, lt_div_iff₀ hβ]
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

/-- PROVED. A larger population strictly raises `Δz`. -/
theorem deltaZ_strictMono {α β : ℝ} (hβ : 0 < β) {N₁ N₂ : ℕ} (h1 : 1 ≤ N₁) (h : N₁ < N₂) :
    deltaZ α β N₁ < deltaZ α β N₂ := by
  rw [deltaZ_eq α hβ, deltaZ_eq α hβ]
  have h1' : (0 : ℝ) < N₁ := by exact_mod_cast h1
  have : log (N₁ : ℝ) < log N₂ := log_lt_log h1' (by exact_mod_cast h)
  nlinarith

end

end Anthro.Culture.Tasmania
