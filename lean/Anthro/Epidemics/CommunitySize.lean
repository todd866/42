/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Tactic

/-!
# Critical community size for an acute immunising infection, stylised

Bartlett (1957, *Measles periodicity and community size*, Journal of the Royal Statistical
Society A 120, 48–70 [verify]) found that measles persists only in communities above a
critical size, because births must replenish susceptibles faster than the infection fades
out. The model below is a stylised discrete version, not Bartlett's stochastic analysis.

## Model (DEFINITION)

A population of constant size `N > 0` with per-step birth (and death) rate `μ > 0`. Susceptibles
`S`, infectives `I`. Per step, transmission `β > 0`, recovery `γ > 0` (immunity is lifelong):

  `S' = S + μ N - β S I / N - μ S`,  `I' = I + β S I / N - γ I - μ I`.

The basic reproduction number is `R₀ = β / (γ + μ)`. At an endemic equilibrium with `I* > 0`:
`S* = N / R₀` and `I* = μ N (1 - 1/R₀) / (γ + μ)`.

Fade-out criterion (NAMED PREMISE, part of the model's definition of persistence): the
infection persists iff the endemic equilibrium carries at least one infective, `I* ≥ 1`.
Fewer than one expected infective means the chain of transmission breaks.

## Main results (PROVED)

* `endemic_fixed`: `(S*, I*)` is a fixed point of the update.
* `endemic_pos_iff`: `I* > 0` iff `R₀ > 1`.
* `persists_iff`: for `R₀ > 1`, the infection persists iff `N ≥ N_c`, with
  `N_c = (γ + μ) / (μ (1 - 1/R₀))`.
* `critical_antitone_birth`: at fixed `R₀`, `N_c` falls as the birth rate rises.
-/

namespace Anthro.Epidemics.CommunitySize

noncomputable section

/-- DEFINITION. One step of the susceptible update. -/
def stepS (N μ β S I : ℝ) : ℝ := S + μ * N - β * S * I / N - μ * S

/-- DEFINITION. One step of the infective update. -/
def stepI (N μ β γ S I : ℝ) : ℝ := I + β * S * I / N - γ * I - μ * I

/-- DEFINITION. Basic reproduction number. -/
def R0 (μ β γ : ℝ) : ℝ := β / (γ + μ)

/-- DEFINITION. Endemic susceptibles `N / R₀`. -/
def Sstar (N μ β γ : ℝ) : ℝ := N / R0 μ β γ

/-- DEFINITION. Endemic infectives `μ N (1 - 1/R₀) / (γ + μ)`. -/
def Istar (N μ β γ : ℝ) : ℝ := μ * N * (1 - 1 / R0 μ β γ) / (γ + μ)

/-- DEFINITION. Critical community size `(γ + μ) / (μ (1 - 1/R₀))`. -/
def Ncrit (μ β γ : ℝ) : ℝ := (γ + μ) / (μ * (1 - 1 / R0 μ β γ))

/-- PROVED. `(S*, I*)` is a fixed point (`N, μ, β, γ > 0`). -/
theorem endemic_fixed {N μ β γ : ℝ} (hN : 0 < N) (hμ : 0 < μ) (hβ : 0 < β) (hγ : 0 < γ) :
    stepS N μ β (Sstar N μ β γ) (Istar N μ β γ) = Sstar N μ β γ ∧
    stepI N μ β γ (Sstar N μ β γ) (Istar N μ β γ) = Istar N μ β γ := by
  have h1 : γ + μ ≠ 0 := by linarith
  unfold stepS stepI Sstar Istar R0
  constructor <;> field_simp <;> ring

/-- PROVED. The endemic equilibrium has positive infectives iff `R₀ > 1`. -/
theorem endemic_pos_iff {N μ β γ : ℝ} (hN : 0 < N) (hμ : 0 < μ) (hβ : 0 < β) (hγ : 0 < γ) :
    0 < Istar N μ β γ ↔ 1 < R0 μ β γ := by
  have hR : 0 < R0 μ β γ := div_pos hβ (by linarith)
  unfold Istar
  rw [div_pos_iff_of_pos_right (by linarith), mul_pos_iff_of_pos_left (mul_pos hμ hN), sub_pos,
    div_lt_one hR]

/-- PROVED. With `R₀ > 1`, the infection persists (`I* ≥ 1`) iff `N ≥ N_c`. -/
theorem persists_iff {N μ β γ : ℝ} (hμ : 0 < μ) (hγ : 0 < γ) (hR : 1 < R0 μ β γ) :
    1 ≤ Istar N μ β γ ↔ Ncrit μ β γ ≤ N := by
  have hR0 : 0 < R0 μ β γ := by linarith
  have hk : 0 < 1 - 1 / R0 μ β γ := by rw [sub_pos, div_lt_one hR0]; exact hR
  have hd : 0 < μ * (1 - 1 / R0 μ β γ) := mul_pos hμ hk
  unfold Istar Ncrit
  rw [le_div_iff₀ (by linarith), div_le_iff₀ hd]
  constructor <;> intro h <;> nlinarith

/-- PROVED. At fixed `R₀ = ρ > 1`, the critical size `(γ + μ)/(μ (1 - 1/ρ))` falls strictly as
the birth rate `μ` rises. -/
theorem critical_antitone_birth {γ ρ μ₁ μ₂ : ℝ} (hγ : 0 < γ) (hρ : 1 < ρ) (hμ : 0 < μ₁)
    (h12 : μ₁ < μ₂) :
    (γ + μ₂) / (μ₂ * (1 - 1 / ρ)) < (γ + μ₁) / (μ₁ * (1 - 1 / ρ)) := by
  have hk : 0 < 1 - 1 / ρ := by rw [sub_pos, div_lt_one (by linarith)]; exact hρ
  have hμ2 : 0 < μ₂ := by linarith
  rw [div_lt_div_iff₀ (mul_pos hμ2 hk) (mul_pos hμ hk)]
  have : (γ + μ₂) * μ₁ < (γ + μ₁) * μ₂ := by nlinarith
  nlinarith

end

end Anthro.Epidemics.CommunitySize
