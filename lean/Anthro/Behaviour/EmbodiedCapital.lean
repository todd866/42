/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

/-!
# Embodied capital

Kaplan, Hill, Lancaster & Hurtado (2000, *A theory of human life history evolution: diet,
intelligence, and longevity*, Evolutionary Anthropology 9, 156–185 [verify]); Kaplan &
Robson (2002, *The emergence of humans: the coevolution of intelligence and longevity with
intergenerational transfers*, PNAS 99, 10221–10226 [verify]).

## Model (DEFINITION)

During the juvenile period a person invests `x ≥ 0` (learning and growth instead of
production), at juvenile cost `x`. Investment raises adult productivity by `g x` in each
adult period (`g 0 = 0`). The adult period lasts `L` periods, discounted by `δ ∈ (0, 1]`, so
the adult gain is weighted by `A L = ∑_{t=1}^{L} δ^t`. Net value of investment:
`A · g x - x`.

## Main results

* `invest_pays_iff` (PROVED): investment `x` beats no investment iff the discounted adult gain
  exceeds the juvenile cost, `A g x > x`.
* `adultWeight_strictMono` (PROVED): `A` strictly increases with adult lifespan `L` (`δ > 0`).
* `investment_monotone` (BRIDGE, Kaplan et al. 2000; Becker's human-capital comparative
  static): if `x₁` is optimal for weight `A₁`, `x₂` for `A₂ > A₁`, and `g` is strictly
  increasing, then `x₁ ≤ x₂`. No concavity is needed.
* `lifespan_raises_investment` (BRIDGE): so a longer adult lifespan never lowers optimal
  juvenile investment; `investment_strict`: it strictly raises it at interior optima where
  `g` is differentiable with `g' ≠ 0`.

THESIS (not proved): Kaplan and colleagues' reading. Skill-intensive human foraging, long
juvenile dependence and long adult life evolved together, each raising the return to the
other. The theorem is one direction of that loop in a stylised model.
-/

namespace Anthro.Behaviour.EmbodiedCapital

open Finset

noncomputable section

/-- DEFINITION. Discounted weight of `L` adult periods: `∑_{t=1}^{L} δ^t`. -/
def adultWeight (δ : ℝ) (L : ℕ) : ℝ := ∑ t ∈ range L, δ ^ (t + 1)

/-- DEFINITION. Net value of juvenile investment `x`. -/
def net (A : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ := A * g x - x

/-- DEFINITION. `x` is an optimal investment: `x ≥ 0` maximising `net` over `x ≥ 0`. -/
def IsOptimal (A : ℝ) (g : ℝ → ℝ) (x : ℝ) : Prop :=
  0 ≤ x ∧ ∀ y, 0 ≤ y → net A g y ≤ net A g x

/-- PROVED. With `g 0 = 0`, investment `x` beats none iff `A g x > x`. -/
theorem invest_pays_iff {A : ℝ} {g : ℝ → ℝ} (hg0 : g 0 = 0) (x : ℝ) :
    net A g 0 < net A g x ↔ x < A * g x := by
  unfold net; rw [hg0]; constructor <;> intro h <;> linarith

/-- PROVED. The adult weight strictly increases with lifespan when `δ > 0`. -/
theorem adultWeight_strictMono {δ : ℝ} (hδ : 0 < δ) : StrictMono (adultWeight δ) := by
  apply strictMono_nat_of_lt_succ
  intro L
  unfold adultWeight
  rw [sum_range_succ]
  have := pow_pos hδ (L + 1)
  linarith

/-- BRIDGE (comparative static). A larger adult weight never lowers the optimal
investment, when `g` is strictly increasing. -/
theorem investment_monotone {A₁ A₂ x₁ x₂ : ℝ} {g : ℝ → ℝ} (hg : StrictMono g) (hA : A₁ < A₂)
    (h₁ : IsOptimal A₁ g x₁) (h₂ : IsOptimal A₂ g x₂) : x₁ ≤ x₂ := by
  have a := h₁.2 x₂ h₂.1
  have b := h₂.2 x₁ h₁.1
  unfold net at a b
  have key : (A₂ - A₁) * (g x₂ - g x₁) ≥ 0 := by nlinarith
  have hgx : g x₁ ≤ g x₂ := by
    by_contra hc; push Not at hc
    have : (A₂ - A₁) * (g x₂ - g x₁) < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
    linarith
  exact hg.le_iff_le.mp hgx

/-- BRIDGE. A longer adult lifespan never lowers optimal juvenile investment. -/
theorem lifespan_raises_investment {δ : ℝ} (hδ : 0 < δ) {L₁ L₂ : ℕ} (hL : L₁ < L₂)
    {g : ℝ → ℝ} (hg : StrictMono g) {x₁ x₂ : ℝ} (h₁ : IsOptimal (adultWeight δ L₁) g x₁)
    (h₂ : IsOptimal (adultWeight δ L₂) g x₂) : x₁ ≤ x₂ :=
  investment_monotone hg (adultWeight_strictMono hδ hL) h₁ h₂

/-- PROVED. Strict version: at interior optima where `g` is differentiable with nonzero
derivative at `x₁`, a strictly larger weight gives strictly larger investment. -/
theorem investment_strict {A₁ A₂ x₁ x₂ g' : ℝ} {g : ℝ → ℝ} (hg : StrictMono g) (hA : A₁ < A₂)
    (h₁ : IsOptimal A₁ g x₁) (h₂ : IsOptimal A₂ g x₂) (hx₁ : 0 < x₁) (hd : HasDerivAt g g' x₁)
    (hg' : g' ≠ 0) : x₁ < x₂ := by
  rcases (investment_monotone hg hA h₁ h₂).lt_or_eq with h | h
  · exact h
  · exfalso
    have foc : ∀ A, IsOptimal A g x₁ → A * g' = 1 := by
      intro A hA'
      have hd' : HasDerivAt (net A g) (A * g' - 1) x₁ := (hd.const_mul A).sub (hasDerivAt_id x₁)
      have hmax : IsLocalMax (net A g) x₁ :=
        Filter.eventually_of_mem (Ioi_mem_nhds hx₁) fun y hy => hA'.2 y (le_of_lt hy)
      have := hmax.hasDerivAt_eq_zero hd'
      linarith
    have e1 := foc A₁ h₁
    have e2 := foc A₂ (h ▸ h₂)
    have : (A₂ - A₁) * g' = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | h0
    · linarith
    · exact hg' h0

end

end Anthro.Behaviour.EmbodiedCapital
