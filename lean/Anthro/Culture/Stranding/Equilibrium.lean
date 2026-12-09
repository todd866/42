/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Anthro.Culture.Tasmania
import Anthro.Culture.Stranding.Network

/-!
# Equilibrium Skill under Constant Learning Ability

Target 2 of the coastal network contraction module (`Anthro.Culture.Stranding`),
composing `Anthro.Culture.Stranding.Network` with `Anthro.Culture.Tasmania` (Henrich 2004).

## Guardrail

Individual learning ability is represented explicitly by `LearningAbility` — baseline
copying shortfall `α₀`, difficulty slope `κ > 0`, and draw dispersion `β > 0` — and is
**held constant** in every comparative theorem. The decline in equilibrium skill is driven
solely by ecological yield and network connectivity via `N_eff`.

## Model (DEFINITION)

* Copying a practitioner at skill level `z` incurs shortfall `shortfallAt L z = α₀ + κ · z`.
* One-generation expected drift in top skill at effective connected population `N_eff > 0`
  is `skillDrift L z N_eff = Tasmania.gumbelMean (-(shortfallAt L z) + β log N_eff) β`,
  which agrees definitionally with `Anthro.Culture.Tasmania.deltaZ` on natural numbers `N`.
* Setting `skillDrift L z N_eff = 0` yields the unique root
  `equilibriumSkill L N_eff = (β (γ + log N_eff) - α₀) / κ`, with drift signed toward it.

## Main results (PROVED unless marked)

* `skillDrift_nat_eq_tasmania_deltaZ` (DEFINITION): on `N : ℕ`, `skillDrift` equals
  `Anthro.Culture.Tasmania.deltaZ`.
* `skillDrift_eq`: closed form via `Anthro.Culture.Tasmania.gumbel_mean_eq`.
* `skillDrift_eq_zero_iff`, `skillDrift_pos_iff`, `skillDrift_neg_iff`,
  `tasmania_deltaZ_zero_iff_equilibriumSkill`, `skillDrift_pos_iff_nstar`:
  `equilibriumSkill L N_eff` is the unique root of `skillDrift = 0` (and of
  `Tasmania.deltaZ = 0` on `ℕ`), with drift signed toward it (positive below, negative
  above), and drift is positive iff `Tasmania.nstar < N_eff`.
* `equilibriumSkill_strictMono`, `equilibriumSkill_sub_eq_log_ratio`: equilibrium skill
  rises strictly with `N_eff`, with difference `(β / κ) log (N₂ / N₁)` independent of `α₀`.
* **`equilibriumSkill_falls_with_yield_constant_learningAbility`** (GUARDRAIL THEOREM):
  at fixed `L : LearningAbility` and fixed connectivity `c > 0`, a drop in ecological yield
  strictly lowers equilibrium skill.
* `equilibriumSkill_falls_with_connectivity_constant_learningAbility`,
  `stranding_contraction_constant_learningAbility`: same guardrail under connectivity drop
  or when `(y₁, c₁)` is no higher than `(y₂, c₂)` in either coordinate and strictly lower
  in at least one.
* `multilevel_severing_lowers_equilibriumSkill_constant_learningAbility`: spine bridge to
  `Unification.Anthro.Nested` — at constant `LearningAbility`,
  `equilibriumSkill L (meanLayerSize M m)` is strictly below `equilibriumSkill L |s|` with
  gap `(β / κ) ∑_{l ∈ [m, k)} log (scalingRatio M l)` whenever some upper layer has
  `1 < scalingRatio M l`.
-/

namespace Anthro.Culture.Stranding

open Finset BigOperators Real Unification.Anthro.Nested Anthro.Culture.Tasmania

noncomputable section

/-- DEFINITION. Individual learning parameters in the Tasmania copying model:
baseline copying shortfall `baseShortfall` (`α₀`), skill difficulty slope `difficultySlope`
(`κ > 0`, extra shortfall per unit of skill), and draw dispersion `dispersion` (`β > 0`).
Held constant across populations and ecological regimes. -/
structure LearningAbility where
  baseShortfall : ℝ
  difficultySlope : ℝ
  dispersion : ℝ
  hκ : 0 < difficultySlope
  hβ : 0 < dispersion

/-- DEFINITION. Copying shortfall at skill level `z`: `α(z) = α₀ + κ · z`. -/
def shortfallAt (L : LearningAbility) (z : ℝ) : ℝ :=
  L.baseShortfall + L.difficultySlope * z

/-- DEFINITION. Expected single-generation change in top skill at skill level `z` and
effective connected population `N_eff`, reusing `Anthro.Culture.Tasmania.gumbelMean`. -/
def skillDrift (L : LearningAbility) (z N_eff : ℝ) : ℝ :=
  gumbelMean (-(shortfallAt L z) + L.dispersion * Real.log N_eff) L.dispersion

/-- DEFINITION. Equilibrium skill level `z* = (β (γ + log N_eff) - α₀) / κ` at which
expected skill drift vanishes. -/
def equilibriumSkill (L : LearningAbility) (N_eff : ℝ) : ℝ :=
  (L.dispersion * (eulerMascheroniConstant + Real.log N_eff) - L.baseShortfall) /
    L.difficultySlope

/-- DEFINITION. On integer populations `N : ℕ`, `skillDrift` is definitionally
`Anthro.Culture.Tasmania.deltaZ`. -/
theorem skillDrift_nat_eq_tasmania_deltaZ (L : LearningAbility) (z : ℝ) (N : ℕ) :
    skillDrift L z (N : ℝ) = deltaZ (shortfallAt L z) L.dispersion N :=
  rfl

/-- PROVED. Closed form of expected skill drift via `Anthro.Culture.Tasmania.gumbel_mean_eq`. -/
theorem skillDrift_eq (L : LearningAbility) (z N_eff : ℝ) :
    skillDrift L z N_eff =
      -(shortfallAt L z) + L.dispersion * (eulerMascheroniConstant + Real.log N_eff) := by
  unfold skillDrift
  rw [gumbel_mean_eq L.hβ]
  ring

/-- PROVED. `equilibriumSkill L N_eff` is the unique root of `skillDrift L · N_eff = 0`. -/
theorem skillDrift_eq_zero_iff (L : LearningAbility) (z N_eff : ℝ) :
    skillDrift L z N_eff = 0 ↔ z = equilibriumSkill L N_eff := by
  rw [skillDrift_eq]
  unfold shortfallAt equilibriumSkill
  have hκ : L.difficultySlope ≠ 0 := L.hκ.ne'
  constructor
  · intro h
    rw [eq_div_iff hκ]
    linarith
  · intro h
    rw [h]
    field_simp [hκ]
    ring

/-- PROVED. Skill drifts upward iff current skill is below `equilibriumSkill L N_eff`. -/
theorem skillDrift_pos_iff (L : LearningAbility) (z N_eff : ℝ) :
    0 < skillDrift L z N_eff ↔ z < equilibriumSkill L N_eff := by
  rw [skillDrift_eq]
  unfold shortfallAt equilibriumSkill
  rw [lt_div_iff₀ L.hκ]
  constructor <;> intro h <;> linarith

/-- PROVED. Skill drifts downward iff current skill is above `equilibriumSkill L N_eff`. -/
theorem skillDrift_neg_iff (L : LearningAbility) (z N_eff : ℝ) :
    skillDrift L z N_eff < 0 ↔ equilibriumSkill L N_eff < z := by
  rw [skillDrift_eq]
  unfold shortfallAt equilibriumSkill
  rw [div_lt_iff₀ L.hκ]
  constructor <;> intro h <;> linarith

/-- PROVED. For any integer population `N : ℕ`, `Anthro.Culture.Tasmania.deltaZ` vanishes
at skill `z` iff `z = equilibriumSkill L N`. -/
theorem tasmania_deltaZ_zero_iff_equilibriumSkill (L : LearningAbility) (z : ℝ) (N : ℕ) :
    deltaZ (shortfallAt L z) L.dispersion N = 0 ↔ z = equilibriumSkill L (N : ℝ) :=
  skillDrift_eq_zero_iff L z (N : ℝ)

/-- PROVED. For positive effective population `N_eff`, skill drifts upward at level `z`
iff `N_eff` exceeds `Anthro.Culture.Tasmania.nstar (shortfallAt L z) L.dispersion`. -/
theorem skillDrift_pos_iff_nstar (L : LearningAbility) (z : ℝ) {N_eff : ℝ}
    (hN : 0 < N_eff) :
    0 < skillDrift L z N_eff ↔ nstar (shortfallAt L z) L.dispersion < N_eff := by
  rw [skillDrift_eq, nstar, ← Real.lt_log_iff_exp_lt hN, sub_lt_iff_lt_add,
    div_lt_iff₀ L.hβ]
  constructor <;> intro h <;> linarith

/-- PROVED. With `LearningAbility` held constant, equilibrium skill is strictly increasing
in effective connected population `N_eff > 0`. -/
theorem equilibriumSkill_strictMono (L : LearningAbility) {N₁ N₂ : ℝ}
    (h₁ : 0 < N₁) (h : N₁ < N₂) :
    equilibriumSkill L N₁ < equilibriumSkill L N₂ := by
  unfold equilibriumSkill
  have hlog : Real.log N₁ < Real.log N₂ := Real.log_lt_log h₁ h
  have hnum : L.dispersion * (eulerMascheroniConstant + Real.log N₁) - L.baseShortfall <
      L.dispersion * (eulerMascheroniConstant + Real.log N₂) - L.baseShortfall := by
    nlinarith [L.hβ]
  exact div_lt_div_of_pos_right hnum L.hκ

/-- PROVED. With `LearningAbility` held constant, the difference in equilibrium skill
between two connected populations `N₁, N₂ > 0` equals `(β / κ) log (N₂ / N₁)`, independent
of the baseline shortfall `α₀`. -/
theorem equilibriumSkill_sub_eq_log_ratio (L : LearningAbility) {N₁ N₂ : ℝ}
    (h₁ : 0 < N₁) (h₂ : 0 < N₂) :
    equilibriumSkill L N₂ - equilibriumSkill L N₁ =
      (L.dispersion / L.difficultySlope) * Real.log (N₂ / N₁) := by
  unfold equilibriumSkill
  rw [Real.log_div h₂.ne' h₁.ne']
  have hκ : L.difficultySlope ≠ 0 := L.hκ.ne'
  field_simp [hκ]
  ring

/-- PROVED (GUARDRAIL THEOREM). With individual `LearningAbility` `L` held constant and
connectivity `c > 0` fixed, a drop in ecological yield from `y₂` to `y₁ < y₂` strictly
lowers equilibrium skill under any `NetworkLaw`. -/
theorem equilibriumSkill_falls_with_yield_constant_learningAbility
    (L : LearningAbility) (net : NetworkLaw) {c y₁ y₂ : ℝ}
    (hc : 0 < c) (hy₁ : 0 < y₁) (hy : y₁ < y₂) :
    equilibriumSkill L (net.eval y₁ c) < equilibriumSkill L (net.eval y₂ c) :=
  equilibriumSkill_strictMono L (net.pos hy₁ hc) (net.strictMono_yield hc hy₁ hy)

/-- PROVED (GUARDRAIL). With individual `LearningAbility` `L` held constant and ecological
yield `y > 0` fixed, a drop in network connectivity from `c₂` to `c₁ < c₂` strictly lowers
equilibrium skill under any `NetworkLaw`. -/
theorem equilibriumSkill_falls_with_connectivity_constant_learningAbility
    (L : LearningAbility) (net : NetworkLaw) {y c₁ c₂ : ℝ}
    (hy : 0 < y) (hc₁ : 0 < c₁) (hc : c₁ < c₂) :
    equilibriumSkill L (net.eval y c₁) < equilibriumSkill L (net.eval y c₂) :=
  equilibriumSkill_strictMono L (net.pos hy hc₁) (net.strictMono_conn hy hc₁ hc)

/-- PROVED (GUARDRAIL). With individual `LearningAbility` `L` held constant and any
`NetworkLaw`, if `(y₁, c₁)` is no higher than `(y₂, c₂)` in either coordinate
(`0 < y₁ ≤ y₂`, `0 < c₁ ≤ c₂`) and strictly lower in at least one (`y₁ < y₂ ∨ c₁ < c₂`),
then equilibrium skill is strictly lower. -/
theorem stranding_contraction_constant_learningAbility
    (L : LearningAbility) (net : NetworkLaw) {y₁ y₂ c₁ c₂ : ℝ}
    (hy₁ : 0 < y₁) (hy : y₁ ≤ y₂) (hc₁ : 0 < c₁) (hc : c₁ ≤ c₂)
    (hstrict : y₁ < y₂ ∨ c₁ < c₂) :
    equilibriumSkill L (net.eval y₁ c₁) < equilibriumSkill L (net.eval y₂ c₂) :=
  equilibriumSkill_strictMono L (net.pos hy₁ hc₁)
    (net.stranding_lowers_eval hy₁ hy hc₁ hc hstrict)

section MultilevelBridge

variable {ι : Type*} [DecidableEq ι]

/-- PROVED (GUARDRAIL, spine bridge to `Unification.Anthro.Nested`). In a nested
multilevel society `M : MultilevelSociety s k` with `m ≤ k` and at least one upper layer
`l ∈ [m, k)` satisfying `1 < scalingRatio M l`, with individual `LearningAbility` `L` held
constant, `equilibriumSkill L (meanLayerSize M m)` is strictly below
`equilibriumSkill L |s|`, with exact difference
`(β / κ) ∑_{l = m}^{k - 1} log (scalingRatio M l)`. -/
theorem multilevel_severing_lowers_equilibriumSkill_constant_learningAbility
    (L : LearningAbility) {s : Finset ι} (hs : s.Nonempty) {k : ℕ}
    (M : MultilevelSociety s k) {m : ℕ} (hm : m ≤ k)
    (hagg : ∃ l ∈ Finset.Ico m k, 1 < scalingRatio M l) :
    equilibriumSkill L (meanLayerSize M m) < equilibriumSkill L (s.card : ℝ) ∧
      equilibriumSkill L (s.card : ℝ) - equilibriumSkill L (meanLayerSize M m) =
        (L.dispersion / L.difficultySlope) *
          ∑ l ∈ Finset.Ico m k, Real.log (scalingRatio M l) := by
  have hmpos : 0 < meanLayerSize M m := meanLayerSize_pos hs M m
  have hspos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  have hlt := severing_upper_layer_lowers_meanLayerSize hs M hm hagg
  refine ⟨equilibriumSkill_strictMono L hmpos hlt, ?_⟩
  rw [equilibriumSkill_sub_eq_log_ratio L hmpos hspos, Real.log_div hspos.ne' hmpos.ne',
    log_card_sub_log_meanLayerSize hs M hm]

end MultilevelBridge

end

end Anthro.Culture.Stranding
