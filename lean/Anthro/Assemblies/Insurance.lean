/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Anthro.Legibility.BigMan

/-!
# Chiefly redistribution as insurance: how many households a redistributor needs

Builds on `Anthro/Legibility/BigMan.lean` (M. D. Sahlins 1963; 1972, *Stone Age Economics*,
ch. 5 on pooling). A redistributor collects `n` independent harvests (mean `μ`, variance `σ²`),
keeps a share `s`, and returns the rest in equal parts. Households rank incomes by
`mean - (ρ/2)·variance` (NAMED PREMISE, `BigMan.certEquiv`). Write `a = (ρ/2)·σ²` for the risk
premium of farming alone.

## Results

* `pooling_divides_variance`: with no share kept, each household's variance falls from `σ²` to
  `σ²/n` (from `BigMan.pooled_variance`).
* `sustainable_iff_gain`: the share is sustainable (households prefer the redistributor) iff the
  insurance gain `a·(1 - (1-s)²/n)` exceeds the mean income kept, `s·μ`
  (`BigMan.redistribution_preferred_iff`).
* `sustainable_iff_size`: exactly, for `n ≥ 1` and `s·μ < a`, the share is sustainable iff
  `n > a·(1-s)² / (a - s·μ)`: a redistributor taking more needs more households.
  `unsustainable_of_ge`: when `s·μ ≥ a` (and `ρ, σ² ≥ 0`) no number of households suffices.
* `sustainable_mono`: for `ρ ≥ 0`, `σ² ≥ 0` and `n ≥ 1`, a share sustainable with `n`
  households stays sustainable with every `n' ≥ n` (without `ρ ≥ 0` this can fail).

The link to gift exchange (`Anthro/Gifts/GiftExchange.lean`): there the stake keeps an open
balance between two persons; here the redistributor's share is sustained by the insurance it buys.
The reading that chiefly redistribution persisted because it insured is THESIS.
-/

namespace Unification.Anthro.Assemblies.Insurance

open MeasureTheory ProbabilityTheory Unification.Anthro.Legibility.BigMan

/-- **Pooling divides variance by `n`.** -/
theorem pooling_divides_variance {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {n : ℕ} (hn : 0 < n) {σ2 : ℝ} {X : Fin n → Ω → ℝ}
    (hL2 : ∀ j, MemLp (X j) 2 P) (hind : Pairwise fun i j => IndepFun (X i) (X j) P)
    (hvar : ∀ j, variance (X j) P = σ2) : variance (payout 0 X) P = σ2 / n := by
  rw [pooled_variance hn hL2 hind hvar]; ring

/-- **Sustainable iff the insurance gain exceeds the share kept.** -/
theorem sustainable_iff_gain {ρ μ σ2 s : ℝ} {n : ℕ} :
    Preferred ρ μ σ2 s n ↔ s * μ < ρ / 2 * σ2 * (1 - (1 - s) ^ 2 / n) :=
  redistribution_preferred_iff

/-- **The exact number of households needed.** -/
theorem sustainable_iff_size {ρ μ σ2 s : ℝ} {n : ℕ} (hn : 0 < n) (hgap : s * μ < ρ / 2 * σ2) :
    Preferred ρ μ σ2 s n ↔ ρ / 2 * σ2 * (1 - s) ^ 2 / (ρ / 2 * σ2 - s * μ) < n := by
  rw [redistribution_preferred_iff]
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  have hg : 0 < ρ / 2 * σ2 - s * μ := by linarith
  rw [div_lt_iff₀ hg]
  generalize ρ / 2 * σ2 = a at hg ⊢
  have e : a * (1 - (1 - s) ^ 2 / n) * n = a * n - a * (1 - s) ^ 2 := by
    field_simp
  rw [← mul_lt_mul_iff_of_pos_right hN, e]
  constructor <;> intro h <;> linarith

/-- **A share at or above the whole risk premium is never sustainable.** -/
theorem unsustainable_of_ge {ρ μ σ2 s : ℝ} {n : ℕ} (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ2)
    (h : ρ / 2 * σ2 ≤ s * μ) : ¬ Preferred ρ μ σ2 s n :=
  fun hp => absurd (preferred_share_bound hρ hσ hp) (not_lt.2 h)

/-- **More households never hurt.** -/
theorem sustainable_mono {ρ μ σ2 s : ℝ} {n n' : ℕ} (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ2) (hn : 0 < n)
    (hnn : n ≤ n') (h : Preferred ρ μ σ2 s n) : Preferred ρ μ σ2 s n' := by
  rw [redistribution_preferred_iff] at *
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  have hNN : (n : ℝ) ≤ n' := by exact_mod_cast hnn
  have h1 : (1 - s) ^ 2 / (n' : ℝ) ≤ (1 - s) ^ 2 / n :=
    div_le_div_of_nonneg_left (sq_nonneg _) hN hNN
  have ha : 0 ≤ ρ / 2 * σ2 := by positivity
  have := mul_le_mul_of_nonneg_left (sub_le_sub_left h1 1) ha
  linarith

/-- Witness (as in `BigMan.witness`): `ρ = 1/2`, `σ² = 20`, `μ = 10`, `s = 1/10`: `a = 5`,
`s·μ = 1`, so the share is sustainable iff `n > 5·0.81/4 = 1.0125`, i.e. from two households. -/
theorem witness : Preferred (1/2) 10 20 (1/10) 2 ∧ ¬ Preferred (1/2) 10 20 (1/10) 1 := by
  rw [redistribution_preferred_iff, redistribution_preferred_iff]
  norm_num

end Unification.Anthro.Assemblies.Insurance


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
