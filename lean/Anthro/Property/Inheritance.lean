/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Inheritance rules and the persistence of large estates

A founder holds an estate `W₀ > 0`. Each generation the estate is multiplied by a growth factor
`g > 0` (herd increase, rent, reinvested surplus) and then passed on by its holder to `k ≥ 1`
heirs:

* **partible inheritance**: every heir receives an equal share;
* **primogeniture**: one heir receives everything; the other heirs receive nothing.

## Results

* `partible_count`, `partible_size`: after `t` generations, partible inheritance gives `k^t`
  estates of `W₀·(g/k)^t` each; `primo_count`, `primo_size`: primogeniture gives one estate of
  `W₀·g^t`.
* `total_equal`: total wealth is `W₀·g^t` under both rules; the rules differ only in how it is
  divided.
* `primo_strictMono_iff`: the primogeniture estate grows each generation iff `g > 1`.
* `partible_shrinks_iff`: the partible estate shrinks each generation iff `k > g`;
  `partible_tendsto_zero`: then it tends to zero.
* Elite reproduction. Call an estate elite if it is at least `E` (`0 < E ≤ W₀`).
  `partible_elite_iff`: with `k > g`, a generation-`t` partible estate is elite iff
  `t ≤ log(W₀/E) / log(k/g)`: elite status lasts a fixed, computable number of generations and
  then ends for every line at once. `primo_elite_forever`: with `g ≥ 1`, primogeniture keeps one
  elite estate in every generation. `primo_elite_share`: the primogeniture count divided by the
  partible count is `1/k^t`; `primo_landless`: the partible count minus the primogeniture count
  is `k^t - 1`. The model has no type of descendants; reading the partible count `k^t` as the
  number of a founder's generation-`t` descendants is THESIS.

Readings (that primogeniture preserves landed elites while making most of their descendants
propertyless, and that partible inheritance dissolves elites) are THESIS.
-/

namespace Unification.Anthro.Property.Inheritance

open Filter Topology

noncomputable section

variable (W₀ g : ℝ) (k : ℕ)

/-- Number of estates after `t` generations of partible inheritance. -/
def partibleCount : ℕ → ℕ
  | 0 => 1
  | t + 1 => k * partibleCount t

/-- Size of each estate after `t` generations of partible inheritance. -/
def partibleSize : ℕ → ℝ
  | 0 => W₀
  | t + 1 => g * partibleSize t / k

/-- Size of the single estate after `t` generations of primogeniture. -/
def primoSize : ℕ → ℝ
  | 0 => W₀
  | t + 1 => g * primoSize t

/-- Number of estates under primogeniture: always one. -/
def primoCount (_t : ℕ) : ℕ := 1

theorem partible_count (t : ℕ) : partibleCount k t = k ^ t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [partibleCount, ih, pow_succ, mul_comm]

theorem partible_size (t : ℕ) : partibleSize W₀ g k t = W₀ * (g / k) ^ t := by
  induction t with
  | zero => simp [partibleSize]
  | succ t ih => rw [partibleSize, ih, pow_succ]; ring

theorem primo_size (t : ℕ) : primoSize W₀ g t = W₀ * g ^ t := by
  induction t with
  | zero => simp [primoSize]
  | succ t ih => rw [primoSize, ih, pow_succ]; ring

theorem primo_count (t : ℕ) : primoCount t = 1 := rfl

/-- **Total wealth is the same under both rules** (`k ≥ 1`). -/
theorem total_equal (hk : 1 ≤ k) (t : ℕ) :
    (partibleCount k t : ℝ) * partibleSize W₀ g k t = W₀ * g ^ t ∧
      (primoCount t : ℝ) * primoSize W₀ g t = W₀ * g ^ t := by
  have hk0 : (k : ℝ) ≠ 0 := (Nat.cast_pos.2 (by omega)).ne'
  refine ⟨?_, by simp [primo_count, primo_size]⟩
  rw [partible_count, partible_size, div_pow]
  push_cast
  field_simp

variable {W₀ g k}

/-- **Primogeniture: the estate grows each generation iff `g > 1`** (`W₀ > 0`, `g > 0`). -/
theorem primo_strictMono_iff (hW : 0 < W₀) (hg : 0 < g) :
    (∀ t, primoSize W₀ g t < primoSize W₀ g (t + 1)) ↔ 1 < g := by
  simp only [primo_size, pow_succ]
  constructor
  · intro h
    have := h 0
    simp only [pow_zero, one_mul, mul_one] at this
    nlinarith
  · intro h t
    have : 0 < W₀ * g ^ t := by positivity
    nlinarith

/-- **Partible inheritance: the estate shrinks each generation iff `k > g`** (`W₀ > 0`, `g > 0`,
`k ≥ 1`). -/
theorem partible_shrinks_iff (hW : 0 < W₀) (hg : 0 < g) (hk : 1 ≤ k) :
    (∀ t, partibleSize W₀ g k (t + 1) < partibleSize W₀ g k t) ↔ g < k := by
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  have hr : 0 < g / k := div_pos hg hk0
  simp only [partible_size, pow_succ]
  constructor
  · intro h
    have := h 0
    simp only [pow_zero, one_mul] at this
    have : g / k < 1 := by nlinarith
    rwa [div_lt_one hk0] at this
  · intro h t
    have hlt : g / k < 1 := by rwa [div_lt_one hk0]
    have : 0 < W₀ * (g / k) ^ t := by positivity
    nlinarith

/-- With `k > g`, the partible estate tends to zero. -/
theorem partible_tendsto_zero (hg : 0 < g) (hk : 1 ≤ k) (hgk : g < k) :
    Tendsto (fun t => partibleSize W₀ g k t) atTop (𝓝 0) := by
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  simp_rw [partible_size]
  have := tendsto_pow_atTop_nhds_zero_of_lt_one (div_pos hg hk0).le
    (by rwa [div_lt_one hk0])
  simpa using this.const_mul W₀

/-- **How long a partible elite lasts.** With `k > g > 0`, `0 < E ≤ W₀`: a generation-`t` estate
is at least `E` iff `t ≤ log(W₀/E) / log(k/g)`. -/
theorem partible_elite_iff (hg : 0 < g) (hk : 1 ≤ k) (hgk : g < k) {E : ℝ} (hE : 0 < E)
    (hEW : E ≤ W₀) (t : ℕ) :
    E ≤ partibleSize W₀ g k t ↔ (t : ℝ) ≤ Real.log (W₀ / E) / Real.log (k / g) := by
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  have hW : 0 < W₀ := lt_of_lt_of_le hE hEW
  have hlog : 0 < Real.log (k / g) := Real.log_pos (by rw [one_lt_div hg]; exact hgk)
  rw [partible_size, le_div_iff₀ hlog]
  have hpos : 0 < W₀ * (g / k) ^ t := by positivity
  rw [← Real.log_le_log_iff hE hpos, Real.log_mul hW.ne' (by positivity), Real.log_pow,
    Real.log_div hW.ne' hE.ne', Real.log_div hg.ne' hk0.ne', Real.log_div hk0.ne' hg.ne']
  constructor <;> intro h <;> linarith

/-- **Primogeniture keeps one elite estate in every generation** (`g ≥ 1`, `E ≤ W₀`). -/
theorem primo_elite_forever (hg : 1 ≤ g) {E : ℝ} (hEW : E ≤ W₀) (hW : 0 ≤ W₀) (t : ℕ) :
    E ≤ primoSize W₀ g t := by
  rw [primo_size]
  calc E ≤ W₀ := hEW
    _ = W₀ * 1 := by ring
    _ ≤ W₀ * g ^ t := mul_le_mul_of_nonneg_left (one_le_pow₀ hg) hW

/-- **Ratio of the estate counts**: the primogeniture count (`1`) divided by the partible count
(`k^t`) is `1/k^t`. An unfolding of the two counts; reading it as a share of descendants is
THESIS. -/
theorem primo_elite_share (t : ℕ) :
    (primoCount t : ℝ) / (partibleCount k t : ℝ) = 1 / (k : ℝ) ^ t := by
  simp [primo_count, partible_count]

/-- **Difference of the estate counts** (`k ≥ 1`): the partible count minus the primogeniture
count is `k^t - 1`, and `k^t ≥ 1`. Reading `k^t - 1` as descendants who hold no estate is
THESIS. -/
theorem primo_landless (hk : 1 ≤ k) (t : ℕ) :
    partibleCount k t - primoCount t = k ^ t - 1 ∧ 1 ≤ k ^ t := by
  rw [partible_count, primo_count]
  exact ⟨rfl, Nat.one_le_pow _ _ (by omega)⟩

end

end Unification.Anthro.Property.Inheritance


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
