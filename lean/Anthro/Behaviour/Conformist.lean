/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic
import Games.Replicator

/-!
# Conformist transmission

Boyd & Richerson (1985, *Culture and the Evolutionary Process*, University of Chicago Press,
ch. 7 [verify]). In a large population, a share `p` holds trait `A`. Each learner samples
three models and adopts the majority trait more often than its frequency among them; the
resulting recursion is

  `p' = c p = p + D p (1 - p) (2p - 1)`,  `0 < D ≤ 1` the strength of conformist bias.

## Main results

* `conform_fixed_iff` (BRIDGE): for `D ≠ 0` the fixed points are exactly `0`, `1/2`, `1`.
* `conform_deriv` (BRIDGE): the slope is `1 - D` at `0` and `1`, and `1 + D/2` at `1/2`. For
  `0 < D ≤ 1` the first lies in `[0, 1)` and the second exceeds one: `0` and `1` are linearly
  stable and `1/2` linearly unstable.
* `conform_tendsto_one` (BRIDGE): for `0 < D ≤ 1` every start `p₀ ∈ (1/2, 1]` gives a
  non-decreasing orbit converging to `1`; `conform_tendsto_zero`: every start in `[0, 1/2)`
  converges to `0`. So the basin of `1` is `(1/2, 1]` and of `0` is `[0, 1/2)`.
* `conform_repels_half` (PROVED): for `D > 0` and `p ∈ (0, 1)`, `p ≠ 1/2`, one step moves
  `p` strictly further from `1/2`: `1/2` is unstable.
-/

namespace Anthro.Behaviour.Conformist

open Filter Topology

noncomputable section

/-- DEFINITION. One generation of conformist transmission. -/
def conform (D p : ℝ) : ℝ := p + D * p * (1 - p) * (2 * p - 1)

/-- DEFINITION. The orbit from `p₀`. -/
def orbit (D p₀ : ℝ) : ℕ → ℝ
  | 0 => p₀
  | k + 1 => conform D (orbit D p₀ k)

private lemma orbit_eq_iterate (D p₀ : ℝ) (k : ℕ) :
    orbit D p₀ k = (Games.Replicator.cubicStep D)^[k] p₀ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [orbit, Function.iterate_succ_apply', ih]
    rfl

private lemma orbit_eq_iterate_fun (D p₀ : ℝ) :
    orbit D p₀ = fun k => (Games.Replicator.cubicStep D)^[k] p₀ :=
  funext (orbit_eq_iterate D p₀)

/-- BRIDGE. For `D ≠ 0`, the fixed points are exactly `0`, `1/2` and `1`.
Proof: the general lemma `Games.Replicator.cubicStep_fixed_iff` in the upstream package `whole`. -/
theorem conform_fixed_iff {D : ℝ} (hD : D ≠ 0) (p : ℝ) :
    conform D p = p ↔ p = 0 ∨ p = 1 / 2 ∨ p = 1 :=
  Games.Replicator.cubicStep_fixed_iff hD p

/-- PROVED. Derivative of the recursion: `1 + D (-6p² + 6p - 1)`.
Proof: the general lemma `Games.Replicator.cubicStep_hasDerivAt` in the upstream package `whole`. -/
theorem conform_hasDerivAt (D p : ℝ) :
    HasDerivAt (conform D) (1 + D * (-6 * p ^ 2 + 6 * p - 1)) p :=
  Games.Replicator.cubicStep_hasDerivAt D p

/-- BRIDGE. Slopes at the fixed points: `1 - D` at `0` and `1`, `1 + D/2` at `1/2`. For
`0 < D ≤ 1`: `|1 - D| < 1` and `1 + D/2 > 1`. -/
theorem conform_deriv {D : ℝ} (hD0 : 0 < D) (hD1 : D ≤ 1) :
    HasDerivAt (conform D) (1 - D) 0 ∧ HasDerivAt (conform D) (1 - D) 1 ∧
    HasDerivAt (conform D) (1 + D / 2) (1 / 2) ∧ |1 - D| < 1 ∧ 1 < 1 + D / 2 := by
  refine ⟨?_, ?_, ?_, ?_, by linarith⟩
  · convert conform_hasDerivAt D 0 using 1; ring
  · convert conform_hasDerivAt D 1 using 1; ring
  · convert conform_hasDerivAt D (1 / 2) using 1; ring
  · rw [abs_lt]; constructor <;> linarith

/-- Symmetry: `c (1 - p) = 1 - c p`.
Proof: the general lemma `Games.Replicator.cubicStep_symm` in the upstream package `whole`. -/
lemma conform_symm (D p : ℝ) : conform D (1 - p) = 1 - conform D p :=
  Games.Replicator.cubicStep_symm D p

lemma orbit_symm (D p₀ : ℝ) (k : ℕ) : orbit D (1 - p₀) k = 1 - orbit D p₀ k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [orbit]; rw [ih, conform_symm]

/-- On `(1/2, 1]`, one step stays in `(1/2, 1]` and does not decrease `p`. -/
lemma conform_upper {D p : ℝ} (hD0 : 0 < D) (hD1 : D ≤ 1) (hp : 1 / 2 < p) (hp1 : p ≤ 1) :
    p ≤ conform D p ∧ conform D p ≤ 1 := by
  unfold conform
  have h1 : 0 ≤ 1 - p := by linarith
  have h2 : 0 < 2 * p - 1 := by linarith
  constructor
  · have : 0 ≤ D * p * (1 - p) * (2 * p - 1) := by positivity
    linarith
  · -- `1 - c p = (1 - p)(1 - D p (2p - 1))` and `D p (2p - 1) ≤ 1`
    have h3 : D * (p * (2 * p - 1)) ≤ 1 := by
      have : p * (2 * p - 1) ≤ 1 := by nlinarith
      calc D * (p * (2 * p - 1)) ≤ 1 * 1 :=
            mul_le_mul hD1 this (by positivity) zero_le_one
        _ = 1 := by ring
    nlinarith [mul_nonneg h1 (sub_nonneg.mpr h3)]

/-- BRIDGE. For `0 < D ≤ 1`, every start in `(1/2, 1]` gives a non-decreasing orbit that
converges to `1`.
Proof: the general lemma `Games.Replicator.cubicStep_tendsto_one` in the upstream package `whole`. -/
theorem conform_tendsto_one {D p₀ : ℝ} (hD0 : 0 < D) (hD1 : D ≤ 1) (hp : 1 / 2 < p₀)
    (hp1 : p₀ ≤ 1) : Monotone (orbit D p₀) ∧ Tendsto (orbit D p₀) atTop (𝓝 1) := by
  rw [orbit_eq_iterate_fun]
  exact Games.Replicator.cubicStep_tendsto_one hD0 hD1 hp hp1

/-- BRIDGE. For `0 < D ≤ 1`, every start in `[0, 1/2)` converges to `0`.
Proof: the general lemma `Games.Replicator.cubicStep_tendsto_zero` in the upstream package `whole`. -/
theorem conform_tendsto_zero {D p₀ : ℝ} (hD0 : 0 < D) (hD1 : D ≤ 1) (hp0 : 0 ≤ p₀)
    (hp : p₀ < 1 / 2) : Tendsto (orbit D p₀) atTop (𝓝 0) := by
  rw [orbit_eq_iterate_fun]
  exact Games.Replicator.cubicStep_tendsto_zero hD0 hD1 hp0 hp

/-- PROVED. For `D > 0`, `1/2` repels: one step moves any `p ∈ (0, 1)`, `p ≠ 1/2`,
strictly further from `1/2`.
Proof: the general lemma `Games.Replicator.cubicStep_repels_half` in the upstream package `whole`. -/
theorem conform_repels_half {D p : ℝ} (hD0 : 0 < D) (hp0 : 0 < p) (hp1 : p < 1)
    (hp : p ≠ 1 / 2) : |p - 1 / 2| < |conform D p - 1 / 2| :=
  Games.Replicator.cubicStep_repels_half hD0 hp0 hp1 hp

end

end Anthro.Behaviour.Conformist
