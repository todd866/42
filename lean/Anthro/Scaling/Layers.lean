/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Tactic

/-!
# Nested layers from a per-layer time budget

W.-X. Zhou, D. Sornette, R. A. Hill and R. I. M. Dunbar (2005), "Discrete hierarchical
organization of social group sizes", *Proceedings of the Royal Society B* 272:439–444, report
nested circles of acquaintance whose cumulative sizes grow by a roughly constant factor (about
3; the abstract gives a preferred scaling ratio close to three). This module derives a constant ratio from a time-budget model; the empirical comparison is
not proved here.

## Model (DEFINITION)

A person gives the same time `B > 0` to each layer `k = 0, 1, 2, …` of their acquaintance. A tie
in layer `k` costs `τ₀ / r^k` per period (`r > 1`, `τ₀ > 0`): each layer out costs `r` times less
per tie (geometric cost decay). The size of layer `k` is the most ties (as a real quantity) that
`B` buys there; the circle up to layer `k` is the cumulative sum.

## Main results (labels as in `docs/SCALING.md`)

* `layer_max` (PROVED): layer `k` holds at most `B r^k / τ₀` ties, and that is attained.
* `layer_ratio` (ILLUSTRATION, the stipulated cost ratio inverted): **each layer is exactly `r` times the one inside it.**
* `cumulative_closed` (BRIDGE, geometric series): the circle up to layer `k` has `(B/τ₀)(r^(k+1) - 1)/(r - 1)`.
* `cumulative_ratio` (PROVED): successive circles have ratio exactly `(r^(k+2) - 1)/(r^(k+1) - 1)`;
  `cumulative_ratio_gt`: this always exceeds `r`; `cumulative_ratio_tendsto`: it tends to `r`.

* `nested_ratio` (PROVED-WEAKER): the three together.
## Main results (PROVED)

* `layer_max`: layer `k` holds at most `B r^k / τ₀` ties, and that is attained.
* `layer_ratio`: **each layer is exactly `r` times the one inside it.**
* `cumulative_closed`: the circle up to layer `k` has `(B/τ₀)(r^(k+1) - 1)/(r - 1)`.
* `cumulative_ratio`: successive circles have ratio exactly `(r^(k+2) - 1)/(r^(k+1) - 1)`;
  `cumulative_ratio_gt`: this always exceeds `r`; `cumulative_ratio_tendsto`: it tends to `r`.

* `nested_ratio`: the three together.

So the constant ratio is exact for layer increments and holds for cumulative circles (what Zhou
et al. measure) only in the limit, approached from above.
-/

namespace Unification.Anthro.Scaling.Layers

open Finset Filter Topology

variable {B τ₀ r : ℝ}

/-- Cost per tie in layer `k`. -/
noncomputable def cost (τ₀ r : ℝ) (k : ℕ) : ℝ := τ₀ / r ^ k

/-- Size of layer `k`: the time `B` divided by the cost per tie there. -/
noncomputable def layer (B τ₀ r : ℝ) (k : ℕ) : ℝ := B / cost τ₀ r k

/-- The circle up to layer `k`. -/
noncomputable def circle (B τ₀ r : ℝ) (k : ℕ) : ℝ := ∑ j ∈ range (k + 1), layer B τ₀ r j

theorem layer_eq (hτ : 0 < τ₀) (hr : 1 < r) (k : ℕ) : layer B τ₀ r k = B / τ₀ * r ^ k := by
  have : r ^ k ≠ 0 := (pow_pos (by linarith) k).ne'
  unfold layer cost
  field_simp

theorem cost_pos (hτ : 0 < τ₀) (hr : 1 < r) (k : ℕ) : 0 < cost τ₀ r k :=
  div_pos hτ (pow_pos (by linarith) k)

/-- **Layer size is the time budget's maximum.** -/
theorem layer_max (hτ : 0 < τ₀) (hr : 1 < r) (hB : 0 < B) (k : ℕ) :
    IsGreatest {x : ℝ | 0 ≤ x ∧ x * cost τ₀ r k ≤ B} (B / τ₀ * r ^ k) := by
  have hc := cost_pos hτ hr k
  rw [← layer_eq (B := B) hτ hr k]
  refine ⟨⟨div_nonneg hB.le hc.le, ?_⟩, fun x hx => ?_⟩
  · unfold layer; rw [div_mul_cancel₀ _ hc.ne']
  · unfold layer; rw [le_div_iff₀ hc]; exact hx.2

/-- **Each layer is exactly `r` times the one inside it.** -/
theorem layer_ratio (hτ : 0 < τ₀) (hr : 1 < r) (hB : 0 < B) (k : ℕ) :
    layer B τ₀ r (k + 1) / layer B τ₀ r k = r := by
  rw [layer_eq hτ hr, layer_eq hτ hr]
  have : B / τ₀ * r ^ k ≠ 0 := (mul_pos (div_pos hB hτ) (pow_pos (by linarith) k)).ne'
  rw [div_eq_iff this]
  ring

theorem cumulative_closed (hτ : 0 < τ₀) (hr : 1 < r) (k : ℕ) :
    circle B τ₀ r k = B / τ₀ * (r ^ (k + 1) - 1) / (r - 1) := by
  have hr1 : r - 1 ≠ 0 := by linarith
  rw [eq_div_iff hr1]
  induction k with
  | zero => simp [circle, layer_eq hτ hr]
  | succ k ih =>
    rw [circle, sum_range_succ, ← circle, add_mul, ih, layer_eq hτ hr]
    ring

theorem pow_sub_one_pos (hr : 1 < r) (k : ℕ) : 0 < r ^ (k + 1) - 1 := by
  have : 1 < r ^ (k + 1) := one_lt_pow₀ hr (Nat.succ_ne_zero k)
  linarith

/-- **Successive circles: the exact ratio.** -/
theorem cumulative_ratio (hτ : 0 < τ₀) (hr : 1 < r) (hB : 0 < B) (k : ℕ) :
    circle B τ₀ r (k + 1) / circle B τ₀ r k = (r ^ (k + 2) - 1) / (r ^ (k + 1) - 1) := by
  rw [cumulative_closed hτ hr, cumulative_closed hτ hr]
  have h1 := pow_sub_one_pos hr k
  have hr1 : r - 1 ≠ 0 := by linarith
  have hA : B / τ₀ ≠ 0 := (div_pos hB hτ).ne'
  field_simp

theorem ratio_eq (hr : 1 < r) (k : ℕ) :
    (r ^ (k + 2) - 1) / (r ^ (k + 1) - 1) = r + (r - 1) / (r ^ (k + 1) - 1) := by
  have h1 := (pow_sub_one_pos hr k).ne'
  field_simp
  ring

/-- **The cumulative ratio always exceeds `r`.** -/
theorem cumulative_ratio_gt (hτ : 0 < τ₀) (hr : 1 < r) (hB : 0 < B) (k : ℕ) :
    r < circle B τ₀ r (k + 1) / circle B τ₀ r k := by
  rw [cumulative_ratio hτ hr hB, ratio_eq hr]
  have := div_pos (by linarith : 0 < r - 1) (pow_sub_one_pos hr k)
  linarith

/-- **... and tends to `r`.** -/
theorem cumulative_ratio_tendsto (hτ : 0 < τ₀) (hr : 1 < r) (hB : 0 < B) :
    Tendsto (fun k => circle B τ₀ r (k + 1) / circle B τ₀ r k) atTop (𝓝 r) := by
  have e : (fun k => circle B τ₀ r (k + 1) / circle B τ₀ r k) =
      fun k : ℕ => r + (r - 1) / (r ^ (k + 1) - 1) := by
    funext k; rw [cumulative_ratio hτ hr hB, ratio_eq hr]
  rw [e]
  have hpow : Tendsto (fun k : ℕ => r ^ (k + 1) - 1) atTop atTop :=
    tendsto_atTop_add_const_right _ (-1)
      ((tendsto_pow_atTop_atTop_of_one_lt hr).comp (tendsto_add_atTop_nat 1))
  have := (tendsto_const_nhds (x := r - 1)).div_atTop hpow
  simpa using (tendsto_const_nhds (x := r)).add this

/-- **Nested layers from a per-layer time budget.** Layer increments have ratio exactly `r`;
cumulative circles have ratio above `r`, tending to `r`. -/
theorem nested_ratio (hτ : 0 < τ₀) (hr : 1 < r) (hB : 0 < B) :
    (∀ k, layer B τ₀ r (k + 1) / layer B τ₀ r k = r) ∧
      (∀ k, r < circle B τ₀ r (k + 1) / circle B τ₀ r k) ∧
      Tendsto (fun k => circle B τ₀ r (k + 1) / circle B τ₀ r k) atTop (𝓝 r) :=
  ⟨layer_ratio hτ hr hB, cumulative_ratio_gt hτ hr hB, cumulative_ratio_tendsto hτ hr hB⟩

end Unification.Anthro.Scaling.Layers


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
