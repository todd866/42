/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic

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

/-- BRIDGE. For `D ≠ 0`, the fixed points are exactly `0`, `1/2` and `1`. -/
theorem conform_fixed_iff {D : ℝ} (hD : D ≠ 0) (p : ℝ) :
    conform D p = p ↔ p = 0 ∨ p = 1 / 2 ∨ p = 1 := by
  unfold conform
  constructor
  · intro h
    have h' : D * (p * ((1 - p) * (2 * p - 1))) = 0 := by linarith
    rcases mul_eq_zero.mp h' with h0 | h0
    · exact absurd h0 hD
    rcases mul_eq_zero.mp h0 with h1 | h1
    · exact Or.inl h1
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact Or.inr (Or.inr (by linarith))
    · exact Or.inr (Or.inl (by linarith))
  · rintro (h | h | h) <;> subst h <;> ring

/-- PROVED. Derivative of the recursion: `1 + D (-6p² + 6p - 1)`. -/
theorem conform_hasDerivAt (D p : ℝ) :
    HasDerivAt (conform D) (1 + D * (-6 * p ^ 2 + 6 * p - 1)) p := by
  have e : conform D = fun p => p + D * (-2 * p ^ 3 + 3 * p ^ 2 - p) := by
    funext q; unfold conform; ring
  rw [e]
  have h := ((((hasDerivAt_pow 3 p).const_mul (-2)).add ((hasDerivAt_pow 2 p).const_mul 3)).sub
    (hasDerivAt_id p)).const_mul D
  convert (hasDerivAt_id p).add h using 1
  · funext q; simp
  · simp; ring_nf; simp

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

/-- Symmetry: `c (1 - p) = 1 - c p`. -/
lemma conform_symm (D p : ℝ) : conform D (1 - p) = 1 - conform D p := by
  unfold conform; ring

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
converges to `1`. -/
theorem conform_tendsto_one {D p₀ : ℝ} (hD0 : 0 < D) (hD1 : D ≤ 1) (hp : 1 / 2 < p₀)
    (hp1 : p₀ ≤ 1) : Monotone (orbit D p₀) ∧ Tendsto (orbit D p₀) atTop (𝓝 1) := by
  have hmem : ∀ k, 1 / 2 < orbit D p₀ k ∧ orbit D p₀ k ≤ 1 := by
    intro k
    induction k with
    | zero => exact ⟨hp, hp1⟩
    | succ k ih =>
      have := conform_upper hD0 hD1 ih.1 ih.2
      exact ⟨lt_of_lt_of_le ih.1 this.1, this.2⟩
  have hmono : Monotone (orbit D p₀) :=
    monotone_nat_of_le_succ fun k => (conform_upper hD0 hD1 (hmem k).1 (hmem k).2).1
  have hbdd : BddAbove (Set.range (orbit D p₀)) := ⟨1, by rintro _ ⟨k, rfl⟩; exact (hmem k).2⟩
  have hlim := tendsto_atTop_ciSup hmono hbdd
  set L := ⨆ k, orbit D p₀ k
  have hL1 : L ≤ 1 := ciSup_le fun k => (hmem k).2
  have hL0 : p₀ ≤ L := le_ciSup hbdd 0
  -- the limit is a fixed point
  have hcont : Continuous (conform D) := by unfold conform; fun_prop
  have h1 : Tendsto (fun k => orbit D p₀ (k + 1)) atTop (𝓝 L) :=
    hlim.comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun k => orbit D p₀ (k + 1)) atTop (𝓝 (conform D L)) :=
    (hcont.tendsto L).comp hlim
  have hfix : conform D L = L := tendsto_nhds_unique h2 h1
  refine ⟨hmono, ?_⟩
  rcases (conform_fixed_iff hD0.ne' L).mp hfix with h | h | h
  · linarith
  · linarith
  · rw [← h]; exact hlim

/-- BRIDGE. For `0 < D ≤ 1`, every start in `[0, 1/2)` converges to `0`. -/
theorem conform_tendsto_zero {D p₀ : ℝ} (hD0 : 0 < D) (hD1 : D ≤ 1) (hp0 : 0 ≤ p₀)
    (hp : p₀ < 1 / 2) : Tendsto (orbit D p₀) atTop (𝓝 0) := by
  have h := (conform_tendsto_one hD0 hD1 (p₀ := 1 - p₀) (by linarith) (by linarith)).2
  have e : orbit D p₀ = fun k => 1 - orbit D (1 - p₀) k := by
    funext k; rw [orbit_symm]; ring
  rw [e]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h

/-- PROVED. For `D > 0`, `1/2` repels: one step moves any `p ∈ (0, 1)`, `p ≠ 1/2`,
strictly further from `1/2`. -/
theorem conform_repels_half {D p : ℝ} (hD0 : 0 < D) (hp0 : 0 < p) (hp1 : p < 1)
    (hp : p ≠ 1 / 2) : |p - 1 / 2| < |conform D p - 1 / 2| := by
  have e : conform D p - 1 / 2 = (p - 1 / 2) * (1 + 2 * D * p * (1 - p)) := by
    unfold conform; ring
  have hk : 1 < 1 + 2 * D * p * (1 - p) := by
    have : 0 < 2 * D * p * (1 - p) := by
      have : 0 < 1 - p := by linarith
      positivity
    linarith
  rw [e, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 1 + 2 * D * p * (1 - p))]
  have : 0 < |p - 1 / 2| := abs_pos.mpr (sub_ne_zero.mpr hp)
  nlinarith

end

end Anthro.Behaviour.Conformist
