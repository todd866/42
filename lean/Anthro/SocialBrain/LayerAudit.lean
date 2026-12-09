/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Anthro.Scaling.Layers
import Anthro.SocialStructure.LayerRatios
import Mathlib.Tactic

/-!
# Audit of the claimed constant layer scaling ratio

W.-X. Zhou, D. Sornette, R. A. Hill & R. I. M. Dunbar (2005), "Discrete hierarchical
organization of social group sizes", *Proceedings of the Royal Society B* 272:439–444
(`doi:10.1098/rspb.2004.2970`), report cumulative human social circle means
`S_0 = 1, S_1 = 4.6, S_2 = 14.3, S_3 = 42.6, S_4 = 132.5, S_5 = 566.6, S_6 = 1728` and argue
for a constant preferred scaling ratio close to `3` across successive circles.
M. J. Hamilton, B. T. Milne, R. S. Walker, O. Burger & J. H. Brown (2007), *Proceedings of the
Royal Society B* 274:2195–2203 (`doi:10.1098/rspb.2007.0564`), report a statistical branching-ratio
estimate near `4` across hunter–gatherer groups.

This module reuses `Anthro.Scaling.Layers` and `Anthro.SocialStructure.LayerRatios` to establish
exact structural properties of the geometric-increment time-budget model and exact integer-ratio
chains:

* `cumulative_ratio_zero` (PROVED): in the per-layer time-budget model with exact exclusive
  increment ratio `r > 1`, the innermost cumulative ratio is `C_1 / C_0 = r + 1`, exceeding `r`
  by a full `+1`. Hence fitting a constant cumulative ratio to inner circles overestimates `r`.
* `cumulative_ratio_strictAnti` (PROVED): the cumulative circle ratio
  `C_{k+1} / C_k = (r^(k+2) - 1) / (r^(k+1) - 1)` is **strictly decreasing** in `k`.
* `cumulative_ratio_never_constant` (PROVED): no two distinct steps `k₁ ≠ k₂` ever share the
  same cumulative ratio.
* `nondecreasing_step_blocks_geometric_layers` (PROVED): if a sequence `R : ℕ → ℝ` has a
  non-decreasing step `R k ≤ R (k + 1)`, then no parameter choice `(B, τ₀, r)` with `B > 0`,
  `τ₀ > 0`, `r > 1` of the geometric-increment time-budget model matches `R` at steps `k` and
  `k + 1`.
* `ratio_three_vs_four_incompatible` (BRIDGE): re-exports the incompatibility between exact
  ratio-`3` and exact ratio-`4` chains on one population `N > 1` from
  `Anthro.SocialStructure.LayerRatios` (a statement about exact integer chains, not about
  approximate empirical estimates such as Hamilton et al.'s branching ratio near `4`).
* `golden_cumulative_ratio_three` & `empirical_nonmonotone_step_witness` (ILLUSTRATION):
  exact rational values verified against `rust/social-brain`, including the two rounded summary
  ratios `132.5 / 42.6 < 566.6 / 132.5` from Zhou et al. (2005).
-/

namespace Unification.Anthro.SocialBrain.LayerAudit

open Unification.Anthro.Scaling.Layers
open Unification.Anthro.SocialStructure
open Unification.Anthro.Nested

noncomputable section

/-- PROVED. At the innermost step `k = 0`, the cumulative circle ratio equals `r + 1`,
exceeding the exclusive layer ratio `r` by exactly `1`. -/
theorem cumulative_ratio_zero {B τ₀ r : ℝ} (hτ : 0 < τ₀) (hr : 1 < r) (hB : 0 < B) :
    circle B τ₀ r 1 / circle B τ₀ r 0 = r + 1 := by
  rw [cumulative_ratio hτ hr hB 0, ratio_eq hr 0]
  have hr1 : r - 1 ≠ 0 := by linarith
  simp only [zero_add, pow_one]
  rw [div_self hr1]

/-- PROVED. For `r > 1`, `B > 0`, `τ₀ > 0`, the cumulative circle ratio `C_{k+1} / C_k` is
strictly decreasing in `k`. -/
theorem cumulative_ratio_strictAnti {B τ₀ r : ℝ} (hτ : 0 < τ₀) (hr : 1 < r) (hB : 0 < B) :
    StrictAnti (fun k => circle B τ₀ r (k + 1) / circle B τ₀ r k) := by
  refine strictAnti_nat_of_succ_lt fun k => ?_
  rw [cumulative_ratio hτ hr hB (k + 1), cumulative_ratio hτ hr hB k,
    ratio_eq hr (k + 1), ratio_eq hr k]
  have hr1 : 0 < r - 1 := by linarith
  have hp1 : 0 < r ^ (k + 1) - 1 := pow_sub_one_pos hr k
  have hpow : r ^ (k + 1) < r ^ (k + 2) := by
    have : r ^ (k + 1) * 1 < r ^ (k + 1) * r :=
      mul_lt_mul_of_pos_left hr (pow_pos (by linarith) (k + 1))
    simpa [pow_succ] using this
  have hden : r ^ (k + 1) - 1 < r ^ (k + 2) - 1 := by linarith
  have hdiv : (r - 1) / (r ^ (k + 2) - 1) < (r - 1) / (r ^ (k + 1) - 1) :=
    div_lt_div_of_pos_left hr1 hp1 hden
  linarith

/-- PROVED. In the geometric-increment per-layer time-budget model, no two distinct steps
`k₁ ≠ k₂` ever have the same cumulative circle ratio: a constant cumulative scaling ratio is
impossible at finite `k`. -/
theorem cumulative_ratio_never_constant {B τ₀ r : ℝ} (hτ : 0 < τ₀) (hr : 1 < r) (hB : 0 < B)
    {k₁ k₂ : ℕ} (hne : k₁ ≠ k₂) :
    circle B τ₀ r (k₁ + 1) / circle B τ₀ r k₁ ≠
      circle B τ₀ r (k₂ + 1) / circle B τ₀ r k₂ :=
  (cumulative_ratio_strictAnti hτ hr hB).injective.ne hne

/-- PROVED. **Monotonicity obstruction for exact geometric-increment layers.** If a sequence
`R : ℕ → ℝ` has any non-decreasing step `R k ≤ R (k + 1)`, then no parameter tuple `(B, τ₀, r)`
with `B > 0`, `τ₀ > 0`, `r > 1` of the geometric-increment per-layer time-budget model can
match `R` exactly at steps `k` and `k + 1`. -/
theorem nondecreasing_step_blocks_geometric_layers {R : ℕ → ℝ} {k : ℕ}
    (hstep : R k ≤ R (k + 1)) :
    ¬ ∃ (B τ₀ r : ℝ), 0 < B ∧ 0 < τ₀ ∧ 1 < r ∧
        circle B τ₀ r (k + 1) / circle B τ₀ r k = R k ∧
        circle B τ₀ r (k + 2) / circle B τ₀ r (k + 1) = R (k + 1) := by
  rintro ⟨B, τ₀, r, hB, hτ, hr, hk, hk1⟩
  have hlt := cumulative_ratio_strictAnti hτ hr hB (Nat.lt_succ_self k)
  dsimp only at hlt
  rw [Nat.succ_eq_add_one, hk, hk1] at hlt
  linarith

/-- BRIDGE (reuses `Anthro.SocialStructure.LayerRatios`). On any population of size `N > 1`,
an exact constant-ratio-3 chain and an exact constant-ratio-4 chain cannot coexist, and any
chain with all ratios `≤ 3` is strictly deeper than any chain with all ratios `≥ 4`. -/
theorem ratio_three_vs_four_incompatible {ι : Type*} [DecidableEq ι] {s : Finset ι}
    (hs : s.Nonempty) (hN : 1 < s.card) {a b : ℕ}
    (M₃ : MultilevelSociety s a) (M₄ : MultilevelSociety s b) :
    (¬ ((∀ l < a, scalingRatio M₃ l = 3) ∧ (∀ l < b, scalingRatio M₄ l = 4))) ∧
      ((∀ l < a, scalingRatio M₃ l ≤ 3) → (∀ l < b, 4 ≤ scalingRatio M₄ l) → b < a) := by
  refine ⟨?_, depth_ratio_le_three_gt_depth_ratio_ge_four hs hN M₃ M₄⟩
  rintro ⟨h3, h4⟩
  have h1 := no_population_has_exact_ratio_three_and_four hs M₃ M₄ h3 h4
  omega

/-- ILLUSTRATION (golden vector shared with `rust/social-brain/src/golden.rs`).
Exact cumulative ratios `(3^(k+2) - 1) / (3^(k+1) - 1)` for `k = 0, 1, 2, 3, 4`. -/
theorem golden_cumulative_ratio_three {B τ₀ : ℝ} (hτ : 0 < τ₀) (hB : 0 < B) :
    circle B τ₀ 3 1 / circle B τ₀ 3 0 = 4 ∧
      circle B τ₀ 3 2 / circle B τ₀ 3 1 = 13 / 4 ∧
      circle B τ₀ 3 3 / circle B τ₀ 3 2 = 40 / 13 ∧
      circle B τ₀ 3 4 / circle B τ₀ 3 3 = 121 / 40 ∧
      circle B τ₀ 3 5 / circle B τ₀ 3 4 = 364 / 121 := by
  have hr : (1 : ℝ) < 3 := by norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [cumulative_ratio hτ hr hB 0]; norm_num
  · rw [cumulative_ratio hτ hr hB 1]; norm_num
  · rw [cumulative_ratio hτ hr hB 2]; norm_num
  · rw [cumulative_ratio hτ hr hB 3]; norm_num
  · rw [cumulative_ratio hτ hr hB 4]; norm_num

/-- ILLUSTRATION (application of `nondecreasing_step_blocks_geometric_layers` to two rounded
published summary-mean ratios from Zhou et al. 2005: `S_4 / S_3 = 132.5 / 42.6` and
`S_5 / S_4 = 566.6 / 132.5`). Because `132.5 / 42.6 < 566.6 / 132.5`, those two rounded summary
means are inconsistent with an exact geometric-increment time-budget fit. -/
theorem empirical_nonmonotone_step_witness :
    (132.5 : ℝ) / 42.6 < 566.6 / 132.5 ∧
      ¬ ∃ (B τ₀ r : ℝ), 0 < B ∧ 0 < τ₀ ∧ 1 < r ∧
        circle B τ₀ r 4 / circle B τ₀ r 3 = 132.5 / 42.6 ∧
        circle B τ₀ r 5 / circle B τ₀ r 4 = 566.6 / 132.5 := by
  have hlt : (132.5 : ℝ) / 42.6 < 566.6 / 132.5 := by norm_num
  refine ⟨hlt, ?_⟩
  let R : ℕ → ℝ := fun k => if k = 3 then 132.5 / 42.6 else 566.6 / 132.5
  have hstep : R 3 ≤ R 4 := by simp [R]; exact hlt.le
  have hno := nondecreasing_step_blocks_geometric_layers (R := R) (k := 3) hstep
  simpa [R] using hno

end

end Unification.Anthro.SocialBrain.LayerAudit
