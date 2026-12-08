/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Probability.Moments.Variance

/-!
# Food sharing: tolerated theft and risk pooling

Two classical accounts of why hunter-gatherers share food.

## Tolerated theft

Blurton Jones (1984, *A selfish origin for human food sharing: tolerated theft*, Ethology and
Sociobiology 5, 1–3 [verify]); Winterhalder (1996, *A marginal model of tolerated theft*,
Ethology and Sociobiology 17, 37–53 [verify]).

A holder has `X > 0` units of a divisible food. Keeping `x` units is worth `V x` to the holder,
with diminishing marginal value (`V` concave). Each unit kept must be defended against a
claimant; defending a unit costs the holder `c > 0` (the claimant's value of that unit,
adjusted by the cost of contesting it). The holder's net payoff from keeping `x` is
`V x - c x`.

* `theft_optimal_of_marginal` (BRIDGE): if `V'(x*) = c`, keeping `x*` is optimal. Units
  beyond `x*` are worth less to the holder than they cost to defend.
* `theft_first_order` (BRIDGE): at an interior optimum keep `x* ∈ (0, X)`, `V'(x*) = c`.
* `windfall_shared` (PROVED): the optimal keep `x*` does not depend on the size `X` of the
  acquisition; the undefended share `X - x*` rises one-for-one with `X`.
* `log_keep_exact` (PROVED): for `V = a log`, the holder keeps exactly `a / c` and leaves
  `X - a / c` undefended.
* `asymmetric_defend_iff` (PROVED): with logarithmic values `a log x` (holder) and
  `b log y` (claimant), and contest-cost factor `k > 0`, the holder's marginal value exceeds
  the claimant's cost-adjusted marginal value exactly while `x < a X / (a + k b)`; the share
  not worth defending is `k b X / (a + k b)`.

## Risk pooling

Winterhalder (1986, *Diet choice, risk, and food sharing in a stochastic environment*, Journal
of Anthropological Archaeology 5, 369–392 [verify]); Kaplan & Hill (1985, *Food sharing among
Ache foragers: tests of explanatory hypotheses*, Current Anthropology 26, 223–246 [verify]).

`n` foragers with returns `X i` pool and split equally.

* `pooled_mean` (BRIDGE): the pooled share has the same mean.
* `pooled_variance` (BRIDGE): with pairwise independent returns of common variance `σ²`, the
  pooled share has variance `σ² / n`.
* `pooled_utility_ge` (BRIDGE, Jensen): with concave utility `u`, pooling yields at least the
  average expected utility of foraging alone.
-/

namespace Anthro.Foraging.FoodSharing

open Set Filter Topology

noncomputable section

/-! ## Tolerated theft -/

/-- DEFINITION. Holder's net payoff from keeping `x`: value minus defence cost. -/
def net (V : ℝ → ℝ) (c x : ℝ) : ℝ := V x - c * x

/-- BRIDGE (Blurton Jones 1984; Winterhalder 1996). If `V` is concave on a convex set `s`
of feasible keeps and `V'(x*) = c` at `x* ∈ s`, then keeping `x*` maximises net payoff over
`s`. -/
theorem theft_optimal_of_marginal {V : ℝ → ℝ} {s : Set ℝ} {c x₀ : ℝ}
    (hconc : ConcaveOn ℝ s V) (hx₀ : x₀ ∈ s) (hd : HasDerivAt V c x₀) :
    ∀ x ∈ s, net V c x ≤ net V c x₀ := by
  intro x hx
  have htan : V x ≤ V x₀ + c * (x - x₀) := by
    rcases lt_trichotomy x x₀ with hlt | heq | hgt
    · have := hconc.le_slope_of_hasDerivAt hx hx₀ hlt hd
      rw [slope_def_field, le_div_iff₀ (by linarith)] at this
      linarith
    · rw [heq]; linarith
    · have := hconc.slope_le_of_hasDerivAt hx₀ hx hgt hd
      rw [slope_def_field, div_le_iff₀ (by linarith)] at this
      linarith
  unfold net
  linarith

/-- BRIDGE. At a keep `x* ∈ (0, X)` that is optimal over `[0, X]`, the holder's marginal
value equals the defence cost. -/
theorem theft_first_order {V : ℝ → ℝ} {c X x₀ v : ℝ} (hx₀ : x₀ ∈ Ioo 0 X)
    (hopt : ∀ x ∈ Icc 0 X, net V c x ≤ net V c x₀) (hd : HasDerivAt V v x₀) : v = c := by
  have hd' : HasDerivAt (net V c) (v - c * 1) x₀ :=
    hd.sub ((hasDerivAt_id x₀).const_mul c)
  have hmax : IsLocalMax (net V c) x₀ :=
    Filter.eventually_of_mem (Ioo_mem_nhds hx₀.1 hx₀.2) fun x hx =>
      hopt x ⟨hx.1.le, hx.2.le⟩
  have := hmax.hasDerivAt_eq_zero hd'
  linarith

/-- PROVED. The optimal keep does not depend on the size of the acquisition: if `V` is
concave on `[0, ∞)` and `V'(x*) = c` with `0 ≤ x* ≤ X`, then `x*` is optimal over `[0, X]`,
and the undefended share is `X - x*`. Larger windfalls are shared one-for-one. -/
theorem windfall_shared {V : ℝ → ℝ} {c x₀ X : ℝ} (hconc : ConcaveOn ℝ (Ici 0) V)
    (hx₀ : 0 ≤ x₀) (hX : x₀ ≤ X) (hd : HasDerivAt V c x₀) :
    x₀ ∈ Icc 0 X ∧ ∀ x ∈ Icc 0 X, net V c x ≤ net V c x₀ := by
  refine ⟨⟨hx₀, hX⟩, fun x hx => ?_⟩
  exact theft_optimal_of_marginal hconc (mem_Ici.mpr hx₀) hd x (mem_Ici.mpr hx.1)

/-- PROVED. Logarithmic value `V = a log x` (`a > 0`): the holder keeps exactly `a / c`,
optimal over all positive keeps. -/
theorem log_keep_exact {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ∀ x ∈ Ioi (0 : ℝ), net (fun x => a * Real.log x) c x ≤
      net (fun x => a * Real.log x) c (a / c) := by
  have hconc : ConcaveOn ℝ (Ioi 0) (fun x => a * Real.log x) := by
    have := strictConcaveOn_log_Ioi.concaveOn.smul ha.le
    simpa [smul_eq_mul] using this
  have hpos : (0 : ℝ) < a / c := div_pos ha hc
  have hd : HasDerivAt (fun x => a * Real.log x) c (a / c) := by
    have := (Real.hasDerivAt_log hpos.ne').const_mul a
    convert this using 1
    field_simp
  exact theft_optimal_of_marginal hconc hpos hd

/-- PROVED. Asymmetric logarithmic values: for `0 < x < X`, the holder's marginal value
`a / x` is at least the claimant's cost-adjusted marginal value `k b / (X - x)` iff
`x ≤ a X / (a + k b)`. -/
theorem asymmetric_defend_iff {a b k X x : ℝ} (ha : 0 < a) (hb : 0 < b) (hk : 0 < k)
    (hx : 0 < x) (hxX : x < X) :
    k * b / (X - x) ≤ a / x ↔ x ≤ a * X / (a + k * b) := by
  have h1 : 0 < X - x := by linarith
  have h2 : 0 < a + k * b := by positivity
  rw [div_le_div_iff₀ h1 hx, le_div_iff₀ h2]
  constructor <;> intro h <;> nlinarith

/-- PROVED. The share not worth defending in the asymmetric logarithmic case. -/
theorem asymmetric_undefended_share {a b k X : ℝ} (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) :
    X - a * X / (a + k * b) = k * b * X / (a + k * b) := by
  have h2 : 0 < a + k * b := by positivity
  field_simp
  ring

/-! ## Risk pooling -/

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- DEFINITION. Equal share of the pooled returns of `n` foragers. -/
def pooled {n : ℕ} (X : Fin n → Ω → ℝ) (ω : Ω) : ℝ := (1 / (n : ℝ)) * ∑ i, X i ω

/-- BRIDGE. Pooling preserves the mean. -/
theorem pooled_mean {n : ℕ} (hn : 0 < n) {X : Fin n → Ω → ℝ} {m : ℝ}
    (hint : ∀ i, Integrable (X i) μ) (hmean : ∀ i, ∫ ω, X i ω ∂μ = m) :
    ∫ ω, pooled X ω ∂μ = m := by
  unfold pooled
  rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ => hint i]
  simp only [hmean, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

/-- BRIDGE. Pooling `n` pairwise independent returns of common variance `σ²` gives the
pooled share variance `σ² / n`. -/
theorem pooled_variance {n : ℕ} (hn : 0 < n) {X : Fin n → Ω → ℝ} {σ2 : ℝ}
    (hL2 : ∀ i, MemLp (X i) 2 μ) (hind : Pairwise fun i j => X i ⟂ᵢ[μ] X j)
    (hvar : ∀ i, variance (X i) μ = σ2) :
    variance (pooled X) μ = σ2 / n := by
  have hfun : pooled X = fun ω => (1 / (n : ℝ)) * (∑ i, X i) ω := by
    funext ω; unfold pooled; rw [Finset.sum_apply]
  rw [hfun, variance_const_mul,
    IndepFun.variance_sum (fun i _ => hL2 i) (fun i _ j _ hij => hind hij)]
  simp only [hvar, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

/-- PROVED. With at least two foragers and positive variance, pooling strictly reduces the
variance of intake. -/
theorem pooled_variance_lt {n : ℕ} (hn : 2 ≤ n) {σ2 : ℝ} (hσ : 0 < σ2) : σ2 / n < σ2 := by
  have : (1 : ℝ) < n := by exact_mod_cast hn
  exact div_lt_self hσ this

omit [MeasurableSpace Ω] in
/-- PROVED. Pointwise Jensen: with `u` concave on `s` and all returns in `s`, the utility of
the pooled share is at least the average utility of the individual returns. -/
theorem pooled_utility_pointwise {n : ℕ} (hn : 0 < n) {X : Fin n → Ω → ℝ} {u : ℝ → ℝ}
    {s : Set ℝ} (hu : ConcaveOn ℝ s u) (hs : ∀ i ω, X i ω ∈ s) (ω : Ω) :
    (1 / (n : ℝ)) * ∑ i, u (X i ω) ≤ u (pooled X ω) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h := hu.le_map_sum (t := Finset.univ) (w := fun _ => 1 / (n : ℝ)) (p := fun i => X i ω)
    (fun _ _ => by positivity)
    (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp)
    (fun i _ => hs i ω)
  simp only [smul_eq_mul, ← Finset.mul_sum] at h
  exact h

/-- BRIDGE (Jensen). With concave utility, the expected utility of the pooled share is at
least the average expected utility of foraging alone. -/
theorem pooled_utility_ge {n : ℕ} (hn : 0 < n) {X : Fin n → Ω → ℝ} {u : ℝ → ℝ}
    {s : Set ℝ} (hu : ConcaveOn ℝ s u) (hs : ∀ i ω, X i ω ∈ s)
    (hint : ∀ i, Integrable (fun ω => u (X i ω)) μ)
    (hintP : Integrable (fun ω => u (pooled X ω)) μ) :
    (1 / (n : ℝ)) * ∑ i, ∫ ω, u (X i ω) ∂μ ≤ ∫ ω, u (pooled X ω) ∂μ := by
  rw [← integral_finsetSum Finset.univ fun i _ => hint i, ← integral_const_mul]
  refine integral_mono ((integrable_finsetSum _ fun i _ => hint i).const_mul _) hintP ?_
  intro ω
  simpa [Finset.sum_apply] using pooled_utility_pointwise hn hu hs ω

/-- PROVED. If every forager alone has expected utility `EU`, pooling gives at least `EU`. -/
theorem pooled_utility_ge_common {n : ℕ} (hn : 0 < n) {X : Fin n → Ω → ℝ} {u : ℝ → ℝ}
    {s : Set ℝ} {EU : ℝ} (hu : ConcaveOn ℝ s u) (hs : ∀ i ω, X i ω ∈ s)
    (hint : ∀ i, Integrable (fun ω => u (X i ω)) μ)
    (hintP : Integrable (fun ω => u (pooled X ω)) μ) (hEU : ∀ i, ∫ ω, u (X i ω) ∂μ = EU) :
    EU ≤ ∫ ω, u (pooled X ω) ∂μ := by
  have h := pooled_utility_ge hn hu hs hint hintP
  simp only [hEU, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have e : 1 / (n : ℝ) * (n * EU) = EU := by field_simp
  linarith

end

end Anthro.Foraging.FoodSharing
