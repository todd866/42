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

A holder has `X > 0` units of a divisible food and keeps `x`; a claimant would get the rest,
`X - x`. The holder values its keep at `V x`, the claimant values its portion at `W y`, both
with diminishing marginal value (concave). Defending a kept unit costs the holder `k > 0`
times the claimant's value of that unit (the claimant presses harder for units it values
more; `k` converts that pressure into the holder's cost). So the holder's net payoff from
keeping `x` is `V x - k (W X - W (X - x))`.

* `theft_optimal` (BRIDGE): if `V'(x*) = k W'(X - x*)` (the holder's marginal value equals
  the claimant's cost-adjusted marginal value), keeping `x*` is optimal. Every unit beyond
  `x*` is worth less to the holder than it costs to defend.
* `theft_first_order` (BRIDGE): at an interior optimal keep, `V'(x*) = k W'(X - x*)`.
* `log_split` (ILLUSTRATION): with `V = a log` and `W = b log`, the holder keeps exactly
  `a X / (a + k b)`; the share not worth defending is `k b X / (a + k b)`
  (`asymmetric_undefended_share`). `asymmetric_defend_iff`: for `0 < x < X`, the holder's
  marginal value is at least the claimant's cost-adjusted one iff `x ≤ a X / (a + k b)`.
* Special case of a claimant with constant marginal value `c` (`net`,
  `theft_optimal_of_marginal`, `windfall_shared`, `log_keep_exact`): the keep solves
  `V'(x*) = c` and does not depend on `X`, so the undefended share `X - x*` rises
  one-for-one with `X`. That independence is an artefact of the constant claimant value.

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

/-- Tangent-line bound for a concave function differentiable at an interior-or-boundary point
of its convex domain. -/
lemma tangent_le {f : ℝ → ℝ} {s : Set ℝ} {x₀ d : ℝ} (hconc : ConcaveOn ℝ s f) (hx₀ : x₀ ∈ s)
    (hd : HasDerivAt f d x₀) {x : ℝ} (hx : x ∈ s) : f x ≤ f x₀ + d * (x - x₀) := by
  rcases lt_trichotomy x x₀ with hlt | heq | hgt
  · have := hconc.le_slope_of_hasDerivAt hx hx₀ hlt hd
    rw [slope_def_field, le_div_iff₀ (by linarith)] at this
    linarith
  · rw [heq]; linarith
  · have := hconc.slope_le_of_hasDerivAt hx₀ hx hgt hd
    rw [slope_def_field, div_le_iff₀ (by linarith)] at this
    linarith

/-- DEFINITION. Holder's net payoff from keeping `x` of `X`: its value of the keep minus the
cost of defending it, `k` times the claimant's value of the kept units. -/
def holderNet (V W : ℝ → ℝ) (k X x : ℝ) : ℝ := V x - k * (W X - W (X - x))

/-- BRIDGE (Blurton Jones 1984; Winterhalder 1996). `V` concave on the convex set `s` of
feasible keeps, `W` concave on a set `t` containing every corresponding claimant portion,
`k ≥ 0`. If at `x* ∈ s` the holder's marginal value equals the claimant's cost-adjusted
marginal value, `V'(x*) = k W'(X - x*)`, then keeping `x*` is optimal over `s`. -/
theorem theft_optimal {V W : ℝ → ℝ} {s t : Set ℝ} {k X x₀ v w : ℝ} (hk : 0 ≤ k)
    (hV : ConcaveOn ℝ s V) (hW : ConcaveOn ℝ t W) (hst : ∀ x ∈ s, X - x ∈ t) (hx₀ : x₀ ∈ s)
    (hdV : HasDerivAt V v x₀) (hdW : HasDerivAt W w (X - x₀)) (hmv : v = k * w) :
    ∀ x ∈ s, holderNet V W k X x ≤ holderNet V W k X x₀ := by
  intro x hx
  have h1 := tangent_le hV hx₀ hdV hx
  have h2 := tangent_le hW (hst x₀ hx₀) hdW (hst x hx)
  have h3 : k * W (X - x) ≤ k * (W (X - x₀) + w * (X - x - (X - x₀))) :=
    mul_le_mul_of_nonneg_left h2 hk
  unfold holderNet
  rw [hmv] at h1
  nlinarith

/-- BRIDGE. At a keep `x* ∈ (0, X)` optimal over `[0, X]`, with `V` differentiable at `x*`
and `W` at `X - x*`: `V'(x*) = k W'(X - x*)`. -/
theorem theft_first_order {V W : ℝ → ℝ} {k X x₀ v w : ℝ} (hx₀ : x₀ ∈ Ioo 0 X)
    (hopt : ∀ x ∈ Icc 0 X, holderNet V W k X x ≤ holderNet V W k X x₀)
    (hdV : HasDerivAt V v x₀) (hdW : HasDerivAt W w (X - x₀)) : v = k * w := by
  have hd' : HasDerivAt (holderNet V W k X) (v - k * (0 - -w)) x₀ :=
    hdV.sub (((hasDerivAt_const x₀ (W X)).sub (hdW.comp_const_sub X x₀)).const_mul k)
  have hmax : IsLocalMax (holderNet V W k X) x₀ :=
    Filter.eventually_of_mem (Ioo_mem_nhds hx₀.1 hx₀.2) fun x hx =>
      hopt x ⟨hx.1.le, hx.2.le⟩
  have := hmax.hasDerivAt_eq_zero hd'
  linarith

/-- ILLUSTRATION. Logarithmic values `V = a log`, `W = b log` (`a, b, k > 0`, `X > 0`): the
holder keeps exactly `x* = a X / (a + k b)`, optimal over all keeps in `(0, X)`. -/
theorem log_split {a b k X : ℝ} (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) (hX : 0 < X) :
    a * X / (a + k * b) ∈ Ioo 0 X ∧
    ∀ x ∈ Ioo 0 X, holderNet (fun x => a * Real.log x) (fun y => b * Real.log y) k X x ≤
      holderNet (fun x => a * Real.log x) (fun y => b * Real.log y) k X (a * X / (a + k * b)) := by
  have hs : 0 < a + k * b := by positivity
  have hkb : 0 < k * b := mul_pos hk hb
  have hmem : a * X / (a + k * b) ∈ Ioo 0 X := by
    refine ⟨by positivity, ?_⟩
    rw [div_lt_iff₀ hs]; nlinarith
  refine ⟨hmem, ?_⟩
  have hlog : ∀ c : ℝ, 0 < c → ConcaveOn ℝ (Ioi 0) (fun x => c * Real.log x) := fun c hc => by
    have := strictConcaveOn_log_Ioi.concaveOn.smul hc.le
    simpa [smul_eq_mul] using this
  set x₀ := a * X / (a + k * b) with hx₀
  have hy : X - x₀ = k * b * X / (a + k * b) := by rw [hx₀]; field_simp; ring
  have hypos : 0 < X - x₀ := by rw [hy]; positivity
  have hdV := (Real.hasDerivAt_log hmem.1.ne').const_mul a
  have hdW := (Real.hasDerivAt_log hypos.ne').const_mul b
  refine theft_optimal hk.le ((hlog a ha).subset Ioo_subset_Ioi_self (convex_Ioo 0 X))
    (hlog b hb) (fun x hx => mem_Ioi.mpr (by linarith [hx.2])) hmem hdV hdW ?_
  rw [hy, hx₀]
  field_simp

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

/-- PROVED. The share not worth defending in the logarithmic case: `k b X / (a + k b)`. -/
theorem asymmetric_undefended_share {a b k X : ℝ} (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) :
    X - a * X / (a + k * b) = k * b * X / (a + k * b) := by
  have h2 : 0 < a + k * b := by positivity
  field_simp
  ring

/-! ### Special case: a claimant with constant marginal value -/

/-- DEFINITION. Holder's net payoff when each defended unit costs a constant `c`. This is
`holderNet V W c X` with `W` the identity, up to a constant. -/
def net (V : ℝ → ℝ) (c x : ℝ) : ℝ := V x - c * x

/-- PROVED. Constant claimant value: if `V` is concave on a convex set `s` of keeps and
`V'(x*) = c` at `x* ∈ s`, keeping `x*` maximises net payoff over `s`. -/
theorem theft_optimal_of_marginal {V : ℝ → ℝ} {s : Set ℝ} {c x₀ : ℝ}
    (hconc : ConcaveOn ℝ s V) (hx₀ : x₀ ∈ s) (hd : HasDerivAt V c x₀) :
    ∀ x ∈ s, net V c x ≤ net V c x₀ := by
  intro x hx
  have := tangent_le hconc hx₀ hd hx
  unfold net
  linarith

/-- PROVED. Constant claimant value: with `V` concave on `[0, ∞)` and `V'(x*) = c`, the keep
`x*` is optimal over `[0, X]` for every acquisition `X ≥ x*`. The keep does not depend on
`X`; the undefended share `X - x*` rises one-for-one with it. -/
theorem windfall_shared {V : ℝ → ℝ} {c x₀ X : ℝ} (hconc : ConcaveOn ℝ (Ici 0) V)
    (hx₀ : 0 ≤ x₀) (hd : HasDerivAt V c x₀) :
    ∀ x ∈ Icc 0 X, net V c x ≤ net V c x₀ := fun x hx =>
  theft_optimal_of_marginal hconc (mem_Ici.mpr hx₀) hd x (mem_Ici.mpr hx.1)

/-- ILLUSTRATION. Constant claimant value with `V = a log x` (`a > 0`): the holder keeps
exactly `a / c`, optimal over all positive keeps. -/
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
