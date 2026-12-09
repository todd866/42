/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
import Unification.Anthro.Price
import Anthro.Commons.MultiplicativeLuck

/-!
# Throughline: the pooling bound is a statement about the upstream variance

`Anthro.Commons.MultiplicativeLuck` defines its own population mean and variance
(`popMean`, `popVar`) to prove that pooling bounds the spread of log wealth. The upstream
library already has the weighted mean and variance (`Unification.Anthro.Price.wMean`,
`wVar`) used by the Price equation and every selection result built on it, with uniform
weights `unifWeight`.

* `popMean_eq_wMean`, `popVar_eq_wVar`: the two notions agree under uniform weights
  (PROVED).
* `pooled_log_wealth_wVar_bounded`: the pooling bound restated with the upstream variance
  (PROVED, from `pooled_log_wealth_variance_bounded`), so it can be composed with the
  selection results that use `wVar`.
-/

namespace Unification.Throughline.Luck

open Finset Unification.Anthro.Price Unification.Anthro.Commons.MultiplicativeLuck

variable {N : ℕ}

/-- PROVED. The population mean of `MultiplicativeLuck` is the upstream weighted mean
with uniform weights.
Proof: the general lemma `Unification.Anthro.Price.wMean_unifWeight` in the upstream package `whole`. -/
theorem popMean_eq_wMean (x : Fin N → ℝ) :
    popMean x = wMean univ (unifWeight univ) x := by
  rw [wMean_unifWeight, card_univ, Fintype.card_fin]
  rfl

/-- PROVED. The population variance of `MultiplicativeLuck` is the upstream weighted
variance with uniform weights.
Proof: the general lemma `Unification.Anthro.Price.wVar_unifWeight` in the upstream package `whole`. -/
theorem popVar_eq_wVar (x : Fin N → ℝ) :
    popVar x = wVar univ (unifWeight univ) x := by
  rw [wVar_unifWeight, card_univ, Fintype.card_fin, ← popMean_eq_wMean]
  rfl

/-- PROVED. **Pooling bounds the upstream variance of log wealth.** With pooling rate
`τ ∈ (0, 1]`, positive returns and positive initial wealth, the uniform-weight variance
`wVar` of log wealth after any positive number of rounds is at most
`log (N / τ) ^ 2 / 4`. -/
theorem pooled_log_wealth_wVar_bounded (hN : 1 ≤ N) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    {R : ℕ → Fin N → ℝ} (hR : ∀ t i, 0 < R t i) {w₀ : Fin N → ℝ} (hw₀ : ∀ i, 0 < w₀ i)
    (t : ℕ) :
    wVar univ (unifWeight univ) (fun i => Real.log (pooledOrbit τ R w₀ (t + 1) i)) ≤
      Real.log (N / τ) ^ 2 / 4 := by
  rw [← popVar_eq_wVar]
  exact pooled_log_wealth_variance_bounded hN hτ0 hτ1 hR hw₀ t

/-- PROVED. **The log-wealth spread under pooling lies in a fixed interval.** The
upstream variance of log wealth is non-negative (upstream `wVar_nonneg`) and, under the
hypotheses of `pooled_log_wealth_wVar_bounded`, at most `log (N / τ) ^ 2 / 4`, for every
round after the first, however many rounds are played. -/
theorem pooled_log_wealth_wVar_mem (hN : 1 ≤ N) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    {R : ℕ → Fin N → ℝ} (hR : ∀ t i, 0 < R t i) {w₀ : Fin N → ℝ} (hw₀ : ∀ i, 0 < w₀ i)
    (t : ℕ) :
    wVar univ (unifWeight univ) (fun i => Real.log (pooledOrbit τ R w₀ (t + 1) i)) ∈
      Set.Icc 0 (Real.log (N / τ) ^ 2 / 4) :=
  ⟨wVar_nonneg (fun i _ => unifWeight_nonneg univ i) _,
    pooled_log_wealth_wVar_bounded hN hτ0 hτ1 hR hw₀ t⟩

end Unification.Throughline.Luck
