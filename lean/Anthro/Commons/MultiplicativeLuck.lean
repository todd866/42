/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
import Unification.Anthro.Price

/-!
# Inequality from multiplicative luck, and what pooling does to it

Each person's wealth is multiplied each period by a positive random factor (a harvest, a herd's
increase, a trade going well or badly). J.-P. Bouchaud and M. Mézard (2000), "Wealth condensation
in a simple model of economy", *Physica A* 282(3–4):536–545, doi 10.1016/s0378-4371(00)00205-3,
study such multiplicative growth with exchange between individuals. The two results below are
in that spirit; the pooling rule is a discrete-time version chosen here, not theirs.

## Without sharing (`log_wealth_variance`)

Wealth `w t = w₀ · R₀ · R₁ ⋯ R_{t-1}` with positive factors whose logarithms are square-integrable,
pairwise independent and of equal variance `σ²`. Then the variance of log wealth is exactly
`t·σ²`; for `σ² > 0` it grows without bound (`log_wealth_variance_unbounded`). Identical
distribution is not needed, only equal variances.

## With pooling (`pooled_shares_bounds`, `pooled_log_share_variance_bounded`)

`N ≥ 1` people. Each period, after the factors act, a fraction `τ ∈ (0, 1]` of everyone's
wealth is pooled and shared equally:
`w' i = (1-τ)·R i·w i + τ·(∑ j, R j·w j)/N`.
Pooling conserves total wealth (`poolStep_sum`). For **every** sequence of positive factors (no
probability needed), after one or more periods each person's share of total wealth lies in
`[τ/N, 1 - τ + τ/N]`, and the spread (population variance) of log shares is at most
`(log(N/τ))²/4`, at every time.

Since `log share i = log w i - log T` and subtracting a common constant does not change a
population variance, the population variance of log *wealth* obeys the same bound
(`pooled_log_wealth_variance_bounded`).

Two different variances appear. `log_wealth_variance` is an *ensemble* variance: one person's log
wealth across possible histories (no i.i.d. process is constructed; the hypotheses describe one).
The pooling results are *cross-sectional*: the spread across people along any single history.
The like-for-like contrast for the cross-sectional spread is `no_pooling_example`: with `τ = 0`,
two people with factors `1` and `r > 1`, the population variance of log wealth is
`(t·log r)²/4`, which grows without bound. So `τ > 0` is what bounds the spread.
-/

namespace Unification.Anthro.Commons.MultiplicativeLuck

open Finset MeasureTheory ProbabilityTheory Filter

noncomputable section

/-! ## Without sharing -/

section NoSharing

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **Variance of log wealth grows linearly.** With `w₀ > 0`, positive factors `R s`, logs in
`L²`, pairwise independent, each of variance `σ²`: `Var(log w t) = t·σ²`. -/
theorem log_wealth_variance {w₀ : ℝ} (hw₀ : 0 < w₀) {R : ℕ → Ω → ℝ} (hR : ∀ s ω, 0 < R s ω)
    (hL2 : ∀ s, MemLp (fun ω => Real.log (R s ω)) 2 P)
    (hind : Pairwise fun s s' =>
      IndepFun (fun ω => Real.log (R s ω)) (fun ω => Real.log (R s' ω)) P)
    {σ2 : ℝ} (hvar : ∀ s, variance (fun ω => Real.log (R s ω)) P = σ2) (t : ℕ) :
    variance (fun ω => Real.log (w₀ * ∏ s ∈ range t, R s ω)) P = t * σ2 := by
  set X : ℕ → Ω → ℝ := fun s ω => Real.log (R s ω) with hX
  have hfun : (fun ω => Real.log (w₀ * ∏ s ∈ range t, R s ω)) =
      fun ω => (∑ s ∈ range t, X s) ω + Real.log w₀ := by
    funext ω
    rw [Real.log_mul hw₀.ne' (prod_pos fun s _ => hR s ω).ne',
      Real.log_prod fun s _ => (hR s ω).ne', Finset.sum_apply]
    ring
  rw [hfun, variance_add_const
    (memLp_finsetSum' _ fun s _ => hL2 s).aestronglyMeasurable,
    IndepFun.variance_sum (fun s _ => hL2 s) (fun i _ j _ hij => hind hij)]
  simp [hvar, sum_const, card_range]

/-- **Without sharing, dispersion grows without bound** (`σ² > 0`). -/
theorem log_wealth_variance_unbounded {w₀ : ℝ} (hw₀ : 0 < w₀) {R : ℕ → Ω → ℝ}
    (hR : ∀ s ω, 0 < R s ω) (hL2 : ∀ s, MemLp (fun ω => Real.log (R s ω)) 2 P)
    (hind : Pairwise fun s s' =>
      IndepFun (fun ω => Real.log (R s ω)) (fun ω => Real.log (R s' ω)) P)
    {σ2 : ℝ} (hσ : 0 < σ2) (hvar : ∀ s, variance (fun ω => Real.log (R s ω)) P = σ2) :
    Tendsto (fun t : ℕ => variance (fun ω => Real.log (w₀ * ∏ s ∈ range t, R s ω)) P)
      atTop atTop := by
  simp_rw [log_wealth_variance hw₀ hR hL2 hind hvar]
  exact tendsto_natCast_atTop_atTop.atTop_mul_const hσ

end NoSharing

/-! ## Population spread -/

section Spread

variable {N : ℕ}

/-- Population mean. -/
def popMean (x : Fin N → ℝ) : ℝ := (∑ i, x i) / N

/-- Population variance. -/
def popVar (x : Fin N → ℝ) : ℝ := (∑ i, (x i - popMean x) ^ 2) / N

private lemma popMean_eq_wMean_local (x : Fin N → ℝ) :
    popMean x = Unification.Anthro.Price.wMean univ (Unification.Anthro.Price.unifWeight univ) x := by
  rw [Unification.Anthro.Price.wMean_unifWeight, card_univ, Fintype.card_fin]
  rfl

private lemma popVar_eq_wVar_local (x : Fin N → ℝ) :
    popVar x = Unification.Anthro.Price.wVar univ (Unification.Anthro.Price.unifWeight univ) x := by
  rw [Unification.Anthro.Price.wVar_unifWeight, card_univ, Fintype.card_fin,
    ← popMean_eq_wMean_local]
  rfl

/-- The sum of squared deviations is smallest about the mean.
Proof: the general lemma `Unification.Anthro.Price.wVar_le_wMean_sq_sub` in the upstream package `whole`. -/
theorem sum_sq_dev_le (hN : 1 ≤ N) (x : Fin N → ℝ) (c : ℝ) :
    ∑ i, (x i - popMean x) ^ 2 ≤ ∑ i, (x i - c) ^ 2 := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hne : (univ : Finset (Fin N)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
  have hq : ∑ i ∈ (univ : Finset (Fin N)), Unification.Anthro.Price.unifWeight univ i = 1 :=
    Unification.Anthro.Price.unifWeight_sum hne
  have h := Unification.Anthro.Price.wVar_le_wMean_sq_sub hq x c
  rw [← popVar_eq_wVar_local, Unification.Anthro.Price.wMean_unifWeight,
    card_univ, Fintype.card_fin] at h
  unfold popVar at h
  exact (div_le_div_iff_of_pos_right hNpos).mp h

/-- **Popoviciu-type bound.** Values in `[m, M]` have population variance at most `(M - m)²/4`.
Proof: the general lemma `Unification.Anthro.Price.wVar_le_of_bounds` in the upstream package `whole`. -/
theorem popVar_le (hN : 1 ≤ N) {x : Fin N → ℝ} {m M : ℝ} (hx : ∀ i, m ≤ x i ∧ x i ≤ M) :
    popVar x ≤ (M - m) ^ 2 / 4 := by
  have hne : (univ : Finset (Fin N)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
  rw [popVar_eq_wVar_local]
  exact Unification.Anthro.Price.wVar_le_of_bounds
    (Unification.Anthro.Price.unifWeight_sum hne)
    (fun i _ => Unification.Anthro.Price.unifWeight_nonneg univ i)
    (fun i _ => hx i)

end Spread

/-! ## With pooling -/

section Pooling

variable {N : ℕ}

/-- One period: factors `R` act, then a fraction `τ` of all wealth is pooled and shared equally. -/
def poolStep (τ : ℝ) (R w : Fin N → ℝ) (i : Fin N) : ℝ :=
  (1 - τ) * (R i * w i) + τ * (∑ j, R j * w j) / N

/-- Share of total wealth. -/
def share (w : Fin N → ℝ) (i : Fin N) : ℝ := w i / ∑ j, w j

/-- **Pooling conserves total wealth.** -/
theorem poolStep_sum (hN : 1 ≤ N) (τ : ℝ) (R w : Fin N → ℝ) :
    ∑ i, poolStep τ R w i = ∑ i, R i * w i := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  unfold poolStep
  rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

/-- **Share bounds after pooling.** With `N ≥ 1`, `0 < τ ≤ 1`, positive factors and positive
wealth, every share after one period lies in `[τ/N, 1 - τ + τ/N]`, and new wealth is positive. -/
theorem pooled_shares_bounds (hN : 1 ≤ N) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    {R w : Fin N → ℝ} (hR : ∀ i, 0 < R i) (hw : ∀ i, 0 < w i) (i : Fin N) :
    0 < poolStep τ R w i ∧ τ / N ≤ share (poolStep τ R w) i ∧
      share (poolStep τ R w) i ≤ 1 - τ + τ / N := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hne : (univ : Finset (Fin N)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
  set T := ∑ j, R j * w j with hT
  have hTpos : 0 < T := sum_pos (fun j _ => mul_pos (hR j) (hw j)) hne
  have hRi : 0 < R i * w i := mul_pos (hR i) (hw i)
  have hRiT : R i * w i ≤ T :=
    single_le_sum (f := fun j => R j * w j) (fun j _ => (mul_pos (hR j) (hw j)).le) (mem_univ i)
  have hsum : ∑ j, poolStep τ R w j = T := poolStep_sum hN τ R w
  have hpos : 0 < poolStep τ R w i := by
    unfold poolStep
    have : 0 ≤ (1 - τ) * (R i * w i) := mul_nonneg (by linarith) hRi.le
    have : 0 < τ * T / N := by positivity
    linarith
  refine ⟨hpos, ?_, ?_⟩
  · unfold share
    rw [hsum, le_div_iff₀ hTpos]
    unfold poolStep
    have : 0 ≤ (1 - τ) * (R i * w i) := mul_nonneg (by linarith) hRi.le
    have : τ / N * T = τ * T / N := by ring
    linarith
  · unfold share
    rw [hsum, div_le_iff₀ hTpos]
    unfold poolStep
    have : (1 - τ) * (R i * w i) ≤ (1 - τ) * T := mul_le_mul_of_nonneg_left hRiT (by linarith)
    have : (1 - τ + τ / N) * T = (1 - τ) * T + τ * T / N := by ring
    linarith

/-- Wealth after `t` periods under pooling, from `w₀`, with factors `R t` in period `t`. -/
def pooledOrbit (τ : ℝ) (R : ℕ → Fin N → ℝ) (w₀ : Fin N → ℝ) : ℕ → Fin N → ℝ
  | 0 => w₀
  | t + 1 => poolStep τ (R t) (pooledOrbit τ R w₀ t)

theorem pooledOrbit_pos (hN : 1 ≤ N) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    {R : ℕ → Fin N → ℝ} (hR : ∀ t i, 0 < R t i) {w₀ : Fin N → ℝ} (hw₀ : ∀ i, 0 < w₀ i) :
    ∀ t i, 0 < pooledOrbit τ R w₀ t i := by
  intro t
  induction t with
  | zero => exact hw₀
  | succ t ih => exact fun i => (pooled_shares_bounds hN hτ0 hτ1 (hR t) ih i).1

/-- **Pooling keeps the spread of log shares bounded.** For every sequence of positive factors,
at every time `t ≥ 1` the population variance of log shares is at most `(log(N/τ))²/4`. -/
theorem pooled_log_share_variance_bounded (hN : 1 ≤ N) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    {R : ℕ → Fin N → ℝ} (hR : ∀ t i, 0 < R t i) {w₀ : Fin N → ℝ} (hw₀ : ∀ i, 0 < w₀ i)
    (t : ℕ) :
    popVar (fun i => Real.log (share (pooledOrbit τ R w₀ (t + 1)) i)) ≤
      Real.log (N / τ) ^ 2 / 4 := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hpos := pooledOrbit_pos hN hτ0 hτ1 hR hw₀ t
  have hb := pooled_shares_bounds hN hτ0 hτ1 (hR t) hpos
  have hτN : 0 < τ / N := div_pos hτ0 hNpos
  have hle1 : 1 - τ + τ / N ≤ 1 := by
    have : τ / N ≤ τ := div_le_self hτ0.le (by exact_mod_cast hN)
    linarith
  have hrange : ∀ i, Real.log (τ / N) ≤ Real.log (share (pooledOrbit τ R w₀ (t + 1)) i) ∧
      Real.log (share (pooledOrbit τ R w₀ (t + 1)) i) ≤ 0 := by
    intro i
    obtain ⟨-, h1, h2⟩ := hb i
    exact ⟨Real.log_le_log hτN h1,
      Real.log_nonpos (le_trans hτN.le h1) (le_trans h2 hle1)⟩
  have := popVar_le hN hrange
  have hlog : Real.log (N / τ) = -Real.log (τ / N) := by
    rw [← Real.log_inv, inv_div]
  rw [hlog]
  simpa using this

/-- Subtracting a constant leaves the population variance unchanged.
Proof: the general lemma `Unification.Anthro.Price.wVar_sub_const` in the upstream package `whole`. -/
theorem popVar_sub_const (hN : 1 ≤ N) (x : Fin N → ℝ) (c : ℝ) :
    popVar (fun i => x i - c) = popVar x := by
  have hne : (univ : Finset (Fin N)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
  rw [popVar_eq_wVar_local, popVar_eq_wVar_local]
  exact Unification.Anthro.Price.wVar_sub_const (Unification.Anthro.Price.unifWeight_sum hne) x c

/-- **Pooling bounds the spread of log wealth too.** Same hypotheses as
`pooled_log_share_variance_bounded`; the population variance of log wealth at every time
`t ≥ 1` is at most `(log(N/τ))²/4`. -/
theorem pooled_log_wealth_variance_bounded (hN : 1 ≤ N) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    {R : ℕ → Fin N → ℝ} (hR : ∀ t i, 0 < R t i) {w₀ : Fin N → ℝ} (hw₀ : ∀ i, 0 < w₀ i)
    (t : ℕ) :
    popVar (fun i => Real.log (pooledOrbit τ R w₀ (t + 1) i)) ≤ Real.log (N / τ) ^ 2 / 4 := by
  have hpos := pooledOrbit_pos hN hτ0 hτ1 hR hw₀ (t + 1)
  have hne : (univ : Finset (Fin N)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
  have hT : 0 < ∑ j, pooledOrbit τ R w₀ (t + 1) j := sum_pos (fun j _ => hpos j) hne
  have hfun : (fun i => Real.log (share (pooledOrbit τ R w₀ (t + 1)) i)) =
      fun i => Real.log (pooledOrbit τ R w₀ (t + 1) i) -
        Real.log (∑ j, pooledOrbit τ R w₀ (t + 1) j) := by
    funext i
    unfold share
    rw [Real.log_div (hpos i).ne' hT.ne']
  have h := pooled_log_share_variance_bounded hN hτ0 hτ1 hR hw₀ t
  rwa [hfun, popVar_sub_const hN] at h

/-- **Without pooling the spread is unbounded (example).** Two people, `τ = 0`, factors `1` and
`r > 1` every period, starting equal: the population variance of log wealth is `(t·log r)²/4`
and tends to infinity. -/
theorem no_pooling_example {r : ℝ} (hr : 1 < r) :
    (∀ t, popVar (fun i => Real.log (pooledOrbit 0 (fun _ => ![1, r]) (fun _ => 1) t i)) =
      (t * Real.log r) ^ 2 / 4) ∧
    Tendsto (fun t : ℕ =>
      popVar (fun i => Real.log (pooledOrbit 0 (fun _ => ![1, r]) (fun _ => 1) t i)))
      atTop atTop := by
  have horb : ∀ t, pooledOrbit 0 (fun _ => ![1, r]) (fun _ => 1) t = ![1, r ^ t] := by
    intro t
    induction t with
    | zero => funext i; fin_cases i <;> simp [pooledOrbit]
    | succ t ih =>
      funext i
      change poolStep 0 ![1, r] (pooledOrbit 0 (fun _ => ![1, r]) (fun _ => 1) t) i = _
      rw [ih]
      fin_cases i <;> simp [poolStep, pow_succ, mul_comm]
  have hform : ∀ t : ℕ, popVar (fun i => Real.log (pooledOrbit 0 (fun _ => ![1, r])
      (fun _ => 1) t i)) = (t * Real.log r) ^ 2 / 4 := by
    intro t
    rw [horb t]
    simp [popVar, popMean, Fin.sum_univ_two, Real.log_pow]
    ring
  refine ⟨hform, ?_⟩
  simp_rw [hform]
  have hl : 0 < Real.log r := Real.log_pos hr
  have h1 : Tendsto (fun t : ℕ => (t : ℝ) * Real.log r) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hl
  exact ((tendsto_pow_atTop two_ne_zero).comp h1).atTop_div_const (by norm_num)

end Pooling

end

end Unification.Anthro.Commons.MultiplicativeLuck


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
