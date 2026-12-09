/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Contagion in a population of `N` (after Kandori 1992)

M. Kandori (1992), "Social Norms and Community Enforcement", *Review of Economic Studies* 59(1),
63–80 [verify]. `N` people (`N` even) are matched in pairs at random each period to play the prisoner's
dilemma with stage payoffs `b` (both cooperate), `b + g` (defect on a cooperator), `0` (both
defect) and `-l` (cooperate against a defector), `b > 0`, `g, l ≥ 0`. Nobody sees anything but
their own matches. *Contagion*: cooperate until you have seen a defection, then defect for ever.
A person who has seen a defection is *infected*.

This file replaces the four-person witness in `Community` by a bound for every `N ≥ 2`.

## The exposure bound (PROVED)

Let `k_t` be the number of infected people. It never falls, and, from any `k < N`, rises with
probability at least `p` in each period. For uniform random matching `p = 1/(N - 1)`: some
infected person other than the one whose incentives are being checked always defects, and is
matched with an uninfected person with probability `(N - k)/(N - 1) ≥ 1/(N - 1)` (NAMED PREMISE:
partners are uniform over the other `N - 1`; the matching step is not itself formalised). The
person under study may act in any way, so the law of `k_t` is given period by period by any
kernels `K t` satisfying these two conditions (`Kernel`).

* `kernel_drift` and `dist_drift`: the potential `(N - k)/p` falls in expectation by at least the
  probability that contagion is incomplete.
* `exposure_bound`: hence `∑_t P(k_t < N) ≤ E[(N - k_0)/p]`, for every horizon.
* `exposure_from_two`: starting from at least two infected people, `≤ (N - 2)/p`, which is
  `(N - 1)(N - 2)` for uniform matching.
* `exposure_value`: a person whose stage payoff is at most `(b + g)·P(k_t < N)` (they can gain
  only from a partner who still cooperates, and contagion is incomplete when one does: a BRIDGE
  from the matching model) has discounted value at most `(b + g)(N - 1)(N - 2)`, whatever
  `δ < 1`.

## On the path (PROVED, general `N`)

* `contagion_nash`: a first defection (worth at most `b + g` now), followed by any behaviour at
  all, is worth no more than cooperating for ever (`b/(1 - δ)`) whenever
  `(b + g)(1 + δ(N - 1)(N - 2))(1 - δ) ≤ b`.
* `contagion_nash_threshold`: in particular whenever `δ ≥ 1 - b/((b + g)(1 + (N - 1)(N - 2)))`.
  For `N = 4` this is `1 - b/(7(b + g))`, weaker than the sufficient four-person bound
  `1 - b/(2(b + g))` proved in `Community.contagion4_patient`. Neither is exact: the four-person
  boundary is the root of `(b + g)(3 + δ)(1 - δ) = b(3 - δ)`
  (`Community.contagion4_unprofitable_iff`).

The history before the first defection is all mutual cooperation, so the problem at the first
defection is the same as at time `0`; the result therefore covers a first defection at any date.

## Off the path, infected people (PROVED under a belief premise)

* `infected_defect` (PROVED; its belief bound is a NAMED PREMISE): an infected person who believes their current partner is infected with
  probability `π ≥ 1/(N - 1)` (NAMED PREMISE: at least one other person, the one seen defecting,
  is infected, and partners are uniform) does better by defecting now and for ever than by any
  plan that cooperates now, whenever `l ≥ (b + g)(N - 1)²(N - 2)`, for every `δ < 1`. This is the
  form of Kandori's condition that the sucker's loss be large relative to `g` and `N`. By the
  one-shot deviation principle for discounted games with bounded payoffs (BRIDGE, standard, not
  formalised) it makes contagion optimal for infected people.

## Sequential equilibrium (CONDITIONAL)

Contagion has two incentive constraints: cooperate while uninfected, defect once infected. An
uninfected person has seen only mutual cooperation, a history reached with probability one when
everyone follows contagion, so Bayes' rule fixes the belief that nobody is infected and the
constraint is the on-path one. Every infected person's history contains a match that was not
mutual cooperation, so somebody else is infected. `contagion_sequential` assembles the two
constraints: for `l ≥ (b + g)(N - 1)²(N - 2)` and `δ ≥ 1 - b/((b + g)(1 + (N - 1)(N - 2)))`.
It is CONDITIONAL on the named premises (the matching step, the payoff bound, the belief bound)
and on the one-shot deviation principle (BRIDGE). As in Kandori's Theorem 1, the sucker's loss
`l` must be large relative to `g` and `N`; patience alone is not enough here. Cooperation for all
payoffs with `δ` near `1` is the different result of Ellison (1994) [verify], which uses public
randomisation and is not formalised.
-/

namespace FortyTwo.Law.Enforcement.Contagion

open Finset

/-! ## Telescoping -/

/-- **PROVED. Drift sums.** If `e ≥ 0` and `e (t+1) ≤ e t - s t`, then
`∑_{t < T} s t ≤ e 0` for every `T`. -/
theorem drift_sum {e s : ℕ → ℝ} (he : ∀ t, 0 ≤ e t) (hd : ∀ t, e (t + 1) ≤ e t - s t) (T : ℕ) :
    ∑ t ∈ range T, s t ≤ e 0 := by
  have key : ∀ T, ∑ t ∈ range T, s t ≤ e 0 - e T := by
    intro T
    induction T with
    | zero => simp
    | succ n ih => rw [sum_range_succ]; linarith [hd n]
  linarith [key T, he T]

/-! ## The infected count -/

/-- **DEFINITION. Potential** `(N - k)/p`. -/
noncomputable def pot (N : ℕ) (p : ℝ) (k : ℕ) : ℝ := ((N : ℝ) - k) / p

/-- **DEFINITION. An admissible one-period law of the infected count** on `{0, …, N}`: rows are
probability vectors, the count never falls, and from `k < N` it rises with probability at least
`p`. (Row `0` never carries mass in the contagion model; it may be chosen to satisfy the
conditions.) -/
structure Kernel (N : ℕ) (p : ℝ) (K : ℕ → ℕ → ℝ) : Prop where
  nonneg : ∀ k k', 0 ≤ K k k'
  row_sum : ∀ k ∈ range (N + 1), ∑ k' ∈ range (N + 1), K k k' = 1
  mono : ∀ k k', k' < k → K k k' = 0
  advance : ∀ k, k < N → p ≤ ∑ k' ∈ range (N + 1) with k < k', K k k'

/-- **DEFINITION. Probability that contagion is incomplete** under the law `μ` on `{0, …, N}`. -/
def incomplete (N : ℕ) (μ : ℕ → ℝ) : ℝ := ∑ k ∈ range N, μ k

/-- **PROVED. One-step drift from a single state.** -/
theorem kernel_drift {N : ℕ} {p : ℝ} {K : ℕ → ℕ → ℝ} (hp : 0 < p) (hK : Kernel N p K) {k : ℕ}
    (hk : k ∈ range (N + 1)) :
    ∑ k' ∈ range (N + 1), K k k' * pot N p k' ≤ pot N p k - if k < N then 1 else 0 := by
  -- rewrite `pot k' = pot k - (k' - k)/p`
  have hsplit : ∑ k' ∈ range (N + 1), K k k' * pot N p k' =
      pot N p k - (∑ k' ∈ range (N + 1), K k k' * ((k' : ℝ) - k)) / p := by
    have : ∀ k', K k k' * pot N p k' = K k k' * pot N p k - K k k' * ((k' : ℝ) - k) / p := by
      intro k'; unfold pot; field_simp; ring
    rw [sum_congr rfl (fun k' _ => this k'), sum_sub_distrib, ← sum_mul, hK.row_sum k hk, one_mul,
      sum_div]
  -- the expected rise is at least the probability of rising
  have hrise : ∑ k' ∈ range (N + 1) with k < k', K k k' ≤
      ∑ k' ∈ range (N + 1), K k k' * ((k' : ℝ) - k) := by
    rw [sum_filter]
    apply sum_le_sum
    intro k' _
    split_ifs with h
    · have : (1 : ℝ) ≤ (k' : ℝ) - k := by
        have : (k : ℝ) + 1 ≤ k' := by exact_mod_cast h
        linarith
      nlinarith [hK.nonneg k k']
    · rcases lt_or_eq_of_le (not_lt.mp h) with h' | h'
      · rw [hK.mono k k' h']; simp
      · rw [h']; simp
  rw [hsplit]
  split_ifs with hkN
  · have := hK.advance k hkN
    have h2 : 1 ≤ (∑ k' ∈ range (N + 1), K k k' * ((k' : ℝ) - k)) / p := by
      rw [le_div_iff₀ hp]; linarith
    linarith
  · have h0 : 0 ≤ ∑ k' ∈ range (N + 1) with k < k', K k k' :=
      sum_nonneg (fun _ _ => hK.nonneg _ _)
    have : 0 ≤ (∑ k' ∈ range (N + 1), K k k' * ((k' : ℝ) - k)) / p :=
      div_nonneg (by linarith) hp.le
    linarith

/-- **PROVED. One-step drift of a law.** If `μ' = μ K` with `μ ≥ 0`, the expected potential
falls by at least the probability that contagion is incomplete. -/
theorem dist_drift {N : ℕ} {p : ℝ} {K : ℕ → ℕ → ℝ} (hp : 0 < p) (hK : Kernel N p K)
    {μ μ' : ℕ → ℝ} (hμ : ∀ k, 0 ≤ μ k)
    (hstep : ∀ k', μ' k' = ∑ k ∈ range (N + 1), μ k * K k k') :
    ∑ k' ∈ range (N + 1), μ' k' * pot N p k' ≤
      ∑ k ∈ range (N + 1), μ k * pot N p k - incomplete N μ := by
  simp_rw [hstep, sum_mul]
  rw [sum_comm]
  simp_rw [mul_assoc, ← mul_sum]
  have hinc : incomplete N μ = ∑ k ∈ range (N + 1), μ k * (if k < N then 1 else 0) := by
    unfold incomplete
    rw [sum_range_succ]
    simp only [lt_irrefl, ite_false, mul_zero, add_zero, mul_ite, mul_one]
    apply sum_congr rfl
    intro k hk
    simp [mem_range.mp hk]
  rw [hinc, ← sum_sub_distrib]
  apply sum_le_sum
  intro k hk
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left (kernel_drift hp hK hk) (hμ k)

/-- **PROVED.** Helper: the potential is nonnegative on `{0, …, N}`. -/
lemma pot_nonneg {N : ℕ} {p : ℝ} (hp : 0 < p) {k : ℕ} (hk : k ∈ range (N + 1)) :
    0 ≤ pot N p k := by
  unfold pot
  have : (k : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hk)
  exact div_nonneg (by linarith) hp.le

/-- **PROVED. The exposure bound.** If the laws `μ t` of the infected count evolve by admissible
kernels from a nonnegative `μ 0`, then for every horizon `T`,
`∑_{t < T} P(k_t < N) ≤ E_{μ 0}[(N - k)/p]`. -/
theorem exposure_bound {N : ℕ} {p : ℝ} (hp : 0 < p) {K : ℕ → ℕ → ℕ → ℝ}
    (hK : ∀ t, Kernel N p (K t)) {μ : ℕ → ℕ → ℝ} (h0 : ∀ k, 0 ≤ μ 0 k)
    (hstep : ∀ t k', μ (t + 1) k' = ∑ k ∈ range (N + 1), μ t k * K t k k') (T : ℕ) :
    ∑ t ∈ range T, incomplete N (μ t) ≤ ∑ k ∈ range (N + 1), μ 0 k * pot N p k := by
  have hnn : ∀ t k, 0 ≤ μ t k := by
    intro t
    induction t with
    | zero => exact h0
    | succ n ih =>
      intro k'
      rw [hstep]
      exact sum_nonneg (fun k _ => mul_nonneg (ih k) ((hK n).nonneg k k'))
  apply drift_sum (e := fun t => ∑ k ∈ range (N + 1), μ t k * pot N p k)
  · intro t
    exact sum_nonneg (fun k hk => mul_nonneg (hnn t k) (pot_nonneg hp hk))
  · intro t
    exact dist_drift hp (hK t) (hnn t) (hstep t)

/-- **PROVED. Starting from at least two infected.** If `μ 0` is a probability law on
`{2, …, N}`, the expected potential is at most `(N - 2)/p`. -/
theorem exposure_from_two {N : ℕ} {p : ℝ} (hp : 0 < p) {μ₀ : ℕ → ℝ} (h0 : ∀ k, 0 ≤ μ₀ k)
    (hsupp : ∀ k, k < 2 → μ₀ k = 0) (hsum : ∑ k ∈ range (N + 1), μ₀ k = 1) :
    ∑ k ∈ range (N + 1), μ₀ k * pot N p k ≤ ((N : ℝ) - 2) / p := by
  have : ∀ k ∈ range (N + 1), μ₀ k * pot N p k ≤ μ₀ k * (((N : ℝ) - 2) / p) := by
    intro k _
    by_cases hk : k < 2
    · rw [hsupp k hk]; simp
    · apply mul_le_mul_of_nonneg_left _ (h0 k)
      unfold pot
      apply div_le_div_of_nonneg_right _ hp.le
      have : (2 : ℝ) ≤ k := by exact_mod_cast not_lt.mp hk
      linarith
  calc ∑ k ∈ range (N + 1), μ₀ k * pot N p k
      ≤ ∑ k ∈ range (N + 1), μ₀ k * (((N : ℝ) - 2) / p) := sum_le_sum this
    _ = ((N : ℝ) - 2) / p := by rw [← sum_mul, hsum, one_mul]

/-- **PROVED. For uniform matching** (`p = 1/(N - 1)`, `N ≥ 2`) the bound is `(N - 1)(N - 2)`. -/
theorem uniform_bound {N : ℕ} (hN : 2 ≤ N) :
    ((N : ℝ) - 2) / (1 / ((N : ℝ) - 1)) = ((N : ℝ) - 1) * ((N : ℝ) - 2) := by
  have : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have h : (N : ℝ) - 1 ≠ 0 := by linarith
  field_simp

/-- **PROVED. The discounted value of a stream exposed to contagion.** Let the infected count
start from a law on `{2, …, N}` and evolve by kernels admissible for `p = 1/(N - 1)`. If a
person's stage payoffs satisfy `-l ≤ x t ≤ (b + g)·P(k_t < N)`, then for every `δ ∈ [0, 1)` the
discounted value `∑ δ^t x t` is at most `(b + g)(N - 1)(N - 2)`. -/
theorem exposure_value {N : ℕ} (hN : 2 ≤ N) {b g l δ : ℝ} (hbg : 0 ≤ b + g) (hδ0 : 0 ≤ δ)
    (hδ1 : δ < 1) {K : ℕ → ℕ → ℕ → ℝ} (hK : ∀ t, Kernel N (1 / ((N : ℝ) - 1)) (K t))
    {μ : ℕ → ℕ → ℝ} (h0 : ∀ k, 0 ≤ μ 0 k) (hsupp : ∀ k, k < 2 → μ 0 k = 0)
    (hsum : ∑ k ∈ range (N + 1), μ 0 k = 1)
    (hstep : ∀ t k', μ (t + 1) k' = ∑ k ∈ range (N + 1), μ t k * K t k k')
    {x : ℕ → ℝ} (hlo : ∀ t, -l ≤ x t) (hhi : ∀ t, x t ≤ (b + g) * incomplete N (μ t)) :
    ∑' t, δ ^ t * x t ≤ (b + g) * (((N : ℝ) - 1) * ((N : ℝ) - 2)) := by
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hp : (0 : ℝ) < 1 / ((N : ℝ) - 1) := by apply div_pos one_pos; linarith
  set A := ((N : ℝ) - 1) * ((N : ℝ) - 2) with hA
  have hexp : ∀ T, ∑ t ∈ range T, incomplete N (μ t) ≤ A := by
    intro T
    have := exposure_bound hp hK h0 hstep T
    have h2 := exposure_from_two hp h0 hsupp hsum
    rw [uniform_bound hN] at h2
    linarith
  have hinc_nn : ∀ t, 0 ≤ incomplete N (μ t) := by
    intro t
    have := exposure_bound hp hK h0 hstep (t + 1)
    -- nonnegativity of each law
    have hnn : ∀ t k, 0 ≤ μ t k := by
      intro t
      induction t with
      | zero => exact h0
      | succ n ih =>
        intro k'
        rw [hstep]
        exact sum_nonneg (fun k _ => mul_nonneg (ih k) ((hK n).nonneg k k'))
    exact sum_nonneg (fun k _ => hnn t k)
  -- the upper sequence `(b + g) · P(k_t < N)` is summable with sum at most `(b + g) A`
  set y : ℕ → ℝ := fun t => (b + g) * incomplete N (μ t) with hy
  have hy_nn : ∀ t, 0 ≤ y t := fun t => mul_nonneg hbg (hinc_nn t)
  have hy_part : ∀ T, ∑ t ∈ range T, y t ≤ (b + g) * A := by
    intro T; rw [hy, ← mul_sum]; exact mul_le_mul_of_nonneg_left (hexp T) hbg
  have hy_sum : Summable y := summable_of_sum_range_le hy_nn hy_part
  -- the stream itself is bounded, hence summable against `δ^t`
  have hinc_le : ∀ t, incomplete N (μ t) ≤ A := by
    intro t
    have := hexp (t + 1)
    rw [sum_range_succ] at this
    have : 0 ≤ ∑ s ∈ range t, incomplete N (μ s) := sum_nonneg (fun s _ => hinc_nn s)
    linarith
  have hbound : ∀ t, ‖x t‖ ≤ abs l + (b + g) * A := by
    intro t
    rw [Real.norm_eq_abs, abs_le]
    have h1 := hhi t
    have h2 := mul_le_mul_of_nonneg_left (hinc_le t) hbg
    have h3 : 0 ≤ (b + g) * A := le_trans (mul_nonneg hbg (hinc_nn t)) h2
    constructor
    · linarith [hlo t, le_abs_self l]
    · linarith [abs_nonneg l]
  have hx_sum : Summable (fun t => δ ^ t * x t) := by
    have hg : Summable (fun t => (abs l + (b + g) * A) * δ ^ t) :=
      (summable_geometric_of_lt_one hδ0 hδ1).mul_left _
    refine Summable.of_norm_bounded hg (fun t => ?_)
    rw [norm_mul, norm_pow, Real.norm_eq_abs, abs_of_nonneg hδ0, mul_comm]
    exact mul_le_mul_of_nonneg_right (hbound t) (pow_nonneg hδ0 t)
  have hpt : ∀ t, δ ^ t * x t ≤ y t := by
    intro t
    have hδt0 : 0 ≤ δ ^ t := pow_nonneg hδ0 t
    have hδt1 : δ ^ t ≤ 1 := pow_le_one₀ hδ0 hδ1.le
    calc δ ^ t * x t ≤ δ ^ t * y t := mul_le_mul_of_nonneg_left (hhi t) hδt0
      _ ≤ 1 * y t := mul_le_mul_of_nonneg_right hδt1 (hy_nn t)
      _ = y t := one_mul _
  calc ∑' t, δ ^ t * x t ≤ ∑' t, y t := hx_sum.tsum_le_tsum hpt hy_sum
    _ ≤ (b + g) * A := hy_sum.tsum_le_of_sum_range_le hy_part

/-! ## On the path -/

/-- **PROVED. Contagion deters a first defection, for every `N ≥ 2`.** A first defection pays at
most `b + g` now (`x₀`); afterwards the infected count starts from at least two (the defector
and their partner) and the defector's stage payoffs `x t` satisfy the exposure conditions,
whatever the defector does. If `(b + g)(1 + δ(N - 1)(N - 2))(1 - δ) ≤ b`, the defection is worth
no more than cooperating for ever, `b/(1 - δ)`. -/
theorem contagion_nash {N : ℕ} (hN : 2 ≤ N) {b g l δ x₀ : ℝ} (hbg : 0 ≤ b + g) (hδ0 : 0 ≤ δ)
    (hδ1 : δ < 1) {K : ℕ → ℕ → ℕ → ℝ} (hK : ∀ t, Kernel N (1 / ((N : ℝ) - 1)) (K t))
    {μ : ℕ → ℕ → ℝ} (h0 : ∀ k, 0 ≤ μ 0 k) (hsupp : ∀ k, k < 2 → μ 0 k = 0)
    (hsum : ∑ k ∈ range (N + 1), μ 0 k = 1)
    (hstep : ∀ t k', μ (t + 1) k' = ∑ k ∈ range (N + 1), μ t k * K t k k')
    {x : ℕ → ℝ} (hlo : ∀ t, -l ≤ x t) (hhi : ∀ t, x t ≤ (b + g) * incomplete N (μ t))
    (hx₀ : x₀ ≤ b + g)
    (hδ : (b + g) * (1 + δ * (((N : ℝ) - 1) * ((N : ℝ) - 2))) * (1 - δ) ≤ b) :
    x₀ + δ * ∑' t, δ ^ t * x t ≤ b / (1 - δ) := by
  have h1 : 0 < 1 - δ := by linarith
  have hv := exposure_value hN hbg hδ0 hδ1 hK h0 hsupp hsum hstep hlo hhi
  have : x₀ + δ * ∑' t, δ ^ t * x t ≤
      (b + g) * (1 + δ * (((N : ℝ) - 1) * ((N : ℝ) - 2))) := by
    have := mul_le_mul_of_nonneg_left hv hδ0
    nlinarith
  rw [le_div_iff₀ h1]
  nlinarith

/-- **PROVED. An explicit patience threshold.** With `b > 0`, `g ≥ 0`, `N ≥ 2`, the condition of
`contagion_nash` holds for every `δ ∈ [1 - b/((b + g)(1 + (N - 1)(N - 2))), 1)`. The
threshold is sufficient, not necessary. -/
theorem contagion_nash_threshold {N : ℕ} (hN : 2 ≤ N) {b g δ : ℝ} (hb : 0 < b) (hg : 0 ≤ g)
    (hδ1 : δ < 1)
    (hδ : 1 - b / ((b + g) * (1 + ((N : ℝ) - 1) * ((N : ℝ) - 2))) ≤ δ) :
    (b + g) * (1 + δ * (((N : ℝ) - 1) * ((N : ℝ) - 2))) * (1 - δ) ≤ b := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  set A := ((N : ℝ) - 1) * ((N : ℝ) - 2) with hA
  have hA0 : 0 ≤ A := mul_nonneg (by linarith) (by linarith)
  have hM : 0 < (b + g) * (1 + A) := mul_pos (by linarith) (by linarith)
  have h1 : (1 - δ) ≤ b / ((b + g) * (1 + A)) := by linarith
  rw [le_div_iff₀ hM] at h1
  have h2 : 1 + δ * A ≤ 1 + A := by nlinarith
  have h3 : 0 ≤ 1 - δ := by linarith
  calc (b + g) * (1 + δ * A) * (1 - δ) ≤ (b + g) * (1 + A) * (1 - δ) := by
        apply mul_le_mul_of_nonneg_right _ h3
        exact mul_le_mul_of_nonneg_left h2 (by linarith)
    _ = (1 - δ) * ((b + g) * (1 + A)) := by ring
    _ ≤ b := h1

/-! ## Off the path: infected people -/

/-- **PROVED. Infected people defect.** (The hypothesis `π ≥ 1/(N - 1)` is the NAMED PREMISE on
beliefs stated in the module docstring.) An infected person believes
their current partner is infected with probability `π ∈ [1/(N - 1), 1]`. Cooperating now pays
`b` against an uninfected partner and `-l` against an infected one, and is followed by a stream
`x` satisfying the exposure conditions (another infected person, the one seen defecting, keeps
contagion going whatever this person does). Defecting now pays `b + g` or `0` and is followed by
defecting for ever, whose stage payoffs `z t ≥ 0`. If `l ≥ (b + g)(N - 1)²(N - 2)`, defecting
now and for ever is at least as good, for every `δ ∈ [0, 1)`. -/
theorem infected_defect {N : ℕ} (hN : 2 ≤ N) {b g l δ π : ℝ} (hg : 0 ≤ g) (hbg : 0 ≤ b + g)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hπ : 1 / ((N : ℝ) - 1) ≤ π) (hπ1 : π ≤ 1)
    (hl : (b + g) * (((N : ℝ) - 1) ^ 2 * ((N : ℝ) - 2)) ≤ l)
    {K : ℕ → ℕ → ℕ → ℝ} (hK : ∀ t, Kernel N (1 / ((N : ℝ) - 1)) (K t))
    {μ : ℕ → ℕ → ℝ} (h0 : ∀ k, 0 ≤ μ 0 k) (hsupp : ∀ k, k < 2 → μ 0 k = 0)
    (hsum : ∑ k ∈ range (N + 1), μ 0 k = 1)
    (hstep : ∀ t k', μ (t + 1) k' = ∑ k ∈ range (N + 1), μ t k * K t k k')
    {x z : ℕ → ℝ} (hlo : ∀ t, -l ≤ x t) (hhi : ∀ t, x t ≤ (b + g) * incomplete N (μ t))
    (hz : ∀ t, 0 ≤ z t) :
    (1 - π) * b + π * (-l) + δ * ∑' t, δ ^ t * x t ≤
      (1 - π) * (b + g) + π * 0 + δ * ∑' t, δ ^ t * z t := by
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  set A := ((N : ℝ) - 1) * ((N : ℝ) - 2) with hA
  have hA0 : 0 ≤ A := mul_nonneg (by linarith) (by linarith)
  have hv := exposure_value hN hbg hδ0 hδ1 hK h0 hsupp hsum hstep hlo hhi
  have hzv : 0 ≤ ∑' t, δ ^ t * z t := tsum_nonneg (fun t => mul_nonneg (pow_nonneg hδ0 t) (hz t))
  -- `π · l ≥ (b + g) A ≥ δ · value`
  have hπl : (b + g) * A ≤ π * l := by
    have hpos : 0 < (N : ℝ) - 1 := by linarith
    have hπ' : 1 ≤ π * ((N : ℝ) - 1) := by rwa [div_le_iff₀ hpos] at hπ
    have hl0 : 0 ≤ l := le_trans (mul_nonneg hbg (mul_nonneg (sq_nonneg _) (by linarith))) hl
    have : (b + g) * A * 1 ≤ (b + g) * A * (π * ((N : ℝ) - 1)) :=
      mul_le_mul_of_nonneg_left hπ' (mul_nonneg hbg hA0)
    have e : (b + g) * A * (π * ((N : ℝ) - 1)) = π * ((b + g) * (((N : ℝ) - 1) ^ 2 * ((N : ℝ) - 2))) := by
      rw [hA]; ring
    have : π * ((b + g) * (((N : ℝ) - 1) ^ 2 * ((N : ℝ) - 2))) ≤ π * l :=
      mul_le_mul_of_nonneg_left hl (by linarith [hπ, div_pos one_pos hpos])
    linarith
  have hδv : δ * ∑' t, δ ^ t * x t ≤ (b + g) * A := by
    have h1 := mul_le_mul_of_nonneg_left hv hδ0
    have h2 : δ * ((b + g) * A) ≤ (b + g) * A :=
      mul_le_of_le_one_left (mul_nonneg hbg hA0) hδ1.le
    linarith
  have hgπ : 0 ≤ (1 - π) * g := mul_nonneg (by linarith) hg
  nlinarith [mul_nonneg hδ0 hzv]

/-! ## Both constraints together -/

/-- **CONDITIONAL. Contagion as a sequential equilibrium (both incentive constraints).** Under
the premises of `contagion_nash` (for the uninfected, whose belief is the on-path one) and of
`infected_defect` (for the infected), with `b > 0`, `g ≥ 0`,
`δ ≥ 1 - b/((b + g)(1 + (N - 1)(N - 2)))` and `l ≥ (b + g)(N - 1)²(N - 2)`: a first defection is
worth no more than cooperating for ever, and an infected person does at least as well defecting
now and for ever as by any plan that cooperates now. Premises: the matching step and payoff bound
(NAMED PREMISE / BRIDGE, see the module docstring), the belief bound for the infected, and the
one-shot deviation principle (BRIDGE) to pass from these one-step comparisons to optimality. -/
theorem contagion_sequential {N : ℕ} (hN : 2 ≤ N) {b g l δ π x₀ : ℝ} (hb : 0 < b) (hg : 0 ≤ g)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hδ : 1 - b / ((b + g) * (1 + ((N : ℝ) - 1) * ((N : ℝ) - 2))) ≤ δ)
    (hl : (b + g) * (((N : ℝ) - 1) ^ 2 * ((N : ℝ) - 2)) ≤ l)
    {K : ℕ → ℕ → ℕ → ℝ} (hK : ∀ t, Kernel N (1 / ((N : ℝ) - 1)) (K t))
    -- after a first defection (on the path)
    {μ : ℕ → ℕ → ℝ} (h0 : ∀ k, 0 ≤ μ 0 k) (hsupp : ∀ k, k < 2 → μ 0 k = 0)
    (hsum : ∑ k ∈ range (N + 1), μ 0 k = 1)
    (hstep : ∀ t k', μ (t + 1) k' = ∑ k ∈ range (N + 1), μ t k * K t k k')
    {x : ℕ → ℝ} (hlo : ∀ t, -l ≤ x t) (hhi : ∀ t, x t ≤ (b + g) * incomplete N (μ t))
    (hx₀ : x₀ ≤ b + g)
    -- at an infected person's history
    (hπ : 1 / ((N : ℝ) - 1) ≤ π) (hπ1 : π ≤ 1)
    {K' : ℕ → ℕ → ℕ → ℝ} (hK' : ∀ t, Kernel N (1 / ((N : ℝ) - 1)) (K' t))
    {ν : ℕ → ℕ → ℝ} (h0' : ∀ k, 0 ≤ ν 0 k) (hsupp' : ∀ k, k < 2 → ν 0 k = 0)
    (hsum' : ∑ k ∈ range (N + 1), ν 0 k = 1)
    (hstep' : ∀ t k', ν (t + 1) k' = ∑ k ∈ range (N + 1), ν t k * K' t k k')
    {y z : ℕ → ℝ} (hylo : ∀ t, -l ≤ y t) (hyhi : ∀ t, y t ≤ (b + g) * incomplete N (ν t))
    (hz : ∀ t, 0 ≤ z t) :
    x₀ + δ * ∑' t, δ ^ t * x t ≤ b / (1 - δ) ∧
      (1 - π) * b + π * (-l) + δ * ∑' t, δ ^ t * y t ≤
        (1 - π) * (b + g) + π * 0 + δ * ∑' t, δ ^ t * z t := by
  have hbg : 0 ≤ b + g := by linarith
  exact ⟨contagion_nash hN hbg hδ0 hδ1 hK h0 hsupp hsum hstep hlo hhi hx₀
      (contagion_nash_threshold hN hb hg hδ1 hδ),
    infected_defect hN hg hbg hδ0 hδ1 hπ hπ1 hl hK' h0' hsupp' hsum' hstep' hylo hyhi hz⟩

end FortyTwo.Law.Enforcement.Contagion
