/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

set_option linter.unusedSectionVars false

/-!
# Crawford–Sobel strategic information transmission: the uniform-quadratic case

A sender knows a state `θ` drawn uniformly from `[0, 1]`. A receiver who does not see
`θ` chooses an action `y`. The receiver's loss is `(y - θ)²`; the sender's loss is
`(y - θ - b)²`, with bias `b > 0`. Talk is free and unverifiable.

A partition equilibrium with `N` intervals is a sequence of boundaries
`0 = a₀ < a₁ < … < a_N = 1`: types in `[aᵢ, aᵢ₊₁]` send message `i`, the receiver answers
message `i` with the midpoint `mᵢ = (aᵢ + aᵢ₊₁) / 2`, and every sender type weakly prefers
the action of its own interval to the action of every other interval
(`IsPartitionEq`). The midpoint is the receiver's best reply: among all actions it
uniquely minimises the receiver's loss integrated over the interval
(`receiver_midpoint_optimal`).

* `boundary_arbitrage`: at an interior boundary the boundary type is indifferent, which
  forces `a_{i+1} - a_i = a_i - a_{i-1} + 4b`.
* `partitionEq_exists_iff`: a partition equilibrium with `N ≥ 1` intervals exists iff
  `2 N (N - 1) b < 1`.
* `feasible_iff_lt_root`: the condition is `N < (1 + √(1 + 2/b)) / 2`.
* `partitionEq_exists_iff_le_max`: the feasible numbers of intervals are exactly
  `1, …, maxIntervals b`, where `maxIntervals b = ⌈(√(1 + 2/b) - 1) / 2⌉₊`, the
  closed form `N(b) = ⌈-1/2 + (1/2)(1 + 2/b)^{1/2}⌉` of the source.
* `informative_iff`, `two_le_maxIntervals_iff`: a partition equilibrium with two or more
  intervals exists iff `b < 1/4`; for `b ≥ 1/4` only babbling remains.

Scope. The theorem quantifies over partition profiles. Crawford and Sobel also prove
that every equilibrium of the game is partitional (their Theorem 1 [verify]); that step is not
formalised here.

Author's reading (THESIS, not proved here): the sender's private state is a coordinate of
a richer whole, and the message space the bias permits is a finite record of it. The
number of distinguishable records falls as `b` grows: the record resolution is set by
the conflict of interest, not by the size of the state space.

## Reference
* V. P. Crawford & J. Sobel, *Strategic information transmission*, Econometrica 50
  (1982), 1431–1451. The uniform-quadratic example and the formula for `N(b)` appear in
  Section 4. [verify: section number]
-/

open Real Set intervalIntegral
open scoped BigOperators

namespace Unification.Signalling.GameTheory.CrawfordSobel

noncomputable section

/-- DEFINITION. Receiver action on interval `i`: its midpoint. -/
def mid (a : ℕ → ℝ) (i : ℕ) : ℝ := (a i + a (i + 1)) / 2

/-- DEFINITION. A partition equilibrium with `N` intervals in the uniform-quadratic game with
bias `b`: boundaries from `0` to `1`, strictly increasing, receiver plays the midpoint, and
every type in interval `i` weakly prefers `mid a i` to `mid a j` for every interval `j`. -/
def IsPartitionEq (b : ℝ) (N : ℕ) (a : ℕ → ℝ) : Prop :=
  a 0 = 0 ∧ a N = 1 ∧ (∀ i, i < N → a i < a (i + 1)) ∧
    ∀ i, i < N → ∀ θ, a i ≤ θ → θ ≤ a (i + 1) → ∀ j, j < N →
      (mid a i - (θ + b)) ^ 2 ≤ (mid a j - (θ + b)) ^ 2

/-! ### The receiver's best reply -/

/-- `∫_l^r (y - θ)² dθ = ((y - l)³ - (y - r)³) / 3`. -/
theorem integral_sq_loss (y l r : ℝ) :
    ∫ θ in l..r, (y - θ) ^ 2 = ((y - l) ^ 3 - (y - r) ^ 3) / 3 := by
  have hderiv : ∀ x ∈ uIcc l r,
      HasDerivAt (fun θ => -(y - θ) ^ 3 / 3) ((y - x) ^ 2) x := by
    intro x _
    have h1 : HasDerivAt (fun θ => y - θ) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub y
    have h2 := (h1.pow 3).neg.div_const 3
    convert h2 using 1
    ring
  rw [integral_eq_sub_of_hasDerivAt hderiv]
  · ring
  · exact (Continuous.intervalIntegrable (by continuity) _ _)

/-- PROVED. On an interval `[l, r]` with `l < r`, the receiver's integrated loss
`∫ (y - θ)² dθ` equals the loss at the midpoint plus `(r - l)(y - m)²`; so the midpoint is
the unique minimiser. -/
theorem receiver_midpoint_optimal {l r : ℝ} (hlr : l < r) (y : ℝ) :
    ∫ θ in l..r, (y - θ) ^ 2 =
        (∫ θ in l..r, ((l + r) / 2 - θ) ^ 2) + (r - l) * (y - (l + r) / 2) ^ 2 ∧
      (y ≠ (l + r) / 2 →
        ∫ θ in l..r, ((l + r) / 2 - θ) ^ 2 < ∫ θ in l..r, (y - θ) ^ 2) := by
  have hid : ∫ θ in l..r, (y - θ) ^ 2 =
      (∫ θ in l..r, ((l + r) / 2 - θ) ^ 2) + (r - l) * (y - (l + r) / 2) ^ 2 := by
    rw [integral_sq_loss, integral_sq_loss]
    ring
  refine ⟨hid, fun hy => ?_⟩
  rw [hid]
  have : 0 < (y - (l + r) / 2) ^ 2 := by
    have : y - (l + r) / 2 ≠ 0 := sub_ne_zero.mpr hy
    positivity
  have : 0 < (r - l) * (y - (l + r) / 2) ^ 2 := mul_pos (by linarith) this
  linarith

/-! ### Necessity: boundary arbitrage and the recurrence -/

/-- PROVED. In a partition equilibrium the type at an interior boundary `a (k+1)` is
indifferent, so `a (k+2) - a (k+1) = a (k+1) - a k + 4b`. -/
theorem boundary_arbitrage {b : ℝ} {N : ℕ} {a : ℕ → ℝ} (h : IsPartitionEq b N a)
    {k : ℕ} (hk : k + 2 ≤ N) : a (k + 2) = 2 * a (k + 1) - a k + 4 * b := by
  obtain ⟨_, _, hmono, hopt⟩ := h
  have hlt0 := hmono k (by omega)
  have hlt1 := hmono (k + 1) (by omega)
  set θ := a (k + 1)
  -- θ is the top of interval `k` and the bottom of interval `k + 1`.
  have h1 := hopt k (by omega) θ hlt0.le le_rfl (k + 1) (by omega)
  have h2 := hopt (k + 1) (by omega) θ le_rfl hlt1.le k (by omega)
  have hsq : (mid a k - (θ + b)) ^ 2 = (mid a (k + 1) - (θ + b)) ^ 2 := le_antisymm h1 h2
  have hne : mid a k - (θ + b) - (mid a (k + 1) - (θ + b)) ≠ 0 := by
    unfold mid
    intro h0
    have : a k + a (k + 1) = a (k + 1) + a (k + 1 + 1) := by linarith
    linarith
  have hprod : (mid a k - (θ + b) - (mid a (k + 1) - (θ + b))) *
      (mid a k - (θ + b) + (mid a (k + 1) - (θ + b))) = 0 := by
    linear_combination hsq
  have hsum := (mul_eq_zero.mp hprod).resolve_left hne
  unfold mid at hsum
  simp only [θ] at hsum
  have : a (k + 1 + 1) = a (k + 2) := rfl
  linarith

/-- PROVED. The boundaries of a partition equilibrium follow
`a k = k a₁ + 2 k (k - 1) b` for `k ≤ N`. -/
theorem boundary_closed_form {b : ℝ} {N : ℕ} {a : ℕ → ℝ} (h : IsPartitionEq b N a) :
    ∀ k, k ≤ N → a k = k * a 1 + 2 * k * (k - 1) * b := by
  have h0 : a 0 = 0 := h.1
  have key : ∀ k, k + 1 ≤ N →
      a k = k * a 1 + 2 * k * (k - 1) * b ∧
        a (k + 1) = (k + 1 : ℕ) * a 1 + 2 * (k + 1 : ℕ) * ((k + 1 : ℕ) - 1) * b := by
    intro k
    induction k with
    | zero => intro _; refine ⟨by simp [h0], by simp⟩
    | succ k ih =>
      intro hk
      obtain ⟨ihk, ihk1⟩ := ih (by omega)
      refine ⟨ihk1, ?_⟩
      have hr := boundary_arbitrage h (k := k) (by omega)
      have : a (k + 1 + 1) = a (k + 2) := rfl
      rw [this, hr, ihk, ihk1]
      push_cast
      ring
  intro k hk
  rcases Nat.eq_zero_or_pos k with rfl | hpos
  · simp [h0]
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    exact (key j hk).2

/-- PROVED. A partition equilibrium with `N ≥ 1` intervals forces `2 N (N - 1) b < 1`. -/
theorem partitionEq_condition {b : ℝ} {N : ℕ} (hN : 1 ≤ N) {a : ℕ → ℝ}
    (h : IsPartitionEq b N a) : 2 * N * (N - 1) * b < 1 := by
  have hcf := boundary_closed_form h N le_rfl
  have hN1 : a N = 1 := h.2.1
  have ha1 : 0 < a 1 := by
    have := h.2.2.1 0 (by omega)
    simpa [h.1] using this
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  rw [hN1] at hcf
  nlinarith

/-! ### Sufficiency: the explicit boundaries -/

/-- DEFINITION. Candidate boundaries `a k = k c + 2 k (k - 1) b` with
`c = (1 - 2N(N-1)b) / N`. -/
def bounds (b : ℝ) (N : ℕ) (k : ℕ) : ℝ :=
  k * ((1 - 2 * N * (N - 1) * b) / N) + 2 * k * (k - 1) * b

theorem bounds_step (b : ℝ) (N k : ℕ) :
    bounds b N (k + 1) - bounds b N k = (1 - 2 * N * (N - 1) * b) / N + 4 * k * b := by
  unfold bounds; push_cast; ring

theorem bounds_strictMono {b : ℝ} (hb : 0 < b) {N : ℕ} (hc : 0 < (1 - 2 * N * (N - 1) * b) / N) :
    StrictMono (bounds b N) := by
  apply strictMono_nat_of_lt_succ
  intro k
  have := bounds_step b N k
  have : (0 : ℝ) ≤ 4 * k * b := by positivity
  linarith

/-- The arbitrage identity holds for the candidate boundaries at every `k`. -/
theorem bounds_arbitrage (b : ℝ) (N k : ℕ) :
    mid (bounds b N) k + mid (bounds b N) (k + 1) = 2 * (bounds b N (k + 1) + b) := by
  unfold mid bounds; push_cast; ring

/-- PROVED. If `2 N (N - 1) b < 1` with `N ≥ 1` and `b > 0`, the candidate boundaries form a
partition equilibrium with `N` intervals. -/
theorem bounds_isPartitionEq {b : ℝ} (hb : 0 < b) {N : ℕ} (hN : 1 ≤ N)
    (hcond : 2 * N * (N - 1) * b < 1) : IsPartitionEq b N (bounds b N) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hc : 0 < (1 - 2 * N * (N - 1) * b) / N := div_pos (by linarith) hNpos
  have hmono := bounds_strictMono hb hc
  have hmid : StrictMono (mid (bounds b N)) := by
    intro i j hij
    unfold mid
    have h1 := hmono hij
    have h2 := hmono (Nat.succ_lt_succ hij)
    linarith
  refine ⟨by simp [bounds], ?_, fun i _ => hmono (Nat.lt_succ_self i), ?_⟩
  · unfold bounds
    field_simp
    ring
  · intro i hi θ hθl hθr j hj
    set m := mid (bounds b N)
    set t := θ + b
    -- `(m j - t)² - (m i - t)² = (m j - m i)(m j + m i - 2t)`.
    have hfac : (m j - t) ^ 2 - (m i - t) ^ 2 = (m j - m i) * (m j + m i - 2 * t) := by ring
    rcases lt_trichotomy j i with hji | rfl | hij
    · -- `j < i`: `m j < m i` and `m j + m i ≤ m (i-1) + m i = 2 (a i + b) ≤ 2t`.
      obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      have h1 : m j - m (i' + 1) < 0 := sub_neg.mpr (hmid hji)
      have h2 : m j ≤ m i' := hmid.monotone (by omega)
      have h3 := bounds_arbitrage b N i'
      have h4 : m j + m (i' + 1) - 2 * t ≤ 0 := by simp only [m, t] at *; linarith
      nlinarith
    · exact le_rfl
    · -- `i < j`: `m i < m j` and `m j + m i ≥ m i + m (i+1) = 2 (a (i+1) + b) ≥ 2t`.
      have h1 : 0 < m j - m i := sub_pos.mpr (hmid hij)
      have h2 : m (i + 1) ≤ m j := hmid.monotone (by omega)
      have h3 := bounds_arbitrage b N i
      have h4 : 0 ≤ m j + m i - 2 * t := by simp only [m, t] at *; linarith
      nlinarith

/-- PROVED. With bias `b > 0` and `N ≥ 1`, a partition equilibrium with exactly `N`
intervals exists iff `2 N (N - 1) b < 1`. -/
theorem partitionEq_exists_iff {b : ℝ} (hb : 0 < b) {N : ℕ} (hN : 1 ≤ N) :
    (∃ a, IsPartitionEq b N a) ↔ 2 * N * (N - 1) * b < 1 :=
  ⟨fun ⟨_, h⟩ => partitionEq_condition hN h, fun h => ⟨_, bounds_isPartitionEq hb hN h⟩⟩

/-! ### The largest number of intervals -/

/-- PROVED. For `b > 0` and `N ≥ 1`, `2 N (N - 1) b < 1 ↔ N < (1 + √(1 + 2/b)) / 2`. -/
theorem feasible_iff_lt_root {b : ℝ} (hb : 0 < b) {N : ℕ} (hN : 1 ≤ N) :
    2 * N * (N - 1) * b < 1 ↔ (N : ℝ) < (1 + √(1 + 2 / b)) / 2 := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hs0 : 0 ≤ 1 + 2 / b := by positivity
  have hsq : (√(1 + 2 / b)) ^ 2 = 1 + 2 / b := Real.sq_sqrt hs0
  have hs : 0 ≤ √(1 + 2 / b) := Real.sqrt_nonneg _
  constructor
  · intro h
    -- `(2N - 1)² = 4N(N-1) + 1 < 2/b + 1`.
    have hlt : (2 * (N : ℝ) - 1) ^ 2 < (√(1 + 2 / b)) ^ 2 := by
      rw [hsq]
      have : 4 * (N : ℝ) * (N - 1) < 2 / b := by
        rw [lt_div_iff₀ hb]; linarith
      nlinarith
    by_contra hge
    push Not at hge
    have h2 : √(1 + 2 / b) ≤ 2 * (N : ℝ) - 1 := by linarith
    have := pow_le_pow_left₀ hs h2 2
    linarith
  · intro h
    have h1 : 2 * (N : ℝ) - 1 < √(1 + 2 / b) := by linarith
    have h2 : (2 * (N : ℝ) - 1) ^ 2 < (√(1 + 2 / b)) ^ 2 :=
      pow_lt_pow_left₀ h1 (by linarith) (by norm_num)
    rw [hsq] at h2
    have h3 : 4 * (N : ℝ) * (N - 1) < 2 / b := by nlinarith
    rw [lt_div_iff₀ hb] at h3
    linarith

/-- DEFINITION. The Crawford–Sobel bound `N(b) = ⌈-1/2 + (1/2)√(1 + 2/b)⌉`. -/
def maxIntervals (b : ℝ) : ℕ := ⌈(√(1 + 2 / b) - 1) / 2⌉₊

/-- PROVED. For `b > 0`, a partition equilibrium with `N ≥ 1` intervals exists iff
`N ≤ maxIntervals b`; and `maxIntervals b ≥ 1`. -/
theorem partitionEq_exists_iff_le_max {b : ℝ} (hb : 0 < b) {N : ℕ} (hN : 1 ≤ N) :
    (∃ a, IsPartitionEq b N a) ↔ N ≤ maxIntervals b := by
  rw [partitionEq_exists_iff hb hN, feasible_iff_lt_root hb hN]
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
  rw [maxIntervals, Nat.add_one_le_iff, Nat.lt_ceil]
  push_cast
  constructor <;> intro h <;> linarith

theorem one_le_maxIntervals {b : ℝ} (hb : 0 < b) : 1 ≤ maxIntervals b := by
  have := (partitionEq_exists_iff_le_max hb (le_refl 1)).mp
    ⟨_, bounds_isPartitionEq hb (le_refl 1) (by norm_num)⟩
  exact this

/-- PROVED. A larger bias never permits more intervals. -/
theorem maxIntervals_antitone {b b' : ℝ} (hb : 0 < b) (hbb' : b ≤ b') :
    maxIntervals b' ≤ maxIntervals b := by
  have hb' : 0 < b' := lt_of_lt_of_le hb hbb'
  have h1 := one_le_maxIntervals hb'
  have hfeas := (partitionEq_exists_iff_le_max hb' h1).mpr le_rfl
  rw [partitionEq_exists_iff hb' h1] at hfeas
  apply (partitionEq_exists_iff_le_max hb h1).mp
  rw [partitionEq_exists_iff hb h1]
  have : (0 : ℝ) ≤ 2 * (maxIntervals b' : ℝ) * ((maxIntervals b' : ℝ) - 1) := by
    have : (1 : ℝ) ≤ maxIntervals b' := by exact_mod_cast h1
    have : (0 : ℝ) ≤ (maxIntervals b' : ℝ) - 1 := by linarith
    positivity
  nlinarith

/-- BRIDGE (Crawford & Sobel 1982, uniform-quadratic case). Informative communication,
a partition equilibrium with at least two intervals, exists iff `b < 1/4`. Equivalently, for
`b ≥ 1/4` every partition equilibrium is babbling (one interval). -/
theorem informative_iff {b : ℝ} (hb : 0 < b) :
    (∃ N, 2 ≤ N ∧ ∃ a, IsPartitionEq b N a) ↔ b < 1 / 4 := by
  constructor
  · rintro ⟨N, hN, hex⟩
    have h := (partitionEq_exists_iff hb (by omega : 1 ≤ N)).mp hex
    have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have : 4 * b ≤ 2 * N * (N - 1) * b := by
      have : (4 : ℝ) ≤ 2 * N * (N - 1) := by nlinarith
      nlinarith
    linarith
  · intro h
    refine ⟨2, le_rfl, (partitionEq_exists_iff hb (by norm_num)).mpr ?_⟩
    push_cast
    linarith

/-- BRIDGE (Crawford & Sobel 1982). `maxIntervals b ≥ 2` iff `b < 1/4`. -/
theorem two_le_maxIntervals_iff {b : ℝ} (hb : 0 < b) : 2 ≤ maxIntervals b ↔ b < 1 / 4 := by
  rw [← partitionEq_exists_iff_le_max hb (by norm_num), partitionEq_exists_iff hb (by norm_num)]
  push_cast
  constructor <;> intro h <;> linarith

end

end Unification.Signalling.GameTheory.CrawfordSobel

#print axioms Unification.Signalling.GameTheory.CrawfordSobel.integral_sq_loss
#print axioms Unification.Signalling.GameTheory.CrawfordSobel.receiver_midpoint_optimal
#print axioms Unification.Signalling.GameTheory.CrawfordSobel.boundary_arbitrage
#print axioms Unification.Signalling.GameTheory.CrawfordSobel.boundary_closed_form
#print axioms Unification.Signalling.GameTheory.CrawfordSobel.partitionEq_condition
#print axioms Unification.Signalling.GameTheory.CrawfordSobel.bounds_isPartitionEq
#print axioms Unification.Signalling.GameTheory.CrawfordSobel.partitionEq_exists_iff
#print axioms Unification.Signalling.GameTheory.CrawfordSobel.feasible_iff_lt_root
#print axioms Unification.Signalling.GameTheory.CrawfordSobel.partitionEq_exists_iff_le_max
#print axioms Unification.Signalling.GameTheory.CrawfordSobel.one_le_maxIntervals
#print axioms Unification.Signalling.GameTheory.CrawfordSobel.maxIntervals_antitone
#print axioms Unification.Signalling.GameTheory.CrawfordSobel.informative_iff
#print axioms Unification.Signalling.GameTheory.CrawfordSobel.two_le_maxIntervals_iff
