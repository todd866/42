/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib

/-!
# Revenue equivalence, and first-price versus second-price with uniform values

## Revenue equivalence (Myerson 1981; Riley and Samuelson 1981)

With independent private values, each bidder's problem in any auction reduces to an *interim*
mechanism: given her value `v` in an interval `[lo, hi]`, she wins with probability `Q v`
and pays `P v` in expectation (expectations over the other bidders' values). Bayesian
incentive compatibility is `IsIC`: reporting the true value is a best report.

* `payment_unique`: two incentive-compatible interim mechanisms with the same allocation
  `Q` and the same payment of the lowest type have the same payment at *every* value.
* `expected_revenue_eq`: hence two auctions that give every bidder the same interim
  allocation and the same lowest-type payment raise the same expected revenue, for any
  distribution of values supported on `[lo, hi]`.

The proof is elementary: incentive compatibility sandwiches utility differences,
`(v - w) Q w ≤ U v - U w ≤ (v - w) Q v`; the difference of two utility functions then
varies by at most `(v - w)(Q v - Q w)` between `w ≤ v`, and summing over a partition of
`[lo, v]` into `N` equal steps bounds it by `(v - lo)(Q v - Q lo)/N` for every `N`.
No integral or derivative is used.

## First-price versus second-price, `n = m + 1` bidders with i.i.d. uniform values

* `winProb_measure`: if the other `m` bidders bid `m/(m+1)` times their values, the
  probability that all of them bid below `x` is `winProb m x` (computed from the product of
  `m` uniform distributions on `[0, 1]`).
* `firstPrice_equilibrium`: against those strategies, bidding `m/(m+1)` times one's own
  value maximises expected utility over all bids: `(n-1)/n · v` is a symmetric
  Bayes–Nash equilibrium of the first-price auction.
* `firstPrice_IC`, `secondPrice_IC`, `firstPrice_secondPrice_payments_eq`: both auctions
  give the same interim allocation `v^m` and both are incentive compatible; the equality of
  interim payments is then an instance of `payment_unique` (an illustration: the closed forms
  already agree).
* `firstPrice_revenue`, `secondPrice_revenue`: both expected revenues equal
  `(n-1)/(n+1)`.

## References

* R. B. Myerson (1981), "Optimal auction design", *Mathematics of Operations Research*
  6(1), 58–73.
* J. G. Riley and W. F. Samuelson (1981), "Optimal auctions", *American Economic Review*
  71(3), 381–392.
* W. Vickrey (1961), "Counterspeculation, auctions, and competitive sealed tenders",
  *Journal of Finance* 16(1), 8–37 (the uniform first-price equilibrium).
-/

namespace FortyTwo.Economics.RevenueEquivalence

open Set MeasureTheory

/-! ### Revenue equivalence -/

/-- DEFINITION. Interim utility of a bidder with value `v` reporting truthfully. -/
def util (Q P : ℝ → ℝ) (v : ℝ) : ℝ := v * Q v - P v

/-- DEFINITION. Interim (Bayesian) incentive compatibility on `[lo, hi]`. -/
def IsIC (lo hi : ℝ) (Q P : ℝ → ℝ) : Prop :=
  ∀ v ∈ Icc lo hi, ∀ w ∈ Icc lo hi, v * Q w - P w ≤ util Q P v

/-- PROVED (helper). Incentive compatibility sandwiches utility differences between `(v - w) Q w` and `(v - w) Q v`. -/
lemma util_sandwich {lo hi : ℝ} {Q P : ℝ → ℝ} (h : IsIC lo hi Q P) {v w : ℝ}
    (hv : v ∈ Icc lo hi) (hw : w ∈ Icc lo hi) :
    (v - w) * Q w ≤ util Q P v - util Q P w ∧ util Q P v - util Q P w ≤ (v - w) * Q v := by
  have h1 := h v hv w hw
  have h2 := h w hw v hv
  unfold util at *
  constructor <;> nlinarith

/-- PROVED (helper). Two IC payment rules with one allocation differ in utility by at most `(v - w)(Q v - Q w)`. -/
lemma diff_bound {lo hi : ℝ} {Q P₁ P₂ : ℝ → ℝ} (h₁ : IsIC lo hi Q P₁) (h₂ : IsIC lo hi Q P₂)
    {v w : ℝ} (hv : v ∈ Icc lo hi) (hw : w ∈ Icc lo hi) :
    |(util Q P₁ v - util Q P₂ v) - (util Q P₁ w - util Q P₂ w)| ≤ (v - w) * (Q v - Q w) := by
  obtain ⟨a1, a2⟩ := util_sandwich h₁ hv hw
  obtain ⟨b1, b2⟩ := util_sandwich h₂ hv hw
  rw [abs_le]
  constructor <;> nlinarith

/-- PROVED (helper). A real bounded in absolute value by `C / N` for every positive `N` is zero. -/
lemma eq_zero_of_le_div {x C : ℝ} (h : ∀ N : ℕ, 0 < N → |x| ≤ C / N) : x = 0 := by
  by_contra hx
  have hpos : 0 < |x| := abs_pos.2 hx
  obtain ⟨N, hN⟩ := exists_nat_gt (C / |x|)
  have hN0 : (0 : ℝ) < N := lt_of_le_of_lt (by
    have := h 1 one_pos
    simp only [Nat.cast_one, div_one] at this
    exact div_nonneg (hpos.le.trans this) hpos.le) hN
  have h1 := h N (by exact_mod_cast hN0)
  rw [div_lt_iff₀ hpos] at hN
  rw [le_div_iff₀ hN0] at h1
  linarith

/-- BRIDGE (payoff and payment equivalence; Myerson 1981, Riley and Samuelson 1981), proved
here. Two incentive-compatible interim mechanisms on `[lo, hi]` with the same allocation `Q`
and the same payment of the lowest type have the same payment at every value. -/
theorem payment_unique {lo hi : ℝ} {Q P₁ P₂ : ℝ → ℝ} (h₁ : IsIC lo hi Q P₁)
    (h₂ : IsIC lo hi Q P₂) (h0 : P₁ lo = P₂ lo) : ∀ v ∈ Icc lo hi, P₁ v = P₂ v := by
  intro v hv
  have hlo : lo ∈ Icc lo hi := ⟨le_rfl, hv.1.trans hv.2⟩
  set D : ℝ → ℝ := fun x => util Q P₁ x - util Q P₂ x
  have hD0 : D lo = 0 := by simp [D, util, h0]
  have key : ∀ N : ℕ, 0 < N → |D v| ≤ (v - lo) * (Q v - Q lo) / N := by
    intro N hN
    have hNr : (0 : ℝ) < N := by exact_mod_cast hN
    let x : ℕ → ℝ := fun k => lo + k * ((v - lo) / N)
    have hx0 : x 0 = lo := by simp [x]
    have hxN : x N = v := by simp only [x]; field_simp; ring
    have hxmem : ∀ k, k ≤ N → x k ∈ Icc lo hi := by
      intro k hk
      have hstep : 0 ≤ (v - lo) / N := div_nonneg (by linarith [hv.1]) hNr.le
      have hk' : (k : ℝ) ≤ N := by exact_mod_cast hk
      constructor
      · simp only [x]; nlinarith
      · have : x k ≤ v := by
          simp only [x]
          have : (k : ℝ) * ((v - lo) / N) ≤ N * ((v - lo) / N) :=
            mul_le_mul_of_nonneg_right hk' hstep
          rw [mul_div_cancel₀ _ hNr.ne'] at this
          linarith
        exact this.trans hv.2
    have htel : D v - D lo = ∑ k ∈ Finset.range N, (D (x (k + 1)) - D (x k)) := by
      rw [Finset.sum_range_sub (fun k => D (x k)), hxN, hx0]
    have htelQ : ∑ k ∈ Finset.range N, ((v - lo) / N) * (Q (x (k + 1)) - Q (x k)) =
        (v - lo) / N * (Q v - Q lo) := by
      rw [← Finset.mul_sum, Finset.sum_range_sub (fun k => Q (x k)), hxN, hx0]
    have hstepeq : ∀ k, x (k + 1) - x k = (v - lo) / N := by
      intro k; simp only [x]; push_cast; ring
    calc |D v| = |D v - D lo| := by rw [hD0, sub_zero]
      _ = |∑ k ∈ Finset.range N, (D (x (k + 1)) - D (x k))| := by rw [htel]
      _ ≤ ∑ k ∈ Finset.range N, |D (x (k + 1)) - D (x k)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range N, ((v - lo) / N) * (Q (x (k + 1)) - Q (x k)) := by
          apply Finset.sum_le_sum
          intro k hk
          rw [Finset.mem_range] at hk
          have := diff_bound h₁ h₂ (hxmem (k + 1) hk) (hxmem k hk.le)
          rw [hstepeq] at this
          exact this
      _ = (v - lo) * (Q v - Q lo) / N := by rw [htelQ]; ring
  have hDv : D v = 0 := eq_zero_of_le_div key
  simp only [D, util] at hDv
  linarith

/-- BRIDGE (revenue equivalence; Myerson 1981, Riley and Samuelson 1981), proved here at
the interim level. If two auctions give every bidder `i` the same interim allocation `Q i`,
both are incentive compatible on `[lo, hi]`, and the lowest type pays the same in both, then
for any distributions of values `μ i` supported on `[lo, hi]` the expected revenues
`∑ i, E[P i]` coincide. -/
theorem expected_revenue_eq {ι : Type*} [Fintype ι] {lo hi : ℝ} (Q P P' : ι → ℝ → ℝ)
    (μ : ι → Measure ℝ) (hIC : ∀ i, IsIC lo hi (Q i) (P i)) (hIC' : ∀ i, IsIC lo hi (Q i) (P' i))
    (h0 : ∀ i, P i lo = P' i lo) (hsupp : ∀ i, μ i (Icc lo hi)ᶜ = 0) :
    ∑ i, ∫ v, P i v ∂(μ i) = ∑ i, ∫ v, P' i v ∂(μ i) := by
  apply Finset.sum_congr rfl
  intro i _
  apply integral_congr_ae
  have hae : ∀ᵐ v ∂(μ i), v ∈ Icc lo hi := by
    rw [ae_iff]; exact hsupp i
  filter_upwards [hae] with v hv
  exact payment_unique (hIC i) (hIC' i) (h0 i) v hv

/-! ### Uniform values: the first-price equilibrium -/

/-- DEFINITION. The equilibrium bid factor `m/(m+1) = (n-1)/n` with `n = m + 1` bidders. -/
noncomputable def c (m : ℕ) : ℝ := (m : ℝ) / (m + 1)

/-- DEFINITION. Clamp to `[0, 1]`. -/
noncomputable def clamp01 (y : ℝ) : ℝ := max 0 (min y 1)

/-- DEFINITION. Probability that `m` others, bidding `c m` times uniform values, all bid
below `x` (see `winProb_measure`). -/
noncomputable def winProb (m : ℕ) (x : ℝ) : ℝ := clamp01 (x / c m) ^ m

/-- PROVED (helper). The bid factor is positive. -/
lemma c_pos {m : ℕ} (hm : 1 ≤ m) : 0 < c m := by
  unfold c; apply div_pos <;> [exact_mod_cast hm; positivity]

/-- PROVED (helper). Lebesgue measure of the set of points below `a` in `[0, 1]`. -/
lemma volume_Iio_inter (a : ℝ) :
    volume (Iio a ∩ Icc (0 : ℝ) 1) = ENNReal.ofReal (clamp01 a) := by
  unfold clamp01
  rcases le_or_gt a 0 with h | h
  · have : Iio a ∩ Icc (0 : ℝ) 1 = ∅ := by
      ext t; simp only [mem_inter_iff, mem_Iio, mem_Icc, mem_empty_iff_false, iff_false]
      intro ⟨h1, h2, _⟩; linarith
    rw [this, measure_empty, max_eq_left (by simp [h]), ENNReal.ofReal_zero]
  · rcases le_or_gt a 1 with h1 | h1
    · have : Iio a ∩ Icc (0 : ℝ) 1 = Ico 0 a := by
        ext t; simp only [mem_inter_iff, mem_Iio, mem_Icc, mem_Ico]
        constructor
        · rintro ⟨h2, h3, _⟩; exact ⟨h3, h2⟩
        · rintro ⟨h2, h3⟩; exact ⟨h3, h2, by linarith⟩
      rw [this, Real.volume_Ico, min_eq_left h1, max_eq_right h.le, sub_zero]
    · have : Iio a ∩ Icc (0 : ℝ) 1 = Icc 0 1 := by
        ext t; simp only [mem_inter_iff, mem_Iio, mem_Icc]
        constructor
        · rintro ⟨_, h3⟩; exact h3
        · rintro ⟨h2, h3⟩; exact ⟨by linarith, h2, h3⟩
      rw [this, Real.volume_Icc, min_eq_right h1.le, max_eq_right zero_le_one, sub_zero]

/-- PROVED. If the `m ≥ 1` other bidders have independent values uniform on `[0, 1]` and bid
`c m` times their values, the probability that all of them bid below `x` is `winProb m x`. -/
theorem winProb_measure {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    (Measure.pi (fun _ : Fin m => volume.restrict (Icc (0 : ℝ) 1)))
      {v | ∀ j, c m * v j < x} = ENNReal.ofReal (winProb m x) := by
  have hset : {v : Fin m → ℝ | ∀ j, c m * v j < x} = Set.pi univ (fun _ => Iio (x / c m)) := by
    ext v
    simp only [mem_setOf_eq, mem_pi, mem_univ, true_implies, mem_Iio]
    refine forall_congr' fun j => ?_
    rw [lt_div_iff₀ (c_pos hm), mul_comm]
  rw [hset, Measure.pi_pi]
  simp only [Measure.restrict_apply measurableSet_Iio, volume_Iio_inter, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  unfold winProb
  rw [ENNReal.ofReal_pow (by unfold clamp01; exact le_max_left _ _)]

/-- PROVED (helper). The Bernoulli-type inequality behind the uniform equilibrium:
`(m + 1) v y^m - m y^(m+1) ≤ v^(m+1)` for nonnegative `v` and `y`. -/
lemma key_ineq (m : ℕ) {v y : ℝ} (hv : 0 ≤ v) (hy : 0 ≤ y) :
    (m + 1) * v * y ^ m - m * y ^ (m + 1) ≤ v ^ (m + 1) := by
  rcases hy.lt_or_eq with hy | hy
  · have hb := one_add_mul_le_pow (a := v / y - 1) (by
      have : 0 ≤ v / y := div_nonneg hv hy.le
      linarith) (m + 1)
    have hyp : 0 < y ^ (m + 1) := pow_pos hy _
    have h1 : (1 + (v / y - 1)) ^ (m + 1) = v ^ (m + 1) / y ^ (m + 1) := by
      rw [add_sub_cancel, div_pow]
    rw [h1, le_div_iff₀ hyp] at hb
    have h2 : (1 + ((m + 1 : ℕ) : ℝ) * (v / y - 1)) * y ^ (m + 1) =
        (m + 1) * v * y ^ m - m * y ^ (m + 1) := by
      push_cast
      rw [pow_succ]
      field_simp
      ring
    linarith
  · subst hy
    rcases m with _ | m
    · simp
    · simp only [Nat.cast_add, Nat.cast_one, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        not_false_eq_true, zero_pow, mul_zero, sub_zero]
      positivity

/-- PROVED (helper). Win probability at the equilibrium bid of value `v` is `v^m`. -/
lemma winProb_of_mem {m : ℕ} (hm : 1 ≤ m) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    winProb m (c m * v) = v ^ m := by
  unfold winProb clamp01
  rw [mul_div_cancel_left₀ _ (c_pos hm).ne', min_eq_left hv.2, max_eq_right hv.1]

/-- BRIDGE (Vickrey 1961), proved here. With `n = m + 1 ≥ 2` bidders whose values are
independent and uniform on `[0, 1]`, if the other bidders bid `(n-1)/n` times their values,
then for a bidder with value `v` no bid `x` gives higher expected utility than bidding
`(n-1)/n · v`. -/
theorem firstPrice_equilibrium {m : ℕ} (hm : 1 ≤ m) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1)
    (x : ℝ) : (v - x) * winProb m x ≤ (v - c m * v) * winProb m (c m * v) := by
  rw [winProb_of_mem hm hv]
  have hc := c_pos hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hcm : c m * (m + 1) = m := by unfold c; field_simp
  -- right-hand side is `v^(m+1)/(m+1)`
  have hR : (v - c m * v) * v ^ m = v ^ (m + 1) / (m + 1) := by
    unfold c; field_simp; ring
  rw [hR]
  obtain ⟨y, rfl⟩ : ∃ y, x = c m * y := ⟨x / c m, by field_simp⟩
  unfold winProb clamp01
  rw [mul_div_cancel_left₀ _ hc.ne']
  have hm0 : (0 : ℝ) < m + 1 := by positivity
  rcases le_or_gt y 0 with h0 | h0
  · rw [max_eq_left (by simp [h0]), zero_pow (by omega), mul_zero]
    exact div_nonneg (pow_nonneg hv.1 _) hm0.le
  rcases le_or_gt y 1 with h1 | h1
  · rw [min_eq_left h1, max_eq_right h0.le, le_div_iff₀ hm0]
    have := key_ineq m hv.1 h0.le
    have e : (v - c m * y) * y ^ m * (m + 1) = (m + 1) * v * y ^ m - m * y ^ (m + 1) := by
      rw [pow_succ]; linear_combination (-(y * y ^ m)) * hcm
    rw [e]; exact this
  · rw [min_eq_right h1.le, max_eq_right zero_le_one, one_pow, mul_one, le_div_iff₀ hm0]
    have := key_ineq m hv.1 zero_le_one
    simp only [one_pow, mul_one] at this
    have e : (v - c m * y) * (m + 1) = (m + 1) * v - m * y := by
      linear_combination (-y) * hcm
    rw [e]; nlinarith

/-! ### Both auctions as interim mechanisms -/

/-- DEFINITION. Interim allocation in both auctions: win probability `v^m`. -/
def alloc (m : ℕ) (v : ℝ) : ℝ := v ^ m

/-- DEFINITION. First-price interim payment: own bid times win probability. -/
noncomputable def payFP (m : ℕ) (v : ℝ) : ℝ := c m * v * v ^ m

/-- DEFINITION. Second-price interim payment: the expected highest other value when it is
below `v`, `∫₀^v t · m t^(m-1) dt` (`m t^(m-1)` is the density of the highest of `m`
uniform values; this density is taken as given, not derived from the product measure). -/
noncomputable def paySP (m : ℕ) (v : ℝ) : ℝ := ∫ t in (0 : ℝ)..v, t * (m * t ^ (m - 1))

/-- PROVED (helper). Closed form of the second-price interim payment. -/
lemma paySP_eq {m : ℕ} (hm : 1 ≤ m) (v : ℝ) : paySP m v = c m * v * v ^ m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  unfold paySP c
  have : (fun t : ℝ => t * (((k + 1 : ℕ) : ℝ) * t ^ (k + 1 - 1))) =
      fun t => ((k + 1 : ℕ) : ℝ) * t ^ (k + 1) := by
    funext t; simp only [Nat.add_sub_cancel]; ring
  rw [this, intervalIntegral.integral_const_mul, integral_pow]
  push_cast
  field_simp
  ring

/-- PROVED (helper). The first-price auction with equilibrium bids is incentive compatible as an
interim mechanism (a consequence of `firstPrice_equilibrium`). -/
theorem firstPrice_IC {m : ℕ} (hm : 1 ≤ m) : IsIC 0 1 (alloc m) (payFP m) := by
  intro v hv w hw
  have := firstPrice_equilibrium hm hv (c m * w)
  rw [winProb_of_mem hm hw, winProb_of_mem hm hv] at this
  unfold util alloc payFP
  linarith

/-- PROVED (helper). The second-price auction is incentive compatible as an interim mechanism. -/
theorem secondPrice_IC {m : ℕ} (hm : 1 ≤ m) : IsIC 0 1 (alloc m) (paySP m) := by
  intro v hv w hw
  unfold util alloc
  rw [paySP_eq hm, paySP_eq hm]
  have hk := key_ineq m hv.1 hw.1
  have hm0 : (0 : ℝ) < m + 1 := by positivity
  have hcm : c m * (m + 1) = m := by unfold c; field_simp
  have e1 : (v * w ^ m - c m * w * w ^ m) * (m + 1) = (m + 1) * v * w ^ m - m * w ^ (m + 1) := by
    rw [pow_succ]; linear_combination (-(w * w ^ m)) * hcm
  have e2 : (v * v ^ m - c m * v * v ^ m) * (m + 1) = v ^ (m + 1) := by
    rw [pow_succ]; linear_combination (-(v * v ^ m)) * hcm
  have : (v * w ^ m - c m * w * w ^ m) * (m + 1) ≤ (v * v ^ m - c m * v * v ^ m) * (m + 1) := by
    rw [e1, e2]; exact hk
  exact le_of_mul_le_mul_right this hm0

/-- ILLUSTRATION (revenue equivalence instance). First-price and second-price interim payments
coincide on `[0, 1]`, obtained from `payment_unique` (both incentive compatible, same
allocation, both pay `0` at value `0`). -/
theorem firstPrice_secondPrice_payments_eq {m : ℕ} (hm : 1 ≤ m) :
    ∀ v ∈ Icc (0 : ℝ) 1, payFP m v = paySP m v :=
  payment_unique (firstPrice_IC hm) (secondPrice_IC hm) (by
    rw [paySP_eq hm]; simp [payFP])

/-- DEFINITION. Expected revenue with `m + 1` symmetric bidders, values uniform on `[0, 1]`:
`(m + 1)` times the expected interim payment. -/
noncomputable def revenue (m : ℕ) (P : ℝ → ℝ) : ℝ := (m + 1) * ∫ v in (0 : ℝ)..1, P v

/-- BRIDGE (Vickrey 1961), proved here. First-price expected revenue with `n = m + 1`
uniform bidders is `(n-1)/(n+1)`. -/
theorem firstPrice_revenue {m : ℕ} (hm : 1 ≤ m) : revenue m (payFP m) = m / (m + 2) := by
  unfold revenue payFP c
  have : (fun v : ℝ => (m : ℝ) / (m + 1) * v * v ^ m) = fun v => (m : ℝ) / (m + 1) * v ^ (m + 1) := by
    funext v; ring
  rw [this, intervalIntegral.integral_const_mul, integral_pow]
  push_cast
  field_simp
  ring

/-- BRIDGE (Vickrey 1961), proved here. Second-price expected revenue with `n = m + 1`
uniform bidders is also `(n-1)/(n+1)`. -/
theorem secondPrice_revenue {m : ℕ} (hm : 1 ≤ m) : revenue m (paySP m) = m / (m + 2) := by
  have : paySP m = payFP m := funext fun v => by rw [paySP_eq hm]; rfl
  rw [this, firstPrice_revenue hm]

end FortyTwo.Economics.RevenueEquivalence
