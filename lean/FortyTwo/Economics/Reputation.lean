/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib

/-!
# Slow reputations: Bayesian repair time, investment, horizons and renaming

Buyers (individuals) are unsure of the reliability `θ` of a seller's product: their belief is
`Beta(a, b)`, with prior mean `a / (a + b)` and *prior strength* `a + b` (the number of past
outcomes the belief is worth). Each period one unit is sold and buyers observe whether it worked.
After `n` periods with `k` successes their belief is `Beta(a + k, b + n - k)`, with posterior mean
`(a + k) / (a + b + n)`.

The persons deciding whether to invest in reliability are the owners and the managers they
hire; "the seller" below is shorthand for them.

## Main results

* `expected_posterior_mean`: if true reliability is now `θ'`, the expected posterior mean after
  `n` periods is exactly `(a + θ' n) / (a + b + n)` (expectation over the binomial number of
  successes).
* `repair_iff`: the expected posterior mean exceeds a target `m` (with `a/(a+b) ≤ m < θ'`)
  exactly from period `repairTime = ⌊((a + b) m - a)/(θ' - m)⌋₊ + 1` on.
* `repair_threshold_scales`: the threshold equals `(a + b)(m - μ₀)/(θ' - m)` for prior mean
  `μ₀`: proportional to prior strength.
* `repairTime_mono_record`: after a bad record of `L` periods with expected success share
  `θ_bad ≤ m < θ'`, the repair time is monotone in `L`.
* `repairTime_ge_record`: with prior mean at most `m < θ'`, the repair time after a record of
  length `L` is at least `L (m - θ_bad)/(θ' - m)`.
* `pays_iff`: for `0 ≤ δ < 1`, an investment costing `I` now, which yields a premium `π` in
  every period from `T` on, has positive present value iff `I < δ^T π / (1 - δ)`; `pays_iff_record` combines this with
  the repair time.
* `manager_pv`, `manager_never_invests`, `horizon_gap`: a manager whose tenure is `H` periods
  values the premium at `∑_{t=T}^{H-1} δ^t π`, zero when `H ≤ T`; the gap from the owners'
  valuation is exactly `δ^{max T H} π / (1 - δ)` (for `0 ≤ δ < 1`; `manager_pv` needs `δ < 1`).
* `rename_*`: with a rename that buyers link to the old record with weight `λ` (a discounted
  prior, `Beta(λ a, λ b)`), the repair time is that of prior strength `λ (a + b)`: unchanged
  at `λ = 1`, monotone in `λ`.

## Scope

The repair time is the first period in which the *expected* posterior mean exceeds `m`; the
expected first-passage time of the random posterior is not computed. The partial link is
modelled as a discounted ("power") prior; a probability-`λ` mixture of priors is not a Beta
distribution, so this is a modelling choice (labelled NAMED PREMISE in the documentation).

## References

* S. Tadelis (1999), "What's in a name? Reputation as a tradeable asset", *American Economic
  Review* 89(3), 548–563, doi 10.1257/aer.89.3.548 (bibliography checked; only the
  abstract was read).
* J. G. Ibrahim and M.-H. Chen (2000), "Power prior distributions for regression models",
  *Statistical Science* 15(1), 46–60 [verify] (the discounted prior).
-/

namespace FortyTwo.Economics.Reputation

open Finset

/-! ### Expected posterior mean -/

/-- PROVED (helper). `∑_k k C(n,k) x^k y^(n-k) = n x (x + y)^(n-1)`. -/
lemma sum_mul_choose (x y : ℝ) (n : ℕ) :
    ∑ k ∈ range (n + 1), (k : ℝ) * (n.choose k : ℝ) * x ^ k * y ^ (n - k) =
      n * x * (x + y) ^ (n - 1) := by
  rcases n with _ | m
  · simp
  · rw [Finset.sum_range_succ', Nat.cast_zero, zero_mul, zero_mul, zero_mul, add_zero]
    have : ∀ j ∈ range (m + 1),
        ((j + 1 : ℕ) : ℝ) * ((m + 1).choose (j + 1) : ℝ) * x ^ (j + 1) * y ^ (m + 1 - (j + 1)) =
          ((m + 1 : ℕ) : ℝ) * x * ((m.choose j : ℝ) * x ^ j * y ^ (m - j)) := by
      intro j _
      have h := Nat.add_one_mul_choose_eq m j
      have h' : ((m + 1 : ℕ) : ℝ) * (m.choose j : ℝ) =
          ((m + 1).choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) := by exact_mod_cast h
      rw [Nat.add_sub_add_right, pow_succ]
      linear_combination (x ^ j * x * y ^ (m - j)) * h'.symm
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum, add_pow, Nat.add_sub_cancel]
    congr 1
    refine Finset.sum_congr rfl fun j _ => by ring

/-- DEFINITION. Posterior mean after `n` periods with `k` successes, prior `Beta(a, b)`. -/
noncomputable def postMean (a b : ℝ) (n k : ℕ) : ℝ := (a + k) / (a + b + n)

/-- BRIDGE (binomial mean, standard; `postMean` is the Beta–Bernoulli posterior mean by
definition). If reliability is `θ'`, the expected posterior mean after `n` periods (over the
binomial number of successes) is `(a + θ' n) / (a + b + n)`. -/
theorem expected_posterior_mean (a b θ' : ℝ) (n : ℕ) :
    ∑ k ∈ range (n + 1), (n.choose k : ℝ) * θ' ^ k * (1 - θ') ^ (n - k) * postMean a b n k =
      (a + θ' * n) / (a + b + n) := by
  unfold postMean
  have h1 := sum_mul_choose θ' (1 - θ') n
  have h0 : ∑ k ∈ range (n + 1), (n.choose k : ℝ) * θ' ^ k * (1 - θ') ^ (n - k) = 1 := by
    have := add_pow θ' (1 - θ') n
    rw [show θ' + (1 - θ') = 1 by ring, one_pow] at this
    refine Eq.trans ?_ this.symm
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [show θ' + (1 - θ') = 1 by ring, one_pow, mul_one] at h1
  have e1 : ∀ k ∈ range (n + 1),
      (n.choose k : ℝ) * θ' ^ k * (1 - θ') ^ (n - k) * ((a + k) / (a + b + n)) =
        (n.choose k : ℝ) * θ' ^ k * (1 - θ') ^ (n - k) * (a + k) / (a + b + n) :=
    fun k _ => by rw [mul_div_assoc]
  rw [Finset.sum_congr rfl e1, ← Finset.sum_div]
  congr 1
  have e : ∀ k ∈ range (n + 1), (n.choose k : ℝ) * θ' ^ k * (1 - θ') ^ (n - k) * (a + k) =
      a * ((n.choose k : ℝ) * θ' ^ k * (1 - θ') ^ (n - k)) +
        (k : ℝ) * (n.choose k : ℝ) * θ' ^ k * (1 - θ') ^ (n - k) := fun k _ => by ring
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, ← Finset.mul_sum, h0, h1]
  ring

/-! ### Repair time -/

/-- DEFINITION. Expected posterior mean after `n` periods when reliability is `θ'`. -/
noncomputable def expMean (a b θ' : ℝ) (n : ℕ) : ℝ := (a + θ' * n) / (a + b + n)

/-- DEFINITION. The threshold `((a + b) m - a)/(θ' - m)`. -/
noncomputable def threshold (a b θ' m : ℝ) : ℝ := ((a + b) * m - a) / (θ' - m)

/-- DEFINITION. Repair time: the first period in which the expected posterior mean exceeds
`m`. -/
noncomputable def repairTime (a b θ' m : ℝ) : ℕ := ⌊threshold a b θ' m⌋₊ + 1

/-- PROVED-WEAKER (the requested quantity is the expected time until the random posterior
mean exceeds `m`; this is the first period at which the expected posterior mean does). With
prior strength `a + b > 0`, prior mean at most `m`, and `m < θ'`, the expected posterior mean
exceeds `m` after `n` periods iff `n ≥ repairTime`. -/
theorem repair_iff {a b θ' m : ℝ} (hs : 0 < a + b) (hμ : a ≤ (a + b) * m) (hm : m < θ')
    (n : ℕ) : m < expMean a b θ' n ↔ repairTime a b θ' m ≤ n := by
  have hd : 0 < θ' - m := by linarith
  have hq : 0 ≤ threshold a b θ' m := div_nonneg (by linarith) hd.le
  have hsn : 0 < a + b + n := by positivity
  unfold expMean repairTime
  rw [lt_div_iff₀ hsn, show ⌊threshold a b θ' m⌋₊ + 1 ≤ n ↔ ⌊threshold a b θ' m⌋₊ < n by omega,
    Nat.floor_lt hq, threshold, div_lt_iff₀ hd]
  constructor <;> intro h <;> linarith

/-- PROVED. The threshold is proportional to prior strength: with prior mean `μ₀`
(`a = μ₀ s`, `b = (1 - μ₀) s`), it equals `s (m - μ₀)/(θ' - m)`. -/
theorem repair_threshold_scales (s μ₀ θ' m : ℝ) :
    threshold (μ₀ * s) ((1 - μ₀) * s) θ' m = s * (m - μ₀) / (θ' - m) := by
  unfold threshold; ring_nf

/-- DEFINITION. Prior after a record of `L` periods with success share `θb`, starting from
`Beta(a₀, b₀)` (expected counts). -/
noncomputable def recordA (a₀ θb : ℝ) (L : ℕ) : ℝ := a₀ + θb * L

/-- DEFINITION. Failure parameter after the record. -/
noncomputable def recordB (b₀ θb : ℝ) (L : ℕ) : ℝ := b₀ + (1 - θb) * L

/-- PROVED (helper). The threshold after a record of length `L` is the threshold of the
starting prior plus `L (m - θb)/(θ' - m)`. -/
lemma threshold_record (a₀ b₀ θb θ' m : ℝ) (L : ℕ) (hd : θ' - m ≠ 0) :
    threshold (recordA a₀ θb L) (recordB b₀ θb L) θ' m =
      threshold a₀ b₀ θ' m + L * (m - θb) / (θ' - m) := by
  unfold threshold recordA recordB
  field_simp; ring

/-- PROVED. After a bad record (`θb ≤ m < θ'`), the repair time is monotone in the length of
the record. -/
theorem repairTime_mono_record {a₀ b₀ θb θ' m : ℝ} (hθ : θb ≤ m) (hm : m < θ') :
    Monotone fun L : ℕ => repairTime (recordA a₀ θb L) (recordB b₀ θb L) θ' m := by
  intro L L' hL
  have hd : 0 < θ' - m := by linarith
  simp only [repairTime]
  refine Nat.add_le_add_right (Nat.floor_le_floor ?_) 1
  rw [threshold_record _ _ _ _ _ _ hd.ne', threshold_record _ _ _ _ _ _ hd.ne']
  have : (L : ℝ) ≤ L' := by exact_mod_cast hL
  have : (L : ℝ) * (m - θb) ≤ L' * (m - θb) := mul_le_mul_of_nonneg_right this (by linarith)
  have := div_le_div_of_nonneg_right this hd.le
  linarith

/-- PROVED. After a record of `L` periods with success share `θb`, starting from a prior with
mean at most `m` (`a₀ ≤ (a₀ + b₀) m`) and with `m < θ'`, the repair time is at least
`L (m - θb)/(θ' - m)`. This is a lower bound only. -/
theorem repairTime_ge_record {a₀ b₀ θb θ' m : ℝ} (hμ : a₀ ≤ (a₀ + b₀) * m) (hm : m < θ')
    (L : ℕ) :
    (L : ℝ) * (m - θb) / (θ' - m) ≤ repairTime (recordA a₀ θb L) (recordB b₀ θb L) θ' m := by
  have hd : 0 < θ' - m := by linarith
  have h0 : 0 ≤ threshold a₀ b₀ θ' m := div_nonneg (by linarith) hd.le
  have := Nat.lt_floor_add_one (threshold (recordA a₀ θb L) (recordB b₀ θb L) θ' m)
  rw [threshold_record _ _ _ _ _ _ hd.ne'] at this
  simp only [repairTime]; push_cast
  rw [threshold_record _ _ _ _ _ _ hd.ne']
  linarith

/-! ### When reliability investment pays -/

/-- DEFINITION. Present value of a premium `π` per period from period `T` on, discount `δ`. -/
noncomputable def premiumPV (δ π : ℝ) (T : ℕ) : ℝ := ∑' t : ℕ, δ ^ (T + t) * π

/-- PROVED (helper). `premiumPV δ π T = δ^T π / (1 - δ)` for `0 ≤ δ < 1`. -/
lemma premiumPV_eq {δ π : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) (T : ℕ) :
    premiumPV δ π T = δ ^ T * π / (1 - δ) := by
  unfold premiumPV
  simp_rw [pow_add, mul_assoc]
  rw [tsum_mul_left, show (fun t : ℕ => δ ^ t * π) = fun t => π * δ ^ t from
    funext fun t => mul_comm _ _, tsum_mul_left, tsum_geometric_of_lt_one h0 h1]
  field_simp

/-- BRIDGE (present value of a delayed perpetuity, standard). An investment costing `I` now
that yields `π` per period from period `T` on has positive net present value iff
`I < δ^T π / (1 - δ)`. -/
theorem pays_iff {δ π I : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) (T : ℕ) :
    0 < premiumPV δ π T - I ↔ I < δ ^ T * π / (1 - δ) := by
  rw [premiumPV_eq h0 h1]; constructor <;> intro h <;> linarith

/-- PROVED. Combined with the repair time: after a bad record of length `L`, investing (which
raises reliability to `θ'` and earns `π` once the expected reputation exceeds `m`) pays iff
`I < δ^{repairTime L} π / (1 - δ)`. This is `pays_iff` at `T = repairTime L`. -/
theorem pays_iff_record {δ π I a₀ b₀ θb θ' m : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) (L : ℕ) :
    0 < premiumPV δ π (repairTime (recordA a₀ θb L) (recordB b₀ θb L) θ' m) - I ↔
      I < δ ^ repairTime (recordA a₀ θb L) (recordB b₀ θb L) θ' m * π / (1 - δ) :=
  pays_iff h0 h1 _

/-! ### The decision-maker's horizon -/

/-- DEFINITION. A manager with tenure `H` captures the premium only in periods `T, …, H - 1`. -/
noncomputable def managerPV (δ π : ℝ) (T H : ℕ) : ℝ := ∑ t ∈ Ico T H, δ ^ t * π

/-- PROVED. The manager's valuation is `π (δ^T - δ^H)/(1 - δ)` when `T ≤ H`, zero when
`H ≤ T`. -/
theorem manager_pv {δ π : ℝ} (h1 : δ < 1) (T H : ℕ) :
    managerPV δ π T H = if T ≤ H then π * (δ ^ T - δ ^ H) / (1 - δ) else 0 := by
  unfold managerPV
  split_ifs with h
  · rw [← Finset.sum_mul, geom_sum_Ico' h1.ne h]; ring
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]

/-- PROVED. A manager whose tenure ends before the reputation is repaired (`H ≤ T`) never
invests at positive cost, even when the owners' net present value is positive. -/
theorem manager_never_invests {δ π I : ℝ} (hI : 0 < I) {T H : ℕ} (hHT : H ≤ T) :
    ¬ (I < managerPV δ π T H) := by
  unfold managerPV
  rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]; linarith

/-- PROVED. The gap between the owners' and the manager's valuations is exactly
`δ^{max T H} π / (1 - δ)`: the premium earned after the later of repair and tenure's end. -/
theorem horizon_gap {δ π : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) (T H : ℕ) :
    premiumPV δ π T - managerPV δ π T H = δ ^ max T H * π / (1 - δ) := by
  rw [premiumPV_eq h0 h1, manager_pv h1]
  have hd : (1 - δ) ≠ 0 := by linarith
  split_ifs with h
  · rw [max_eq_right h]; field_simp; ring
  · rw [max_eq_left (by omega)]; ring

/-- PROVED. Under-investment from short horizons: whenever `H ≤ T` and
`0 < I < δ^T π / (1 - δ)`, the owners gain from the investment but the manager declines it. -/
theorem underinvestment {δ π I : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) {T H : ℕ} (hHT : H ≤ T)
    (hI : 0 < I) (hpay : I < δ ^ T * π / (1 - δ)) :
    0 < premiumPV δ π T - I ∧ ¬ (I < managerPV δ π T H) :=
  ⟨(pays_iff h0 h1 T).2 hpay, manager_never_invests hI hHT⟩

/-! ### Renaming -/

/-- CONDITIONAL on the discounted-prior model of a partial link. A rename that buyers link to
the old record with weight `λ` (prior `Beta(λa, λb)`)
leaves the prior mean unchanged and scales the repair threshold by `λ`: the effective prior
strength is `λ (a + b)`. -/
theorem rename_threshold (a b θ' m l : ℝ) :
    threshold (l * a) (l * b) θ' m = l * threshold a b θ' m := by
  unfold threshold; ring

/-- ILLUSTRATION (immediate from `1 * a = a`). A fully linked rename (`λ = 1`) changes nothing:
buyers' posterior and the repair time are those of the old name. -/
theorem rename_full_link (a b θ' m : ℝ) (n k : ℕ) :
    postMean (1 * a) (1 * b) n k = postMean a b n k ∧
      repairTime (1 * a) (1 * b) θ' m = repairTime a b θ' m := by
  simp

/-- CONDITIONAL on the discounted-prior model of a partial link. When the old record is bad (prior
mean at most `m < θ'`), the repair time after a rename is monotone in the link weight `λ`: a rename
helps only to the extent the link is broken. -/
theorem rename_mono {a b θ' m : ℝ} (hμ : a ≤ (a + b) * m) (hm : m < θ') {l l' : ℝ}
    (hll : l ≤ l') :
    repairTime (l * a) (l * b) θ' m ≤ repairTime (l' * a) (l' * b) θ' m := by
  have hd : 0 < θ' - m := by linarith
  have h0 : 0 ≤ threshold a b θ' m := div_nonneg (by linarith) hd.le
  simp only [repairTime, rename_threshold]
  exact Nat.add_le_add_right (Nat.floor_le_floor (mul_le_mul_of_nonneg_right hll h0)) 1

end FortyTwo.Economics.Reputation
