/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Algebra.Order.Field

/-!
# Mate search as optimal stopping: the secretary problem

Classical results: Lindley (1961, *Dynamic programming and decision theory*, Applied Statistics
10, 39–51 [verify]); Ferguson (1989, *Who solved the secretary problem?*, Statistical Science
4, 282–296 [verify]). Applied to mate search by Todd & Miller (1999, *From pride and
prejudice to persuasion: satisficing in mate search* [verify]); human mate search only here.

## Model

`n ≥ 2` candidates are met one at a time in uniformly random order; each can be ranked against
those already met; a rejected candidate cannot be recalled; the searcher wants the best. The
rule "reject the first `m ≥ 1`, then take the first candidate better than all before"
succeeds with probability

  `P(m) = (m/n) · ∑_{j=m}^{n-1} 1/j`,  and `P(0) = 1/n`.

Here `r = m + 1` is the position of the first candidate who can be taken. That formula is the
classical success probability. It is derived from uniformly random orders in
`Anthro.Rearing.SecretaryDerived` (`succProb_eq`, `succProb_zero`); everything below is proved
about the formula.

## Main results

* `P_succ_sub` (PROVED): `P(m+1) - P(m) = (T(m+1) - 1)/n`, with `T(m) = ∑_{j=m}^{n-1} 1/j`.
* `mstar_isMax` (BRIDGE): `P` is maximised at `m*`, the least `m ≥ 1` with `T(m+1) ≤ 1`.
* `tail_ge_log`, `tail_le_log` (PROVED): `log(n/m) ≤ T(m) ≤ log((n-1)/(m-1))`.
* `mstar_div_tendsto` (BRIDGE): `m*/n → 1/e`; `rstar_div_tendsto`: the same for `r* = m* + 1`.
* `Pstar_tendsto` (BRIDGE): the optimal success probability tends to `1/e`.
* `accept_scales` (ILLUSTRATION): for `a > 0`, `a · P(m) ≤ a · P(m*)`. Unformalised reading: if
  the chosen candidate accepts the single offer with probability `a`, independently of rank,
  and a refusal ends the search, success is `a · P(m)` and the optimal rule is unchanged. A genuinely
  two-sided search, where a refused searcher continues and candidates run their own stopping
  rules, is a game between searchers; its equilibrium is not formalised here.
-/

namespace Anthro.Mating.Secretary

open Finset Real Filter Topology

noncomputable section

/-- DEFINITION. Tail sum `T(m) = ∑_{j=m}^{n-1} 1/j`. -/
def T (n m : ℕ) : ℝ := ∑ j ∈ Ico m n, (1 : ℝ) / j

/-- DEFINITION. Success probability of rejecting the first `m`; the classical formula,
derived from random orders in `Anthro.Rearing.SecretaryDerived`. -/
def P (n m : ℕ) : ℝ := if m = 0 then 1 / n else (m / n) * T n m

/-- PROVED (helper). Peeling off the first term. -/
lemma T_eq (n : ℕ) {m : ℕ} (h : m < n) : T n m = 1 / m + T n (m + 1) := by
  unfold T; rw [sum_eq_sum_Ico_succ_bot h]

/-- PROVED (helper). The tail sum is antitone in `m`. -/
lemma T_anti (n : ℕ) {m m' : ℕ} (h : m ≤ m') : T n m' ≤ T n m := by
  unfold T
  apply sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_left h)
  intro j _ _; positivity

/-- PROVED (helper). The tail sum is non-negative. -/
lemma T_nonneg (n m : ℕ) : 0 ≤ T n m := sum_nonneg fun j _ => by positivity

/-- PROVED. `P(m+1) - P(m) = (T(m+1) - 1)/n` for `1 ≤ m < n`. -/
theorem P_succ_sub {n m : ℕ} (hm : 1 ≤ m) (h : m < n) :
    P n (m + 1) - P n m = (T n (m + 1) - 1) / n := by
  have hm0 : m ≠ 0 := by omega
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm0
  unfold P
  rw [if_neg (by omega), if_neg hm0, T_eq n h]
  push_cast
  field_simp
  ring

/-- PROVED (helper). `T(1) ≥ 1` for `n ≥ 2`. -/
lemma T_one_ge {n : ℕ} (hn : 2 ≤ n) : 1 ≤ T n 1 := by
  rw [T_eq n (by omega)]; simp only [Nat.cast_one, div_one]
  linarith [T_nonneg n 2]

/-- PROVED (helper). The stopping index exists. -/
lemma exists_stop {n : ℕ} (hn : 2 ≤ n) : ∃ m, 1 ≤ m ∧ T n (m + 1) ≤ 1 :=
  ⟨n - 1, by omega, by rw [Nat.sub_add_cancel (by omega)]; simp [T]⟩

open Classical in
/-- DEFINITION. `m*`: the least `m ≥ 1` with `T(m+1) ≤ 1` (and `1` when `n < 2`). -/
def mstar (n : ℕ) : ℕ := if h : 2 ≤ n then Nat.find (exists_stop h) else 1

/-- PROVED (helper). Properties of `m*`. -/
lemma mstar_spec {n : ℕ} (hn : 2 ≤ n) :
    1 ≤ mstar n ∧ T n (mstar n + 1) ≤ 1 ∧ mstar n ≤ n - 1 ∧
    ∀ m, 1 ≤ m → m < mstar n → 1 < T n (m + 1) := by
  classical
  have e : mstar n = Nat.find (exists_stop hn) := by unfold mstar; rw [dif_pos hn]
  rw [e]
  obtain ⟨h1, h2⟩ := Nat.find_spec (exists_stop hn)
  refine ⟨h1, h2, ?_, fun m hm hlt => ?_⟩
  · exact Nat.find_min' (exists_stop hn)
      ⟨by omega, by rw [Nat.sub_add_cancel (by omega)]; simp [T]⟩
  · have := Nat.find_min (exists_stop hn) hlt
    push Not at this
    exact this hm

/-- BRIDGE (Lindley 1961). For `n ≥ 2`, the rule that rejects the first `m*` maximises the
success probability over all `m ≤ n - 1`. -/
theorem mstar_isMax {n : ℕ} (hn : 2 ≤ n) {m : ℕ} (hm : m ≤ n - 1) : P n m ≤ P n (mstar n) := by
  obtain ⟨h1, h2, h3, h4⟩ := mstar_spec hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  -- rising up to m*
  have up : ∀ k, 1 ≤ k → k ≤ mstar n → P n k ≤ P n (mstar n) := by
    have : ∀ d k, 1 ≤ k → k + d = mstar n → P n k ≤ P n (mstar n) := by
      intro d
      induction d with
      | zero => intro k _ hk; rw [← hk]; simp
      | succ d ih =>
        intro k hk hkd
        have hstep := P_succ_sub hk (by omega : k < n)
        have hT := h4 k hk (by omega)
        have : 0 ≤ P n (k + 1) - P n k := by rw [hstep]; exact div_nonneg (by linarith) hnR.le
        have := ih (k + 1) (by omega) (by omega)
        linarith
    intro k hk hkm
    exact this (mstar n - k) k hk (by omega)
  -- falling after m*
  have down : ∀ d, mstar n + d ≤ n - 1 → P n (mstar n + d) ≤ P n (mstar n) := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      have hk : 1 ≤ mstar n + d := by omega
      have hstep := P_succ_sub hk (by omega : mstar n + d < n)
      have hT : T n (mstar n + d + 1) ≤ 1 := le_trans (T_anti n (by omega)) h2
      have : P n (mstar n + d + 1) - P n (mstar n + d) ≤ 0 := by
        rw [hstep]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) hnR.le
      have := ih (by omega)
      rw [show mstar n + (d + 1) = mstar n + d + 1 by ring]
      linarith
  rcases Nat.eq_zero_or_pos m with h0 | hpos
  · -- m = 0: P 0 = 1/n ≤ P 1
    subst h0
    have hP1 : P n 0 ≤ P n 1 := by
      have e0 : P n 0 = 1 / n := by simp [P]
      have e1 : P n 1 = 1 / n * T n 1 := by simp [P]
      rw [e0, e1]
      have := T_one_ge hn
      have : (0 : ℝ) < 1 / n := by positivity
      nlinarith
    exact le_trans hP1 (up 1 le_rfl h1)
  · rcases le_or_gt m (mstar n) with hle | hgt
    · exact up m hpos hle
    · have := down (m - mstar n) (by omega)
      rwa [Nat.add_sub_cancel' hgt.le] at this

/-- PROVED. Lower bound: `log(n/m) ≤ T(m)` for `1 ≤ m ≤ n`. -/
theorem tail_ge_log {m : ℕ} (hm : 1 ≤ m) {n : ℕ} (hmn : m ≤ n) :
    log n - log m ≤ T n m := by
  induction n, hmn using Nat.le_induction with
  | base => simp [T]
  | succ k hk ih =>
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hT : T (k + 1) m = T k m + 1 / k := by unfold T; rw [sum_Ico_succ_top hk]
    have hlog : log ((k : ℝ) + 1) - log k ≤ 1 / k := by
      rw [← log_div (by linarith) hk0.ne']
      have := log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (k + 1) / k)
      have e : ((k : ℝ) + 1) / k - 1 = 1 / k := by field_simp; ring
      linarith
    rw [hT]; push_cast; linarith

/-- PROVED. Upper bound: `T(m) ≤ log(n - 1) - log(m - 1)` for `2 ≤ m ≤ n`. -/
theorem tail_le_log {m : ℕ} (hm : 2 ≤ m) {n : ℕ} (hmn : m ≤ n) :
    T n m ≤ log ((n : ℝ) - 1) - log ((m : ℝ) - 1) := by
  induction n, hmn using Nat.le_induction with
  | base => simp [T]
  | succ k hk ih =>
    have hk1 : (1 : ℝ) < k := by exact_mod_cast (by omega : 1 < k)
    have hT : T (k + 1) m = T k m + 1 / k := by unfold T; rw [sum_Ico_succ_top (by omega)]
    have hlog : 1 / (k : ℝ) ≤ log k - log ((k : ℝ) - 1) := by
      rw [← log_div (by linarith) (by linarith)]
      have hk1' : (0 : ℝ) < k - 1 := by linarith
      have := one_sub_inv_le_log_of_pos (div_pos (by linarith) hk1' : (0 : ℝ) < k / (k - 1))
      have e : 1 - ((k : ℝ) / (k - 1))⁻¹ = 1 / k := by
        rw [inv_div]; field_simp; ring
      linarith
    rw [hT]; push_cast
    rw [add_sub_cancel_right]
    linarith

/-- PROVED (helper). Bounds on `m*`: `n/e - 1 ≤ m* < (n - 1)/e + 1` for `n ≥ 2`. -/
lemma mstar_bounds {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) / exp 1 - 1 ≤ mstar n ∧ (mstar n : ℝ) < ((n : ℝ) - 1) / exp 1 + 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := mstar_spec hn
  have he : 0 < exp 1 := exp_pos 1
  have hmR : (1 : ℝ) ≤ mstar n := by exact_mod_cast h1
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  constructor
  · have := tail_ge_log (by omega : 1 ≤ mstar n + 1) (by omega : mstar n + 1 ≤ n)
    have hl : log n - log ((mstar n : ℝ) + 1) ≤ 1 := by push_cast at this; linarith
    rw [← log_div (by positivity) (by positivity)] at hl
    have := (log_le_iff_le_exp (by positivity)).mp hl
    rw [div_le_iff₀ (by positivity)] at this
    rw [sub_le_iff_le_add, div_le_iff₀ he]; linarith
  · rcases eq_or_lt_of_le h1 with h | h
    · rw [← h]; push_cast
      have : (0 : ℝ) < ((n : ℝ) - 1) / exp 1 := div_pos (by linarith) he
      linarith
    · have hT := h4 (mstar n - 1) (by omega) (by omega)
      rw [Nat.sub_add_cancel (by omega)] at hT
      have hu := tail_le_log (by omega : 2 ≤ mstar n) (by omega : mstar n ≤ n)
      have hm1 : (1 : ℝ) < mstar n := by exact_mod_cast h
      have hl : 1 < log ((n : ℝ) - 1) - log ((mstar n : ℝ) - 1) := by linarith
      rw [← log_div (by linarith) (by linarith)] at hl
      have := (lt_log_iff_exp_lt (by apply div_pos <;> linarith)).mp hl
      rw [lt_div_iff₀ (by linarith)] at this
      rw [← sub_lt_iff_lt_add, lt_div_iff₀ he]; linarith

/-- BRIDGE. `m*/n → 1/e`. -/
theorem mstar_div_tendsto : Tendsto (fun n : ℕ => (mstar n : ℝ) / n) atTop (𝓝 (exp 1)⁻¹) := by
  have he : 0 < exp 1 := exp_pos 1
  have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have lo : Tendsto (fun n : ℕ => (exp 1)⁻¹ - 1 / (n : ℝ)) atTop (𝓝 (exp 1)⁻¹) := by
    simpa using (tendsto_const_nhds (x := (exp 1)⁻¹)).sub hinv
  have hi : Tendsto (fun n : ℕ => (exp 1)⁻¹ + (1 - (exp 1)⁻¹) * (1 / (n : ℝ))) atTop
      (𝓝 (exp 1)⁻¹) := by
    simpa using (tendsto_const_nhds (x := (exp 1)⁻¹)).add (hinv.const_mul (1 - (exp 1)⁻¹))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have := (mstar_bounds hn).1
    rw [le_div_iff₀ hnR]
    have e : ((exp 1)⁻¹ - 1 / (n : ℝ)) * n = n / exp 1 - 1 := by field_simp
    linarith
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have := (mstar_bounds hn).2
    rw [div_le_iff₀ hnR]
    have e : ((exp 1)⁻¹ + (1 - (exp 1)⁻¹) * (1 / (n : ℝ))) * n = ((n : ℝ) - 1) / exp 1 + 1 := by
      field_simp; ring
    linarith

/-- BRIDGE. With `r* = m* + 1`, also `r*/n → 1/e`. -/
theorem rstar_div_tendsto :
    Tendsto (fun n : ℕ => ((mstar n + 1 : ℕ) : ℝ) / n) atTop (𝓝 (exp 1)⁻¹) := by
  have h := mstar_div_tendsto.add (tendsto_one_div_atTop_nhds_zero_nat)
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  push_cast; ring

/-- BRIDGE. The optimal success probability tends to `1/e`. -/
theorem Pstar_tendsto : Tendsto (fun n : ℕ => P n (mstar n)) atTop (𝓝 (exp 1)⁻¹) := by
  have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hi : Tendsto (fun n : ℕ => (mstar n : ℝ) / n + 1 / n) atTop (𝓝 (exp 1)⁻¹) := by
    simpa using mstar_div_tendsto.add hinv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' mstar_div_tendsto hi ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    obtain ⟨h1, h2, h3, h4⟩ := mstar_spec hn
    have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hT : 1 ≤ T n (mstar n) := by
      rcases eq_or_lt_of_le h1 with h | h
      · rw [← h]; exact T_one_ge hn
      · have := h4 (mstar n - 1) (by omega) (by omega)
        rw [Nat.sub_add_cancel (by omega)] at this; exact this.le
    unfold P; rw [if_neg (by omega)]
    have : (0 : ℝ) ≤ (mstar n : ℝ) / n := by positivity
    nlinarith
  · filter_upwards [eventually_ge_atTop 2] with n hn
    obtain ⟨h1, h2, h3, h4⟩ := mstar_spec hn
    have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hm : (0 : ℝ) < mstar n := by exact_mod_cast (by omega : 0 < mstar n)
    unfold P; rw [if_neg (by omega), T_eq n (by omega)]
    have : (mstar n : ℝ) / n * (1 / mstar n + T n (mstar n + 1)) =
        1 / n + (mstar n : ℝ) / n * T n (mstar n + 1) := by field_simp
    rw [this]
    have : (mstar n : ℝ) / n * T n (mstar n + 1) ≤ (mstar n : ℝ) / n :=
      mul_le_of_le_one_right (by positivity) h2
    linarith

/-- ILLUSTRATION. For `a > 0`, `a · P(m) ≤ a · P(m*)`. Read (unformalised) as: if the chosen
candidate accepts with probability `a`, independently of rank, and a refusal ends the search,
success is `a · P(m)` and the maximising rule is unchanged. -/
theorem accept_scales {n : ℕ} (hn : 2 ≤ n) {a : ℝ} (ha : 0 < a) {m : ℕ} (hm : m ≤ n - 1) :
    a * P n m ≤ a * P n (mstar n) :=
  mul_le_mul_of_nonneg_left (mstar_isMax hn hm) ha.le

end

end Anthro.Mating.Secretary
