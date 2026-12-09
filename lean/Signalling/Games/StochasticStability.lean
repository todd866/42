/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.LinearCombination

set_option linter.unusedSectionVars false

/-!
# Stochastic stability selects the risk-dominant convention

A population of `N` individuals plays the symmetric `2 × 2` coordination game with payoffs
`a = u(A,A)`, `b = u(A,B)`, `c = u(B,A)`, `d = u(B,B)` (`c < a`, `b < d`), each against the
population as a whole. Each period, every individual independently mutates (plays the other
action) with probability `ε`; then all revise simultaneously to the best reply to the resulting
population. After the revision the population is at a convention, all-`A` or all-`B`, provided
no state is a tie (`NoTie`; under it, "not `ToA k`" means `B` is the strict best reply). So the
process observed at conventions is a two-state Markov
chain: from all-`B`, it moves to all-`A` iff the number `k` of mutants makes `A` the best reply
(`ToA k`); from all-`A`, it moves to all-`B` iff `k` mutants make `B` the best reply (`ToB k`).

* `stationary_unique`: the chain has the unique stationary distribution `(πA, πB)`.
* `resA`, `resB`: the resistances, the least number of mutations that tips each convention into
  the other's basin. `res_le`: when `A` is risk dominant (`d − b < a − c`), leaving all-`B` never
  needs more mutations than leaving all-`A`; `res_lt`: fewer, once the basins differ by a whole
  individual (`Gap`), which holds for every large enough `N` (`gap_of_large`).
* `piB_tendsto`: then the stationary weight of the risk-dominated convention tends to `0` as
  `ε → 0`: the long run selects the risk-dominant convention.

The proof is direct, without the Freidlin–Wentzell tree machinery: the chain has two states.

This mutate-then-best-reply chain and its gap condition are not claimed to be the theorems of
the papers below, and the limit needs `Gap`, not only strict risk dominance (for `N = 3`,
`a − c = 3`, `d − b = 2` the two resistances are equal and the weight of all-`A` is `1/2`). The
references below are related sources, not the theorems proved here.

## References
* M. Kandori, G. J. Mailath & R. Rob, *Learning, mutation, and long run equilibria in games*,
  Econometrica 61 (1993), 29–56.
* H. P. Young, *The evolution of conventions*, Econometrica 61 (1993), 57–84.
-/

open Finset Filter Topology

namespace Unification.Signalling.GameTheory.StochasticStability

noncomputable section

variable (a b c d : ℝ) (N : ℕ)

/-- DEFINITION. With `k` individuals playing `A` and the rest `B`, `A` is the strict best reply. -/
def ToA (k : ℕ) : Prop := ((N : ℝ) - k) * (d - b) < k * (a - c)

/-- DEFINITION. With `k` individuals playing `B` and the rest `A`, `B` is the strict best reply. -/
def ToB (k : ℕ) : Prop := ((N : ℝ) - k) * (a - c) < k * (d - b)

/-- DEFINITION. No population state leaves the two actions equally good. -/
def NoTie : Prop := ∀ k : ℕ, k ≤ N → ((N : ℝ) - k) * (d - b) ≠ k * (a - c)

/-- DEFINITION. Probability that exactly `k` of `N` individuals mutate. -/
def binTerm (ε : ℝ) (k : ℕ) : ℝ := (N.choose k : ℝ) * ε ^ k * (1 - ε) ^ (N - k)

open Classical in
/-- DEFINITION. Probability of moving from all-`B` to all-`A` in one period. -/
def qBA (ε : ℝ) : ℝ := ∑ k ∈ (range (N + 1)).filter (ToA a b c d N), binTerm N ε k

open Classical in
/-- DEFINITION. Probability of moving from all-`A` to all-`B` in one period. -/
def qAB (ε : ℝ) : ℝ := ∑ k ∈ (range (N + 1)).filter (ToB a b c d N), binTerm N ε k

/-- DEFINITION. Stationary weight of all-`A`. -/
def piA (ε : ℝ) : ℝ := qBA a b c d N ε / (qBA a b c d N ε + qAB a b c d N ε)
/-- DEFINITION. Stationary weight of all-`B`. -/
def piB (ε : ℝ) : ℝ := qAB a b c d N ε / (qBA a b c d N ε + qAB a b c d N ε)

variable {a b c d N}

/-- PROVED. If either transition has positive probability, `(πA, πB)` is the unique
stationary distribution of the two-state chain. -/
theorem stationary_unique {ε : ℝ} (hpos : 0 < qBA a b c d N ε + qAB a b c d N ε) :
    piA a b c d N ε + piB a b c d N ε = 1 ∧
      piB a b c d N ε * qBA a b c d N ε = piA a b c d N ε * qAB a b c d N ε ∧
      ∀ pA pB : ℝ, pA + pB = 1 → pB * qBA a b c d N ε = pA * qAB a b c d N ε →
        pA = piA a b c d N ε ∧ pB = piB a b c d N ε := by
  unfold piA piB
  generalize qBA a b c d N ε = x at *
  generalize qAB a b c d N ε = y at *
  have hne : x + y ≠ 0 := hpos.ne'
  refine ⟨?_, ?_, ?_⟩
  · rw [← add_div, div_self hne]
  · ring
  · intro pA pB h1 h2
    constructor
    · rw [eq_div_iff hne]
      have : pB = 1 - pA := by linarith
      subst this
      linear_combination -h2
    · rw [eq_div_iff hne]
      have : pA = 1 - pB := by linarith
      subst this
      linear_combination h2

/-- PROVED. Without ties, with `k ≤ N` individuals playing `A`, exactly one action is the
strict best reply: `A` (`ToA k`) or `B` (`ToB (N − k)`, counting the `N − k` playing `B`). -/
theorem noTie_dichotomy (hnt : NoTie a b c d N) {k : ℕ} (hk : k ≤ N) :
    ToA a b c d N k ↔ ¬ ToB a b c d N (N - k) := by
  unfold ToA ToB
  have hc : ((N - k : ℕ) : ℝ) = (N : ℝ) - k := Nat.cast_sub hk
  rw [hc, show (N : ℝ) - ((N : ℝ) - k) = k by ring]
  have h := hnt k hk
  constructor
  · intro h1 h2; linarith
  · intro h2
    rcases lt_or_gt_of_ne h with h3 | h3
    · exact h3
    · exact absurd (by linarith) h2

/-! ### Resistances -/

theorem toA_N (hac : c < a) (hN : 0 < N) : ToA a b c d N N := by
  unfold ToA; simp; positivity

theorem toB_N (hbd : b < d) (hN : 0 < N) : ToB a b c d N N := by
  unfold ToB; simp; positivity

open Classical in
/-- DEFINITION. Resistance of all-`B`: the least number of mutations that tips it to all-`A`. -/
def resB (hac : c < a) (hN : 0 < N) : ℕ := Nat.find ⟨N, toA_N (b := b) (d := d) hac hN⟩

open Classical in
/-- DEFINITION. Resistance of all-`A`: the least number of mutations that tips it to all-`B`. -/
def resA (hbd : b < d) (hN : 0 < N) : ℕ := Nat.find ⟨N, toB_N (a := a) (c := c) hbd hN⟩

theorem toA_mono (hbd : b < d) (hac : c < a) {j k : ℕ} (hjk : j ≤ k) (hj : ToA a b c d N j) :
    ToA a b c d N k := by
  unfold ToA at *
  have : (j : ℝ) ≤ k := by exact_mod_cast hjk
  nlinarith

theorem toB_mono (hbd : b < d) (hac : c < a) {j k : ℕ} (hjk : j ≤ k) (hj : ToB a b c d N j) :
    ToB a b c d N k := by
  unfold ToB at *
  have : (j : ℝ) ≤ k := by exact_mod_cast hjk
  nlinarith

/-- PROVED. If `A` is risk dominant, whatever tips all-`A` also tips all-`B`. -/
theorem toB_imp_toA (hbd : b < d) (hac : c < a) (hrd : d - b < a - c) {k : ℕ}
    (hk : ToB a b c d N k) : ToA a b c d N k := by
  unfold ToA ToB at *
  have hk0 : (0 : ℝ) < k := by
    by_contra h
    have : (k : ℝ) = 0 := le_antisymm (not_lt.mp h) (Nat.cast_nonneg k)
    rw [this] at hk
    have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    nlinarith
  nlinarith

/-- PROVED. If `A` is risk dominant, leaving all-`B` never needs more mutations than leaving
all-`A`. -/
theorem res_le (hbd : b < d) (hac : c < a) (hrd : d - b < a - c) (hN : 0 < N) :
    resB (b := b) (d := d) hac hN ≤ resA (a := a) (c := c) hbd hN := by
  classical
  unfold resB resA
  exact Nat.find_mono fun k hk => toB_imp_toA hbd hac hrd hk

/-- DEFINITION. The basins differ by a whole individual: some number of mutations tips all-`B`
but not all-`A`. -/
def Gap (a b c d : ℝ) (N : ℕ) : Prop := ∃ k, k ≤ N ∧ ToA a b c d N k ∧ ¬ ToB a b c d N k

/-- PROVED. Then leaving all-`B` needs strictly fewer mutations. -/
theorem res_lt (hbd : b < d) (hac : c < a) (hN : 0 < N) (hgap : Gap a b c d N) :
    resB (b := b) (d := d) hac hN < resA (a := a) (c := c) hbd hN := by
  classical
  obtain ⟨k, _, hA, hB⟩ := hgap
  unfold resB resA
  have h1 : Nat.find ⟨N, toA_N (b := b) (d := d) hac hN⟩ ≤ k := Nat.find_min' _ hA
  have h2 : k < Nat.find ⟨N, toB_N (a := a) (c := c) hbd hN⟩ := by
    by_contra h
    exact hB (toB_mono hbd hac (not_lt.mp h) (Nat.find_spec ⟨N, toB_N (a := a) (c := c) hbd hN⟩))
  omega

/-- PROVED. The gap holds once `N((a − c) − (d − b)) > (a − c) + (d − b)`. -/
theorem gap_of_large (hbd : b < d) (hac : c < a)
    (hlarge : (a - c) + (d - b) < N * ((a - c) - (d - b))) : Gap a b c d N := by
  set s := a - c
  set t := d - b
  have hs : 0 < s := by simp [s]; linarith
  have ht : 0 < t := by simp [t]; linarith
  have hst : 0 < s + t := by linarith
  set x := (N : ℝ) * t / (s + t)
  have hx0 : 0 ≤ x := by positivity
  refine ⟨⌊x⌋₊ + 1, ?_, ?_, ?_⟩
  · have hlt : x + 1 < (N : ℝ) * s / (s + t) := by
      rw [div_add_one hst.ne', div_lt_div_iff_of_pos_right hst]
      linarith
    have hle : (N : ℝ) * s / (s + t) ≤ N := by
      rw [div_le_iff₀ hst]; nlinarith [Nat.cast_nonneg (α := ℝ) N]
    have : ((⌊x⌋₊ + 1 : ℕ) : ℝ) ≤ N := by
      push_cast; linarith [Nat.floor_le hx0]
    exact_mod_cast this
  · unfold ToA
    have hfl : x < ((⌊x⌋₊ + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one x
    have : (N : ℝ) * t < ((⌊x⌋₊ + 1 : ℕ) : ℝ) * (s + t) := by
      rw [← div_lt_iff₀ hst]; exact hfl
    simp only [s, t] at this ⊢
    nlinarith
  · unfold ToB
    have hfl : ((⌊x⌋₊ + 1 : ℕ) : ℝ) ≤ x + 1 := by push_cast; linarith [Nat.floor_le hx0]
    have hlt : x + 1 < (N : ℝ) * s / (s + t) := by
      rw [div_add_one hst.ne', div_lt_div_iff_of_pos_right hst]
      linarith
    have : ((⌊x⌋₊ + 1 : ℕ) : ℝ) * (s + t) < (N : ℝ) * s := by
      rw [← lt_div_iff₀ hst]; linarith
    simp only [s, t] at this ⊢
    nlinarith

/-- PROVED. The gap is exactly a strict difference of resistances. -/
theorem gap_iff_res (hbd : b < d) (hac : c < a) (hN : 0 < N) :
    Gap a b c d N ↔ resB (b := b) (d := d) hac hN < resA (a := a) (c := c) hbd hN := by
  classical
  refine ⟨res_lt hbd hac hN, fun h => ?_⟩
  unfold resB resA at h
  refine ⟨Nat.find ⟨N, toA_N (b := b) (d := d) hac hN⟩, Nat.find_min' _ (toA_N hac hN),
    Nat.find_spec ⟨N, toA_N (b := b) (d := d) hac hN⟩, ?_⟩
  exact Nat.find_min ⟨N, toB_N (a := a) (c := c) hbd hN⟩ h

/-- PROVED. The gap forces `A` to be risk dominant. -/
theorem gap_riskDominant (hbd : b < d) (hac : c < a) (hgap : Gap a b c d N) : d - b < a - c := by
  obtain ⟨k, hkN, hA, hB⟩ := hgap
  unfold ToA ToB at *
  have hk : (k : ℝ) ≤ N := by exact_mod_cast hkN
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  by_contra hrd
  push Not at hrd
  have hNk : (0 : ℝ) ≤ N - k := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hrd hk0, mul_le_mul_of_nonneg_left hrd hNk]

/-! ### The limit -/

theorem binTerm_nonneg {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (k : ℕ) : 0 ≤ binTerm N ε k := by
  unfold binTerm
  have : 0 ≤ 1 - ε := by linarith
  positivity

theorem qBA_ge (hbd : b < d) (hac : c < a) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) {k : ℕ}
    (hkN : k ≤ N) (hk : ToA a b c d N k) : ε ^ k * (1 - ε) ^ N ≤ qBA a b c d N ε := by
  classical
  have hmem : k ∈ (range (N + 1)).filter (ToA a b c d N) := by
    simp [Finset.mem_filter, hk]; omega
  calc ε ^ k * (1 - ε) ^ N ≤ binTerm N ε k := by
        unfold binTerm
        have h1e : 0 ≤ 1 - ε := by linarith
        have h1e' : 1 - ε ≤ 1 := by linarith
        have hpow : (1 - ε) ^ N ≤ (1 - ε) ^ (N - k) :=
          pow_le_pow_of_le_one h1e h1e' (Nat.sub_le N k)
        have hch : (1 : ℝ) ≤ N.choose k := by exact_mod_cast Nat.choose_pos hkN
        calc ε ^ k * (1 - ε) ^ N ≤ 1 * ε ^ k * (1 - ε) ^ (N - k) := by
              rw [one_mul]; exact mul_le_mul_of_nonneg_left hpow (by positivity)
          _ ≤ (N.choose k : ℝ) * ε ^ k * (1 - ε) ^ (N - k) := by gcongr
    _ ≤ qBA a b c d N ε := by
        unfold qBA
        exact Finset.single_le_sum (fun j _ => binTerm_nonneg h0 h1 j) hmem

theorem qAB_le (hbd : b < d) (hac : c < a) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) {k : ℕ}
    (hk : ¬ ToB a b c d N k) : qAB a b c d N ε ≤ 2 ^ N * ε ^ (k + 1) := by
  classical
  unfold qAB
  calc ∑ j ∈ (range (N + 1)).filter (ToB a b c d N), binTerm N ε j
      ≤ ∑ j ∈ (range (N + 1)).filter (ToB a b c d N), (N.choose j : ℝ) * ε ^ (k + 1) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hj' : ToB a b c d N j := (Finset.mem_filter.mp hj).2
        have hkj : k + 1 ≤ j := by
          by_contra h
          exact hk (toB_mono hbd hac (by omega) hj')
        unfold binTerm
        have h1e : 0 ≤ 1 - ε := by linarith
        have hp1 : (1 - ε) ^ (N - j) ≤ 1 := pow_le_one₀ h1e (by linarith)
        have hp2 : ε ^ j ≤ ε ^ (k + 1) := pow_le_pow_of_le_one h0 h1 hkj
        have hc : (0 : ℝ) ≤ N.choose j := Nat.cast_nonneg _
        calc (N.choose j : ℝ) * ε ^ j * (1 - ε) ^ (N - j) ≤ (N.choose j : ℝ) * ε ^ j * 1 := by
              gcongr
          _ ≤ (N.choose j : ℝ) * ε ^ (k + 1) := by rw [mul_one]; gcongr
    _ ≤ ∑ j ∈ range (N + 1), (N.choose j : ℝ) * ε ^ (k + 1) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun j _ _ => by positivity)
    _ = 2 ^ N * ε ^ (k + 1) := by
        rw [← Finset.sum_mul]
        have := Nat.sum_range_choose N
        rw [show (∑ j ∈ range (N + 1), (N.choose j : ℝ)) = 2 ^ N by exact_mod_cast this]

/-- PROVED. If `b < d`, `c < a` and `Gap`, then for `0 < ε ≤ 1/2` the weight of all-`B` is
at most `4^N ε`. -/
theorem piB_le (hbd : b < d) (hac : c < a) (hgap : Gap a b c d N) {ε : ℝ} (h0 : 0 < ε)
    (h1 : ε ≤ 1 / 2) : piB a b c d N ε ≤ 4 ^ N * ε := by
  obtain ⟨k, hkN, hA, hB⟩ := hgap
  have h1' : ε ≤ 1 := by linarith
  have hlow := qBA_ge hbd hac h0.le h1' hkN hA
  have hup := qAB_le hbd hac h0.le h1' hB
  have hqAB0 : 0 ≤ qAB a b c d N ε := by
    unfold qAB; exact Finset.sum_nonneg fun j _ => binTerm_nonneg h0.le h1' j
  have hhalf : (1 / 2 : ℝ) ^ N ≤ (1 - ε) ^ N := pow_le_pow_left₀ (by norm_num) (by linarith) N
  have h1e : 0 < 1 - ε := by linarith
  have hlowpos : 0 < ε ^ k * (1 - ε) ^ N := by positivity
  have hqBApos : 0 < qBA a b c d N ε := lt_of_lt_of_le hlowpos hlow
  unfold piB
  calc qAB a b c d N ε / (qBA a b c d N ε + qAB a b c d N ε)
      ≤ qAB a b c d N ε / qBA a b c d N ε :=
        div_le_div_of_nonneg_left hqAB0 hqBApos (by linarith)
    _ ≤ 2 ^ N * ε ^ (k + 1) / (ε ^ k * (1 - ε) ^ N) :=
        div_le_div₀ (by positivity) hup hlowpos hlow
    _ = 2 ^ N * ε / (1 - ε) ^ N := by
        field_simp
        ring
    _ ≤ 2 ^ N * ε / (1 / 2) ^ N :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hhalf
    _ = 4 ^ N * ε := by
        rw [show (4 : ℝ) ^ N = 2 ^ N * 2 ^ N by rw [← mul_pow]; norm_num]
        rw [one_div, inv_pow]
        field_simp

theorem piB_nonneg {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) : 0 ≤ piB a b c d N ε := by
  unfold piB qAB qBA
  exact div_nonneg (Finset.sum_nonneg fun j _ => binTerm_nonneg h0 h1 j)
    (add_nonneg (Finset.sum_nonneg fun j _ => binTerm_nonneg h0 h1 j)
      (Finset.sum_nonneg fun j _ => binTerm_nonneg h0 h1 j))

/-- PROVED (cf. Kandori–Mailath–Rob; Young). If the basins differ by a whole individual (which
forces `A` to be risk dominant, `gap_riskDominant`), the stationary weight of the risk-dominated convention all-`B` tends to `0`
as the mutation rate tends to `0`. -/
theorem piB_tendsto (hbd : b < d) (hac : c < a) (hgap : Gap a b c d N) :
    Tendsto (piB a b c d N) (𝓝[>] 0) (𝓝 0) := by
  have hlim : Tendsto (fun ε : ℝ => 4 ^ N * ε) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun ε : ℝ => 4 ^ N * ε) (𝓝 0) (𝓝 (4 ^ N * 0)) :=
      tendsto_const_nhds.mul tendsto_id
    rw [mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
    Ioo_mem_nhdsGT (by norm_num)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [hev] with ε hε
    exact piB_nonneg hε.1.le (by linarith [hε.2])
  · filter_upwards [hev] with ε hε
    exact piB_le hbd hac hgap hε.1 hε.2.le

/-- PROVED. Equivalently, the weight of all-`A` tends to `1`. -/
theorem piA_tendsto (hbd : b < d) (hac : c < a) (hgap : Gap a b c d N) :
    Tendsto (piA a b c d N) (𝓝[>] 0) (𝓝 1) := by
  have hB := piB_tendsto hbd hac hgap
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Set.Ioo (0 : ℝ) (1 / 2) := Ioo_mem_nhdsGT (by norm_num)
  have hsum : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 1 - piB a b c d N ε = piA a b c d N ε := by
    filter_upwards [hev] with ε hε
    obtain ⟨k, hkN, hA, _⟩ := hgap
    have h1e : 0 < 1 - ε := by linarith [hε.2]
    have h0 := hε.1
    have hlow := qBA_ge hbd hac hε.1.le (by linarith [hε.2]) hkN hA
    have hpos : 0 < ε ^ k * (1 - ε) ^ N := by positivity
    have hq0 : 0 ≤ qAB a b c d N ε := by
      unfold qAB
      exact Finset.sum_nonneg fun j _ => binTerm_nonneg hε.1.le (by linarith [hε.2]) j
    have hq : 0 < qBA a b c d N ε + qAB a b c d N ε := by linarith
    linarith [(stationary_unique hq).1]
  have : Tendsto (fun ε => 1 - piB a b c d N ε) (𝓝[>] 0) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hB
  exact this.congr' hsum

/-- PROVED (cf. Kandori–Mailath–Rob; Young). The headline for this chain: if `c < a`, `b < d`
and `N((a − c) − (d − b)) > (a − c) + (d − b)`, the long run selects the risk-dominant
convention: its stationary weight tends to `1` as `ε → 0`. -/
theorem selects_riskDominant (hbd : b < d) (hac : c < a)
    (hlarge : (a - c) + (d - b) < N * ((a - c) - (d - b))) :
    Tendsto (piA a b c d N) (𝓝[>] 0) (𝓝 1) :=
  piA_tendsto hbd hac (gap_of_large hbd hac hlarge)

end

end Unification.Signalling.GameTheory.StochasticStability

#print axioms Unification.Signalling.GameTheory.StochasticStability.stationary_unique
#print axioms Unification.Signalling.GameTheory.StochasticStability.res_lt
#print axioms Unification.Signalling.GameTheory.StochasticStability.gap_of_large
#print axioms Unification.Signalling.GameTheory.StochasticStability.piB_tendsto
#print axioms Unification.Signalling.GameTheory.StochasticStability.piA_tendsto
#print axioms Unification.Signalling.GameTheory.StochasticStability.selects_riskDominant
#print axioms Unification.Signalling.GameTheory.StochasticStability.gap_iff_res
