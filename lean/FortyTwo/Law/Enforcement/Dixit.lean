/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import FortyTwo.Law.Enforcement.Reputation

/-!
# Informal versus formal enforcement and group size

A stylised model in the spirit of A. K. Dixit (2003), "Trade Expansion and Contract Enforcement",
*Journal of Political Economy* 111(6), 1293–1317 [verify], and A. K. Dixit (2004), *Lawlessness and
Economics: Alternative Modes of Governance*, Princeton University Press. It is **not** Dixit's own
model; it keeps his mechanism: relational enforcement works while news of cheating reaches enough
of the people a cheat will deal with next, news fades with social distance, so it fails beyond a
critical group size, and past that point paying for formal enforcement can be worthwhile.

## The model

* A member who keeps faith earns `b ≥ 0` per period; cheating a partner earns `b + g` once.
* **Reach.** Word of a cheat reaches the member at social distance `d` with probability `φ d`,
  where `φ` is antitone with values in `[0, 1]`. In a group of `n` people the cheat's next partner
  is equally likely to be any of the other `n - 1`, at distances `1, …, n - 1`, so word reaches
  that partner with probability `reach φ (n - 1) = (φ 1 + ⋯ + φ (n - 1)) / (n - 1)` (DEFINITION).
* A cheat who is found out is never trusted again (outside option `0`); one who is not remains in
  good standing. In the keep-or-break engine of `Reputation` this is keep `(b, δ)`,
  break `(b + g, δ·(1 - r))`.

## Results

* `community_sustainable_iff`: keeping faith is optimal among all plans iff `(1 - δ)·g ≤ δ·r·b`:
  `δ · reach` must clear `(1 - δ)·g / b`.
* `reach_antitone`: average reach falls (weakly) as the group grows.
* `reach_le`: with summable decay, `reach φ m ≤ (∑' d, φ (d + 1)) / m`.
* `critical_group_size`: with `b, g > 0` and summable decay there is a critical `N` such that, for
  every group size `n ≥ 2`, relational enforcement works iff `n ≤ N + 1`.
* `geometric_fails_beyond`: for `φ d = λᵈ`, it fails as soon as
  `(n - 1)·(1 - λ)·(1 - δ)·g > λ·δ·b`.
* `formal_beats_informal_iff`: a paid monitor costing `F ≥ 0` per period, which (NAMED PREMISE)
  secures honest dealing whatever the size of the group, strictly raises total welfare iff the
  group is beyond the critical size *and* `F < n·b`. When neither holds there is a middle band
  (`middle_band`) where neither regime supports trade.

That failure of relational enforcement leaves no trade at all (welfare `0`) is a NAMED PREMISE.
Shared codes and hierarchy extend reach (they raise `φ` at a distance); that reading is THESIS here.
-/

namespace FortyTwo.Law.Enforcement.Dixit

open Finset FortyTwo.Law.Enforcement.Reputation

noncomputable section

/-- DEFINITION. The community problem: keep `(b, δ)`, break `(b + g, δ(1 - r))`. -/
def community (b g δ r : ℝ) : Problem := ⟨b, δ, b + g, δ * (1 - r)⟩

/-- DEFINITION. Keeping faith is optimal among all plans. -/
def Sustainable (b g δ r : ℝ) : Prop :=
  ∀ plan, (community b g δ r).value plan ≤ (community b g δ r).value Problem.keepAlways

lemma community_valid {b g δ r : ℝ} (hb : 0 ≤ b) (hg : 0 ≤ g) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : (community b g δ r).Valid where
  uKeep_nonneg := hb
  uBreak_nonneg := by show 0 ≤ b + g; linarith
  βKeep_nonneg := hδ0
  βKeep_lt_one := hδ1
  βBreak_nonneg := by show 0 ≤ δ * (1 - r); nlinarith
  βBreak_lt_one := by show δ * (1 - r) < 1; nlinarith

/-- **PROVED. Relational enforcement works iff `δ · reach` clears the threshold.** -/
theorem community_sustainable_iff {b g δ r : ℝ} (hb : 0 ≤ b) (hg : 0 ≤ g) (hδ0 : 0 ≤ δ)
    (hδ1 : δ < 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    Sustainable b g δ r ↔ (1 - δ) * g ≤ δ * r * b := by
  unfold Sustainable
  rw [Problem.keep_optimal_iff (community_valid hb hg hδ0 hδ1 hr0 hr1)]
  show b + g ≤ (1 - δ * (1 - r)) * (b / (1 - δ)) ↔ _
  have h1 : 0 < 1 - δ := by linarith
  rw [← mul_div_assoc, le_div_iff₀ h1]
  constructor <;> intro h <;> nlinarith

/-- PROVED. Sustainability is monotone in reach. -/
theorem sustainable_mono {b g δ r r' : ℝ} (hb : 0 ≤ b) (hg : 0 ≤ g) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hr0 : 0 ≤ r) (hrr' : r ≤ r') (hr'1 : r' ≤ 1) (h : Sustainable b g δ r) :
    Sustainable b g δ r' := by
  rw [community_sustainable_iff hb hg hδ0 hδ1 hr0 (hrr'.trans hr'1)] at h
  rw [community_sustainable_iff hb hg hδ0 hδ1 (hr0.trans hrr') hr'1]
  have : δ * r * b ≤ δ * r' * b := by
    apply mul_le_mul_of_nonneg_right _ hb
    exact mul_le_mul_of_nonneg_left hrr' hδ0
  linarith

/-- DEFINITION. Average reach to a partner drawn from `m` others at distances `1, …, m`. -/
def reach (φ : ℕ → ℝ) (m : ℕ) : ℝ := (∑ d ∈ range m, φ (d + 1)) / m

lemma reach_nonneg {φ : ℕ → ℝ} (h0 : ∀ d, 0 ≤ φ d) (m : ℕ) : 0 ≤ reach φ m :=
  div_nonneg (sum_nonneg fun _ _ => h0 _) (Nat.cast_nonneg m)

lemma reach_le_one {φ : ℕ → ℝ} (h1 : ∀ d, φ d ≤ 1) (m : ℕ) : reach φ m ≤ 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [reach]
  · have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    rw [reach, div_le_one hm']
    calc ∑ d ∈ range m, φ (d + 1) ≤ ∑ _d ∈ range m, (1 : ℝ) := sum_le_sum fun d _ => h1 _
      _ = m := by simp

/-- PROVED. One more member never raises average reach (antitone decay). -/
lemma reach_succ_le {φ : ℕ → ℝ} (hφ : Antitone φ) {m : ℕ} (hm : 1 ≤ m) :
    reach φ (m + 1) ≤ reach φ m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set S := ∑ d ∈ range m, φ (d + 1)
  have hS : (m : ℝ) * φ (m + 1) ≤ S := by
    calc (m : ℝ) * φ (m + 1) = ∑ _d ∈ range m, φ (m + 1) := by simp
      _ ≤ S := sum_le_sum fun d hd => hφ (by simp at hd; omega)
  unfold reach
  rw [sum_range_succ, div_le_div_iff₀ (by positivity) hm']
  push_cast
  nlinarith

/-- **PROVED. Average reach falls as the group grows.** -/
theorem reach_antitone {φ : ℕ → ℝ} (hφ : Antitone φ) {m m' : ℕ} (hm : 1 ≤ m) (hmm' : m ≤ m') :
    reach φ m' ≤ reach φ m := by
  induction m', hmm' using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih => exact (reach_succ_le hφ (hm.trans hk)).trans ih

/-- PROVED. With summable decay, `reach φ m ≤ (∑' d, φ (d + 1)) / m`. -/
theorem reach_le {φ : ℕ → ℝ} (h0 : ∀ d, 0 ≤ φ d) (hs : Summable fun d => φ (d + 1)) (m : ℕ) :
    reach φ m ≤ (∑' d, φ (d + 1)) / m :=
  div_le_div_of_nonneg_right (hs.sum_le_tsum _ fun _ _ => h0 _) (Nat.cast_nonneg m)

/-- **PROVED. There is a critical group size.** With `b, g > 0`, `0 < δ < 1`, antitone decay in
`[0, 1]` with summable tail: there is `N` such that for every group size `n ≥ 2`, relational
enforcement works iff `n ≤ N + 1`. -/
theorem critical_group_size {b g δ : ℝ} {φ : ℕ → ℝ} (hb : 0 < b) (hg : 0 < g) (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (hφ : Antitone φ) (h0 : ∀ d, 0 ≤ φ d) (h1 : ∀ d, φ d ≤ 1)
    (hs : Summable fun d => φ (d + 1)) :
    ∃ N : ℕ, ∀ n : ℕ, 2 ≤ n → (Sustainable b g δ (reach φ (n - 1)) ↔ n ≤ N + 1) := by
  classical
  set θ := (1 - δ) * g / (δ * b) with hθ
  have hθpos : 0 < θ := by
    have : 0 < 1 - δ := by linarith
    positivity
  have key : ∀ m, Sustainable b g δ (reach φ m) ↔ θ ≤ reach φ m := by
    intro m
    rw [community_sustainable_iff hb.le hg.le hδ0.le hδ1 (reach_nonneg h0 m) (reach_le_one h1 m),
      hθ, div_le_iff₀ (by positivity)]
    constructor <;> intro h <;> linarith
  -- some size fails
  obtain ⟨K, hK⟩ := exists_nat_gt ((∑' d, φ (d + 1)) / θ)
  have hex : ∃ k, reach φ (k + 1) < θ := by
    refine ⟨K, lt_of_le_of_lt (reach_le h0 hs (K + 1)) ?_⟩
    have hK1 : (0 : ℝ) < (K + 1 : ℕ) := by positivity
    rw [div_lt_iff₀ hK1]
    rw [div_lt_iff₀ hθpos] at hK
    push_cast
    nlinarith
  refine ⟨Nat.find hex, fun n hn => ?_⟩
  rw [key]
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    have hle : Nat.find hex + 1 ≤ n - 1 := by omega
    have := reach_antitone hφ (by omega) hle
    have := Nat.find_spec hex
    linarith
  · intro h
    have hlt : n - 1 - 1 < Nat.find hex := by omega
    have := Nat.find_min hex hlt
    push Not at this
    rwa [show n - 1 - 1 + 1 = n - 1 by omega] at this

/-- **PROVED. Explicit failure size for geometric decay.** With `φ d = λᵈ`, `0 ≤ λ < 1`,
`b ≥ 0`, `g ≥ 0`, `0 ≤ δ < 1`: if `(n - 1)·(1 - λ)·(1 - δ)·g > λ·δ·b` (and `n ≥ 2`) then relational
enforcement fails in a group of `n`. -/
theorem geometric_fails_beyond {b g δ lam : ℝ} {n : ℕ} (hb : 0 ≤ b) (hg : 0 ≤ g) (hδ0 : 0 ≤ δ)
    (hδ1 : δ < 1) (hl0 : 0 ≤ lam) (hl1 : lam < 1) (hn : 2 ≤ n)
    (hbig : lam * δ * b < (n - 1 : ℕ) * (1 - lam) * (1 - δ) * g) :
    ¬ Sustainable b g δ (reach (fun d => lam ^ d) (n - 1)) := by
  have h0 : ∀ d, 0 ≤ lam ^ d := fun d => pow_nonneg hl0 d
  have h1 : ∀ d, lam ^ d ≤ 1 := fun d => pow_le_one₀ hl0 hl1.le
  have hs : Summable fun d => lam ^ (d + 1) := by
    simpa [pow_succ] using (summable_geometric_of_lt_one hl0 hl1).mul_right lam
  have htsum : ∑' d, lam ^ (d + 1) = lam / (1 - lam) := by
    simp_rw [pow_succ]
    rw [tsum_mul_right, tsum_geometric_of_lt_one hl0 hl1, div_eq_inv_mul]
  have hm : (0 : ℝ) < (n - 1 : ℕ) := by
    have : 1 ≤ n - 1 := by omega
    exact_mod_cast this
  have hr := reach_le h0 hs (n - 1)
  rw [htsum] at hr
  rw [community_sustainable_iff hb hg hδ0 hδ1 (reach_nonneg h0 _) (reach_le_one h1 _)]
  intro h
  have h1l : 0 < 1 - lam := by linarith
  -- δ·r·b ≤ δ·b·λ/((1-λ)(n-1)) < (1-δ) g
  have hr' : reach (fun d => lam ^ d) (n - 1) * ((n - 1 : ℕ) * (1 - lam)) ≤ lam := by
    rw [div_div, le_div_iff₀ (by positivity)] at hr
    linarith
  have : δ * b * (reach (fun d => lam ^ d) (n - 1) * ((n - 1 : ℕ) * (1 - lam))) ≤ δ * b * lam :=
    mul_le_mul_of_nonneg_left hr' (by positivity)
  have hpos : 0 < ((n - 1 : ℕ) : ℝ) * (1 - lam) := by positivity
  nlinarith

/-- DEFINITION. Per-period welfare under relational enforcement alone (trade if sustainable,
otherwise none). -/
def informalWelfare (b g δ : ℝ) (φ : ℕ → ℝ) (n : ℕ) : ℝ :=
  open Classical in if Sustainable b g δ (reach φ (n - 1)) then n * b else 0

/-- DEFINITION. Per-period welfare with a paid monitor costing `F` (NAMED PREMISE: the monitor
secures honest dealing in a group of any size). -/
def formalWelfare (b F : ℝ) (n : ℕ) : ℝ := n * b - F

/-- **PROVED. The exact crossover.** Let `N` be the critical size (relational enforcement works in
a group of `n ≥ 2` iff `n ≤ N + 1`). With `F ≥ 0`, a paid monitor strictly raises welfare iff the
group is beyond the critical size and `F < n·b`. -/
theorem formal_beats_informal_iff {b g δ F : ℝ} {φ : ℕ → ℝ} {N n : ℕ} (hF : 0 ≤ F) (hn : 2 ≤ n)
    (hN : ∀ n : ℕ, 2 ≤ n → (Sustainable b g δ (reach φ (n - 1)) ↔ n ≤ N + 1)) :
    informalWelfare b g δ φ n < formalWelfare b F n ↔ N + 1 < n ∧ F < n * b := by
  unfold informalWelfare formalWelfare
  by_cases hs : Sustainable b g δ (reach φ (n - 1))
  · rw [ite_eq_left hs]
    have := (hN n hn).1 hs
    constructor
    · intro h; linarith
    · rintro ⟨h, -⟩; omega
  · rw [ite_eq_right hs]
    have : N + 1 < n := by
      by_contra h
      exact hs ((hN n hn).2 (by omega))
    constructor
    · intro h; exact ⟨this, by linarith⟩
    · rintro ⟨-, h⟩; linarith

/-- PROVED. The middle band: beyond the critical size, with `n·b ≤ F`, neither regime yields
positive welfare. -/
theorem middle_band {b g δ F : ℝ} {φ : ℕ → ℝ} {N n : ℕ} (hn : 2 ≤ n)
    (hN : ∀ n : ℕ, 2 ≤ n → (Sustainable b g δ (reach φ (n - 1)) ↔ n ≤ N + 1))
    (hbig : N + 1 < n) (hF : n * b ≤ F) :
    informalWelfare b g δ φ n = 0 ∧ formalWelfare b F n ≤ 0 := by
  have hs : ¬ Sustainable b g δ (reach φ (n - 1)) := fun h => by
    have := (hN n hn).1 h; omega
  refine ⟨by simp [informalWelfare, hs], by unfold formalWelfare; linarith⟩

end

end FortyTwo.Law.Enforcement.Dixit
