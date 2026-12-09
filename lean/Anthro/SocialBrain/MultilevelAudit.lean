/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Anthro.Multilevel.BachelorThreat
import Anthro.Multilevel.Infanticide
import Anthro.Multilevel.Socioecology
import Anthro.Multilevel.Aggregation
import Anthro.Multilevel.DeepStructure
import Mathlib.Tactic

/-!
# Symmetric audit of the multilevel-society formalisations

Applies the same mathematical and identifiability standard used on the social brain hypothesis
to the multilevel-society models formalised in `Anthro.Multilevel` (Grueter, Chapais & Zinner
2012, *International Journal of Primatology* 33:1002–1037; Grueter et al. 2017, *Current
Biology* 27:R984–R986; Grueter et al. 2020, *Trends in Ecology & Evolution* 35:834–847;
Qi et al. 2014, *Nature Communications* 5:5296; Qi et al. 2017, *Proceedings of the Royal
Society B* 284:20171480; Sterck, Watts & van Schaik 1997, *Behavioral Ecology and
Sociobiology* 41:291–309; Chapais 2008, *Primeval Kinship*; Chapais 2011, *Science*
331:1276–1277).

## Main results (all PROVED inside the stated multilevel models)

1. **Schedule sensitivity in bachelor-threat aggregation** (`constant_risk_no_aggregation`,
   `coalition_vs_dilution_divergence`): the band-formation inequality `c k < V ρ` depends on
   the `ρ / k` dilution premise (Model A). Under any constant takeover-risk schedule `r n = ρ`
   inside `BachelorThreat.aggregation_gain_iff_general`, aggregation never beats solitude
   (`k = 1`) for any `k ≥ 2` and `c > 0`. Moreover, Model A
   (`optSize (V ρ / c)`) and Model B (`kmin E e`) make structurally divergent predictions:
   holding bachelor strength `(E, e)` fixed so Model B's optimum stays pinned at `kmin E e`,
   raising unit value `V` pushes Model A's optimum past `kmin E e + M` for every `M : ℕ`.
2. **Sexual conflict over band formation** (`band_size_sexual_conflict`): in `Infanticide` +
   `BachelorThreat`, whenever `V * ρ < c * k` and `cf * k < W * ι * ρ` (`k ≥ 2`), the female
   strictly prefers a band of `k` to solitude while the leader male strictly prefers solitude to
   the band of `k`.
3. **Sign indeterminacy of seasonality** (`seasonality_sign_indeterminate`): inside
   `Aggregation.bandCost`, increasing seasonality `σ = 0 → σ' = 1` strictly increases the
   optimal band size (`1 → 3`) under one nonnegative parameter tuple and strictly decreases it
   (`3 → 1`) under another. Comparative climate–group-size slopes cannot test the model without
   measuring huddling benefit `h` and scarcity cost `m` separately.
4. **Unobserved-cost boundary sensitivity in the socioecological classification**
   (`ecological_class_boundary_sensitivity`): for any group size `n > 0` and patch size
   `0 < s < n`, varying the unobserved fighting cost `κ` at fixed `(s, n, q, δ, QB, κB)` flips
   `Socioecology.groupClass` between a resident-nepotistic class and a non-nepotistic class.
5. **Exact premise dependence in the kinship-tier model** (`unbonded_disperser_no_effect`):
   in `DeepStructure`, inserting any unbonded disperser `i` (`¬ pop.bonded i`) leaves the `Link`
   and `tribe` relations unchanged (`tribe pop (insert i D) = tribe pop D`).
-/

namespace Unification.Anthro.SocialBrain.MultilevelAudit

open Anthro.Multilevel.BachelorThreat
open Anthro.Multilevel.Infanticide
open Anthro.Multilevel.Socioecology
open Anthro.Multilevel.Aggregation
open Anthro.Multilevel.DeepStructure
open Anthro.Power.ReverseDominance

noncomputable section

/-- PROVED. Under any constant takeover-risk schedule (`∀ n, r n = ρ`) in
`BachelorThreat.aggregation_gain_iff_general`, aggregating into a band of `k ≥ 2` units never
improves a leader's payoff over solitude (`k = 1`) when feeding competition `c > 0`. -/
theorem constant_risk_no_aggregation {V ρ c : ℝ} {r : ℕ → ℝ}
    (hconst : ∀ n, r n = ρ) (hc : 0 < c) {k : ℕ} (hk : 2 ≤ k) :
    ¬ (V * (1 - r 1) < V * (1 - r k) - c * ((k : ℝ) - 1)) := by
  rw [aggregation_gain_iff_general, hconst 1, hconst k, sub_self, mul_zero]
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  linarith [mul_pos hc hk1]

/-- PROVED. **Model A vs. Model B divergence in bachelor-threat aggregation.**
Fix any bachelor group strength `E ≥ 0`, leader strength `e > 0`, takeover rate `ρ > 0`,
feeding cost `c > 0`, and any target gap `M : ℕ`. Then there exists a unit value `V > 0`
such that Model B's optimal band size remains pinned at `kmin E e` while Model A's optimal
band size `optSize (V * ρ / c)` strictly exceeds `kmin E e + M`. -/
theorem coalition_vs_dilution_divergence {E e ρ c : ℝ} (hE : 0 ≤ E) (he : 0 < e)
    (hρ : 0 < ρ) (hc : 0 < c) (M : ℕ) :
    ∃ V : ℝ, 0 < V ∧
      c * ((kmin E e : ℝ) - 1) < V ∧
      (∀ k, 1 ≤ k → coalitionPayoff E e V c k ≤ coalitionPayoff E e V c (kmin E e)) ∧
      kmin E e + M < optSize (V * ρ / c) := by
  set K := kmin E e + M + 1
  set R : ℝ := ((K : ℝ) * ((K : ℝ) + 1)) + 1
  set V1 : ℝ := R * c / ρ
  set V2 : ℝ := c * ((kmin E e : ℝ) - 1) + 1
  set V : ℝ := max V1 V2
  have hRpos : 0 < R := by positivity
  have hV1pos : 0 < V1 := div_pos (mul_pos hRpos hc) hρ
  have hVpos : 0 < V := lt_of_lt_of_le hV1pos (le_max_left _ _)
  have hpay : c * ((kmin E e : ℝ) - 1) < V := by
    have hlt : c * ((kmin E e : ℝ) - 1) < V2 := by linarith
    exact lt_of_lt_of_le hlt (le_max_right _ _)
  have hcoal := coalition_optimal_size hE he hc.le hpay
  have hratio : R ≤ V * ρ / c := by
    have hV1le : V1 ≤ V := le_max_left _ _
    have hmul : V1 * ρ / c ≤ V * ρ / c :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hV1le hρ.le) hc.le
    have heq : V1 * ρ / c = R := by
      simp only [V1]
      field_simp
    linarith
  have hopt_gt : K < optSize (V * ρ / c) := by
    by_contra hle
    push Not at hle
    have hspec := (optSize_spec (V * ρ / c)).2
    have hkle : (optSize (V * ρ / c) : ℝ) ≤ K := by exact_mod_cast hle
    have hprod : (optSize (V * ρ / c) : ℝ) * ((optSize (V * ρ / c) : ℝ) + 1) ≤
        (K : ℝ) * ((K : ℝ) + 1) := by nlinarith
    have : R ≤ (K : ℝ) * ((K : ℝ) + 1) := hratio.trans (hspec.trans hprod)
    simp only [R] at this
    linarith
  refine ⟨V, hVpos, hpay, hcoal, ?_⟩
  omega

/-- PROVED. **Sexual conflict over band formation.**
For any band size `k ≥ 2`, whenever `V * ρ < c * k` and `cf * k < W * ι * ρ`, the female
strictly prefers the band of `k` units over solitude while the leader male strictly prefers
solitude over the band of `k` units. -/
theorem band_size_sexual_conflict {V W ι ρ c cf : ℝ} {k : ℕ} (hk : 2 ≤ k)
    (hleader : V * ρ < c * k) (hfemale : cf * k < W * ι * ρ) :
    leaderPayoff V ρ c k < leaderPayoff V ρ c 1 ∧
      femalePayoff W ι ρ cf 1 < femalePayoff W ι ρ cf k := by
  have hkpos : (0 : ℝ) < k := by positivity
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hl : leaderPayoff V ρ c k < leaderPayoff V ρ c 1 := by
    have hdiff : leaderPayoff V ρ c 1 - leaderPayoff V ρ c k =
        ((k : ℝ) - 1) * (c * k - V * ρ) / k := by
      have hk0 : (k : ℝ) ≠ 0 := hkpos.ne'
      unfold leaderPayoff
      push_cast
      field_simp
      ring
    have hpos : 0 < leaderPayoff V ρ c 1 - leaderPayoff V ρ c k := by
      rw [hdiff]
      exact div_pos (mul_pos hk1 (by linarith)) hkpos
    linarith
  have hf : femalePayoff W ι ρ cf 1 < femalePayoff W ι ρ cf k :=
    (female_prefers_band_iff hk).2 (by linarith)
  exact ⟨hl, hf⟩

/-- PROVED (helper). Exact evaluation of `optSize R` when `(k-1)k < R ≤ k(k+1)`. -/
lemma optSize_eq_of_bracket {R : ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hlo : ((k : ℝ) - 1) * k < R) (hhi : R ≤ (k : ℝ) * (k + 1)) :
    optSize R = k := by
  obtain ⟨h1, hspec⟩ := optSize_spec R
  apply le_antisymm
  · classical
    unfold optSize
    exact Nat.find_min' (exists_bracket R) ⟨hk, hhi⟩
  · by_contra hlt
    push Not at hlt
    have hle : optSize R ≤ k - 1 := by omega
    have hcast : (optSize R : ℝ) ≤ (k : ℝ) - 1 := by
      have : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub hk, Nat.cast_one]
      rw [← this]
      exact_mod_cast hle
    have hnonneg : (0 : ℝ) ≤ optSize R := Nat.cast_nonneg _
    have hprod : (optSize R : ℝ) * ((optSize R : ℝ) + 1) ≤ ((k : ℝ) - 1) * k := by
      nlinarith
    linarith

/-- PROVED. **Sign indeterminacy of seasonality in `Anthro.Multilevel.Aggregation`.**
Within the exact same seasonal-aggregation model (`bandCost`), increasing seasonality from
`σ = 0` to `σ' = 1` strictly **increases** the optimal band size (`1 → 3`) under nonnegative
parameters `(P = 1, h = 11, c₀ = 1, m = 0)` and strictly **decreases** the optimal band size
(`3 → 1`) under nonnegative parameters `(P = 12, h = 0, c₀ = 1, m = 11)`. -/
theorem seasonality_sign_indeterminate :
    optSize ((1 + 0 * 11 : ℝ) / (1 + 0 * 0)) = 1 ∧
      optSize ((1 + 1 * 11 : ℝ) / (1 + 1 * 0)) = 3 ∧
      optSize ((1 + 0 * 11 : ℝ) / (1 + 0 * 0)) < optSize ((1 + 1 * 11 : ℝ) / (1 + 1 * 0)) ∧
      optSize ((12 + 0 * 0 : ℝ) / (1 + 0 * 11)) = 3 ∧
      optSize ((12 + 1 * 0 : ℝ) / (1 + 1 * 11)) = 1 ∧
      optSize ((12 + 1 * 0 : ℝ) / (1 + 1 * 11)) < optSize ((12 + 0 * 0 : ℝ) / (1 + 0 * 11)) := by
  have h1 : optSize (1 : ℝ) = 1 := optSize_eq_of_bracket (by omega) (by norm_num) (by norm_num)
  have h3 : optSize (12 : ℝ) = 3 := optSize_eq_of_bracket (by omega) (by norm_num) (by norm_num)
  have hA0 : ((1 + 0 * 11 : ℝ) / (1 + 0 * 0)) = 1 := by norm_num
  have hA1 : ((1 + 1 * 11 : ℝ) / (1 + 1 * 0)) = 12 := by norm_num
  have hB0 : ((12 + 0 * 0 : ℝ) / (1 + 0 * 11)) = 12 := by norm_num
  have hB1 : ((12 + 1 * 0 : ℝ) / (1 + 1 * 11)) = 1 := by norm_num
  rw [hA0, hA1, hB0, hB1, h1, h3]
  exact ⟨rfl, rfl, by omega, rfl, rfl, by omega⟩

/-- PROVED. **Unobserved fighting-cost sensitivity in the socioecological classification.**
For any group size `n > 0`, patch size `s` with `0 < s < n`, and patch quality `q > 0`, there
exist positive fighting costs `κ₁, κ₂` yielding opposite sides of the within-group contest
boundary at the exact same `(s, n, q, δ, QB, κB)`. -/
theorem ecological_class_boundary_sensitivity {q s n δ QB κB : ℝ}
    (hq : 0 < q) (hs0 : 0 < s) (hsn : s < n) :
    ∃ κ₁ κ₂ : ℝ, 0 < κ₁ ∧ 0 < κ₂ ∧
      (groupClass q s n κ₁ δ QB κB = .residentNepotistic ∨
        groupClass q s n κ₁ δ QB κB = .residentNepotisticTolerant) ∧
      ¬ (groupClass q s n κ₂ δ QB κB = .residentNepotistic ∨
        groupClass q s n κ₂ δ QB κB = .residentNepotisticTolerant) := by
  have hn : 0 < n := lt_trans hs0 hsn
  refine ⟨q * (1 - s / n) / 2, q, ?_, hq, ?_, ?_⟩
  · have hlt : s / n < 1 := (div_lt_one hn).mpr hsn
    exact div_pos (mul_pos hq (by linarith)) two_pos
  · have hκ1 : 0 ≤ q * (1 - s / n) / 2 := by
      have hlt : s / n < 1 := (div_lt_one hn).mpr hsn
      exact div_nonneg (mul_nonneg hq.le (by linarith)) two_pos.le
    rw [sterck_class_by_patch hq hn hκ1]
    have hq0 : q ≠ 0 := hq.ne'
    have hn0 : n ≠ 0 := hn.ne'
    have hdiff : n * (1 - q * (1 - s / n) / 2 / q) - s = (n - s) / 2 := by
      field_simp
      ring
    linarith
  · rw [sterck_class_by_patch hq hn hq.le]
    have hq0 : q ≠ 0 := hq.ne'
    rw [div_self hq0, sub_self, mul_zero]
    linarith

/-- PROVED. **Exact dependence on the pair-bond premise in `Anthro.Multilevel.DeepStructure`.**
Adding an unbonded disperser `i` (`¬ pop.bonded i`) to any disperser set `D` creates no new
direct links and leaves the tribe equivalence relation completely unchanged. -/
theorem unbonded_disperser_no_effect {ι G : Type*} (pop : Population ι G) (D : Set ι)
    {i : ι} (hunb : ¬ pop.bonded i) :
    Link pop (insert i D) = Link pop D ∧ tribe pop (insert i D) = tribe pop D := by
  have hlink : Link pop (insert i D) = Link pop D := by
    funext g h
    apply propext
    constructor
    · rintro ⟨j, hj, hb, hrel⟩
      rcases Set.mem_insert_iff.mp hj with rfl | hjD
      · exact absurd hb hunb
      · exact ⟨j, hjD, hb, hrel⟩
    · exact link_mono pop (Set.subset_insert i D)
  refine ⟨hlink, ?_⟩
  unfold tribe
  rw [hlink]

end

end Unification.Anthro.SocialBrain.MultilevelAudit
