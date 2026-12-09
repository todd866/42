/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Anthro.SocialStructure.GroupCompetition
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Group competition of any shape: the iff with a covariance in place of `β · Var_G(Z)`

`GroupCompetition` treats linear zero-sum competition, `β · (Z_g - z̄)`. Here an individual's
fitness is `w i = w₀ - c · z i + A (grp i)`, where `A g` is any group-level payoff that every
member of group `g` receives (`groupBenefitFitness`, DEFINITION). `A` may be a non-linear
function of the group's mean trait, or a contest share computed from the whole profile of
group means. Individuals bear the fitness; a group is a cell of `grp`.

## Main results

1. **Price decomposition for any group payoff** (`group_benefit_price`):
   `w̄ · Δz̄ = Cov_G(A, Z) - c · Var(z)` under faithful transmission.
2. **Rises iff** (`group_benefit_rises_iff`): with `w̄ > 0`, the costly trait rises iff
   `c · Var(z) < Cov_G(A, Z)`. `A` need not be zero-sum, so this covers public-goods and
   other non-zero-sum payoffs. The linear case `A g = β (Z_g - c₀)` has
   `Cov_G(A, Z) = β · Var_G(Z)` (`linear_payoff_cov`), which gives back
   `Unification.Anthro.SocialStructure.cooperation_rises_iff`.
3. **Monotone payoffs** (`wCov_double_sum`, `wCov_comp_monotone_nonneg`): if `A g = φ (Z_g)` with
   `φ` monotone, `Cov_G(A, Z) ≥ 0` (a weighted Chebyshev sum inequality), so a monotone
   group payoff never works against the trait between groups.
4. **No between-group variance, no rise** (`rise_requires_between_variance`): if `c > 0`,
   the trait varies within groups, and all groups share the same mean trait, the trait
   cannot rise, whatever the shape of `A`.
5. **Contest success function** (`contestShare`, `contestShare_total`,
   `contest_rises_iff`): with a fixed prize `R ≥ 0` split among groups in proportion to
   `Z_g ^ a` (`a > 0`; a Tullock-form contest, G. Tullock, *Efficient Rent Seeking*, in
   *Efficient Rent-Seeking* (2001), Springer, doi `10.1007/978-1-4757-5055-3_2` [verify the
   original 1980 publication]), the prize is conserved (constant-sum), and the trait rises
   iff `c · Var(z) < Cov_G(share, Z)` (an instance of item 2), a covariance that is
   non-negative.

What is not proved: a closed form of `Cov_G(share, Z)` in terms of `Var_G(Z)` for `a ≠ 1`;
only its sign is.
-/

namespace Unification.Anthro.SocialStructure

noncomputable section

open Finset Unification.Anthro.Price

variable {ι γ : Type*} [DecidableEq γ]

/-- Fitness with a group-level payoff `A`: `w i = w₀ - c · z i + A (grp i)`. DEFINITION. -/
def groupBenefitFitness (grp : ι → γ) (z : ι → ℝ) (w₀ c : ℝ) (A : γ → ℝ) (i : ι) : ℝ :=
  w₀ - c * z i + A (grp i)

section Support

variable {G : Finset γ} {Q : γ → ℝ}

omit [DecidableEq γ] in
lemma wMean_congr_support {f f' : γ → ℝ} (h : ∀ g ∈ G, Q g ≠ 0 → f g = f' g) :
    wMean G Q f = wMean G Q f' := by
  unfold wMean
  refine sum_congr rfl fun g hg => ?_
  by_cases hQ : Q g = 0
  · simp [hQ]
  · rw [h g hg hQ]

omit [DecidableEq γ] in
lemma wCov_congr_support {f f' k : γ → ℝ} (h : ∀ g ∈ G, Q g ≠ 0 → f g = f' g) :
    wCov G Q f k = wCov G Q f' k := by
  unfold wCov
  rw [wMean_congr_support h]
  refine sum_congr rfl fun g hg => ?_
  by_cases hQ : Q g = 0
  · simp [hQ]
  · rw [h g hg hQ]

end Support

/-- BRIDGE. **Price decomposition for any group payoff.** With faithful transmission, weights
non-negative and summing to one, and non-zero mean fitness,
`w̄ · Δz̄ = Cov_G(A, Z) - c · Var(z)`. -/
theorem group_benefit_price {s : Finset ι} {G : Finset γ} {grp : ι → γ}
    (hgrp : ∀ i ∈ s, grp i ∈ G) {q : ι → ℝ} (hq : ∑ i ∈ s, q i = 1)
    (hq0 : ∀ i ∈ s, 0 ≤ q i) (z : ι → ℝ) (w₀ c : ℝ) (A : γ → ℝ)
    (hw : wMean s q (groupBenefitFitness grp z w₀ c A) ≠ 0) :
    wMean s q (groupBenefitFitness grp z w₀ c A) *
        traitChange s q (groupBenefitFitness grp z w₀ c A) z z =
      wCov G (groupWeight s q grp) A (groupMean s q grp z) - c * wVar s q z := by
  have hQ : ∑ g ∈ G, groupWeight s q grp g = 1 := by rw [groupWeight_sum hgrp, hq]
  rw [multilevel_price_expanded hgrp hq hq0 hw z z, transmissionTerm_faithful, add_zero]
  -- within each group: the payoff is constant, so the within-group covariance is `-c Var_g`
  have hwithin_g : ∀ g ∈ G, groupWeight s q grp g ≠ 0 →
      withinGroupCov s q grp (groupBenefitFitness grp z w₀ c A) z g =
        -c * withinGroupCov s q grp z z g := by
    intro g _ hQg
    have hq_g := condWeight_sum (s := s) (q := q) grp hQg
    have hpt : ∀ i ∈ groupFiber s grp g,
        groupBenefitFitness grp z w₀ c A i = (w₀ + A g) - c * z i := by
      intro i hi
      unfold groupBenefitFitness
      rw [(mem_filter.mp hi).2]
      ring
    have hw' : withinGroupCov s q grp (groupBenefitFitness grp z w₀ c A) z g =
        wCov (groupFiber s grp g) (condWeight s q grp g) (fun i => (w₀ + A g) - c * z i) z := by
      have hm : wMean (groupFiber s grp g) (condWeight s q grp g)
          (groupBenefitFitness grp z w₀ c A) =
          wMean (groupFiber s grp g) (condWeight s q grp g) (fun i => (w₀ + A g) - c * z i) := by
        unfold wMean; exact sum_congr rfl fun i hi => by rw [hpt i hi]
      unfold withinGroupCov wCov
      rw [hm]
      exact sum_congr rfl fun i hi => by rw [hpt i hi]
    rw [hw', wCov_sub_left hq_g, wCov_const_left hq_g, zero_sub, wCov_const_mul_left hq_g]
    unfold withinGroupCov
    ring
  have hwithin : wMean G (groupWeight s q grp)
      (withinGroupCov s q grp (groupBenefitFitness grp z w₀ c A) z) =
        -c * wMean G (groupWeight s q grp) (fun g => withinGroupCov s q grp z z g) := by
    rw [← wMean_const_mul]
    exact wMean_congr_support hwithin_g
  -- between groups: group-mean fitness is `w₀ - c Z_g + A g`
  have hW : ∀ g ∈ G, groupWeight s q grp g ≠ 0 →
      groupMean s q grp (groupBenefitFitness grp z w₀ c A) g =
        (fun g => (w₀ + A g) - c * groupMean s q grp z g) g := by
    intro g _ hQg
    have hq_g := condWeight_sum (s := s) (q := q) grp hQg
    unfold groupMean
    have : wMean (groupFiber s grp g) (condWeight s q grp g)
        (groupBenefitFitness grp z w₀ c A) =
        wMean (groupFiber s grp g) (condWeight s q grp g) (fun i => (w₀ + A g) - c * z i) := by
      unfold wMean
      refine sum_congr rfl fun i hi => ?_
      unfold groupBenefitFitness
      rw [(mem_filter.mp hi).2]
      ring
    rw [this, wMean_sub, wMean_const hq_g, wMean_const_mul]
  have hbtw : wCov G (groupWeight s q grp) (groupMean s q grp (groupBenefitFitness grp z w₀ c A))
      (groupMean s q grp z) =
        wCov G (groupWeight s q grp) A (groupMean s q grp z) -
          c * wVar G (groupWeight s q grp) (groupMean s q grp z) := by
    rw [wCov_congr_support hW, wCov_sub_left hQ, wCov_add_left hQ, wCov_const_left hQ,
      zero_add, wCov_const_mul_left hQ]
    rfl
  rw [hbtw, hwithin, law_of_total_variance hgrp hq hq0 z]
  ring

/-- **Rises iff, any group payoff.** With positive mean fitness the costly trait rises iff
`c · Var(z) < Cov_G(A, Z)`. -/
theorem group_benefit_rises_iff {s : Finset ι} {G : Finset γ} {grp : ι → γ}
    (hgrp : ∀ i ∈ s, grp i ∈ G) {q : ι → ℝ} (hq : ∑ i ∈ s, q i = 1)
    (hq0 : ∀ i ∈ s, 0 ≤ q i) (z : ι → ℝ) (w₀ c : ℝ) (A : γ → ℝ)
    (hw : 0 < wMean s q (groupBenefitFitness grp z w₀ c A)) :
    0 < traitChange s q (groupBenefitFitness grp z w₀ c A) z z ↔
      c * wVar s q z < wCov G (groupWeight s q grp) A (groupMean s q grp z) := by
  have h := group_benefit_price hgrp hq hq0 z w₀ c A hw.ne'
  constructor
  · intro hpos
    have := mul_pos hw hpos
    linarith
  · intro hlt
    exact pos_of_mul_pos_right (by linarith) hw.le

section Chebyshev

variable {G : Finset γ} {Q : γ → ℝ}

omit [DecidableEq γ] in
/-- BRIDGE. Double-sum form of a weighted covariance (weights summing to one):
`2 · Cov(a, b) = ∑_g ∑_h Q_g Q_h (a_g - a_h)(b_g - b_h)`. -/
theorem wCov_double_sum (hQ : ∑ g ∈ G, Q g = 1) (a b : γ → ℝ) :
    2 * wCov G Q a b = ∑ g ∈ G, ∑ h ∈ G, Q g * Q h * ((a g - a h) * (b g - b h)) := by
  rw [wCov_eq_mean_mul_sub hQ]
  unfold wMean
  have e1 : ∑ g ∈ G, ∑ h ∈ G, Q g * Q h * ((a g - a h) * (b g - b h)) =
      (∑ g ∈ G, Q g * (a g * b g)) * (∑ h ∈ G, Q h) +
        (∑ g ∈ G, Q g) * (∑ h ∈ G, Q h * (a h * b h)) -
        (∑ g ∈ G, Q g * a g) * (∑ h ∈ G, Q h * b h) -
        (∑ g ∈ G, Q g * b g) * (∑ h ∈ G, Q h * a h) := by
    simp only [sum_mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun g _ => sum_congr rfl fun h _ => by ring
  rw [e1, hQ]
  ring

omit [DecidableEq γ] in
/-- BRIDGE. **Weighted Chebyshev inequality.** If `φ` is monotone (non-decreasing) and the weights are non-negative and
sum to one, `Cov_G(φ ∘ Z, Z) ≥ 0`. -/
theorem wCov_comp_monotone_nonneg (hQ : ∑ g ∈ G, Q g = 1) (hQ0 : ∀ g ∈ G, 0 ≤ Q g)
    {φ : ℝ → ℝ} (hφ : Monotone φ) (Z : γ → ℝ) :
    0 ≤ wCov G Q (fun g => φ (Z g)) Z := by
  have h := wCov_double_sum hQ (fun g => φ (Z g)) Z
  have hnn : 0 ≤ ∑ g ∈ G, ∑ h ∈ G, Q g * Q h * ((φ (Z g) - φ (Z h)) * (Z g - Z h)) := by
    refine sum_nonneg fun g hg => sum_nonneg fun h hh => ?_
    refine mul_nonneg (mul_nonneg (hQ0 g hg) (hQ0 h hh)) ?_
    rcases le_total (Z g) (Z h) with hle | hle
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hφ hle)) (sub_nonpos.mpr hle)
    · exact mul_nonneg (sub_nonneg.mpr (hφ hle)) (sub_nonneg.mpr hle)
  linarith

omit [DecidableEq γ] in
/-- BRIDGE. Weighted Chebyshev, for a function monotone (non-decreasing) on a set containing every
group mean. -/
theorem wCov_comp_monotoneOn_nonneg (hQ : ∑ g ∈ G, Q g = 1) (hQ0 : ∀ g ∈ G, 0 ≤ Q g)
    {φ : ℝ → ℝ} {S : Set ℝ} (hφ : MonotoneOn φ S) (Z : γ → ℝ) (hZ : ∀ g ∈ G, Z g ∈ S) :
    0 ≤ wCov G Q (fun g => φ (Z g)) Z := by
  have h := wCov_double_sum hQ (fun g => φ (Z g)) Z
  have hnn : 0 ≤ ∑ g ∈ G, ∑ h ∈ G, Q g * Q h * ((φ (Z g) - φ (Z h)) * (Z g - Z h)) := by
    refine sum_nonneg fun g hg => sum_nonneg fun h hh => ?_
    refine mul_nonneg (mul_nonneg (hQ0 g hg) (hQ0 h hh)) ?_
    rcases le_total (Z g) (Z h) with hle | hle
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (hφ (hZ g hg) (hZ h hh) hle)) (sub_nonpos.mpr hle)
    · exact mul_nonneg (sub_nonneg.mpr (hφ (hZ h hh) (hZ g hg) hle)) (sub_nonneg.mpr hle)
  linarith

omit [DecidableEq γ] in
/-- The linear payoff `β (Z_g - c₀)` has covariance `β · Var_G(Z)` with the group means. -/
theorem linear_payoff_cov (hQ : ∑ g ∈ G, Q g = 1) (β c₀ : ℝ) (Z : γ → ℝ) :
    wCov G Q (fun g => β * (Z g - c₀)) Z = β * wVar G Q Z := by
  have h : (fun g => β * (Z g - c₀)) = fun g => β * Z g - β * c₀ := by funext g; ring
  rw [h, wCov_sub_left hQ, wCov_const_left hQ, sub_zero, wCov_const_mul_left hQ]
  rfl

end Chebyshev

/-- **No between-group variance, no rise, whatever the payoff shape.** If `c > 0`, the trait
varies within groups (`E_G[Var_g(z)] > 0`), and every populated group has the same mean
trait, the costly trait cannot rise. -/
theorem rise_requires_between_variance {s : Finset ι} {G : Finset γ} {grp : ι → γ}
    (hgrp : ∀ i ∈ s, grp i ∈ G) {q : ι → ℝ} (hq : ∑ i ∈ s, q i = 1)
    (hq0 : ∀ i ∈ s, 0 ≤ q i) (z : ι → ℝ) (w₀ : ℝ) {c : ℝ} (hc : 0 < c) (A : γ → ℝ)
    (hw : 0 < wMean s q (groupBenefitFitness grp z w₀ c A))
    (hwithin : 0 < wMean G (groupWeight s q grp) (fun g => withinGroupCov s q grp z z g))
    (Zc : ℝ) (hsame : ∀ g ∈ G, groupWeight s q grp g ≠ 0 → groupMean s q grp z g = Zc) :
    ¬ 0 < traitChange s q (groupBenefitFitness grp z w₀ c A) z z := by
  have hQ : ∑ g ∈ G, groupWeight s q grp g = 1 := by rw [groupWeight_sum hgrp, hq]
  rw [group_benefit_rises_iff hgrp hq hq0 z w₀ c A hw, not_lt]
  have hcov : wCov G (groupWeight s q grp) A (groupMean s q grp z) = 0 :=
    wCov_zero_of_eq_on_support hQ _ _ Zc hsame
  have hVB : 0 ≤ wVar G (groupWeight s q grp) (groupMean s q grp z) :=
    wVar_nonneg (fun g _ => groupWeight_nonneg hq0 grp g) _
  rw [hcov, law_of_total_variance hgrp hq hq0 z]
  nlinarith

section Contest

variable {G : Finset γ} {Q : γ → ℝ}

/-- Contest share: a prize `R` split among groups in proportion to `Z_g ^ a`.
DEFINITION. -/
def contestShare (G : Finset γ) (Q : γ → ℝ) (R a : ℝ) (Z : γ → ℝ) (g : γ) : ℝ :=
  R * Z g ^ a / ∑ h ∈ G, Q h * Z h ^ a

omit [DecidableEq γ] in
/-- The contest conserves the prize: its weighted total is `R` (constant-sum between groups). -/
theorem contestShare_total (R a : ℝ) (Z : γ → ℝ) (hS : ∑ h ∈ G, Q h * Z h ^ a ≠ 0) :
    wMean G Q (contestShare G Q R a Z) = R := by
  unfold wMean contestShare
  simp_rw [mul_div_assoc', ← sum_div]
  rw [div_eq_iff hS, mul_sum]
  exact sum_congr rfl fun g _ => by ring

omit [DecidableEq γ] in
/-- The contest share is a monotone function of the group's mean trait on `[0, ∞)` when
`R ≥ 0`, `a ≥ 0` and the denominator is positive; hence `Cov_G(share, Z) ≥ 0`. -/
theorem contest_cov_nonneg (hQ : ∑ g ∈ G, Q g = 1) (hQ0 : ∀ g ∈ G, 0 ≤ Q g) {R a : ℝ}
    (hR : 0 ≤ R) (ha : 0 ≤ a) (Z : γ → ℝ) (hZ : ∀ g ∈ G, 0 ≤ Z g)
    (hS : 0 < ∑ h ∈ G, Q h * Z h ^ a) :
    0 ≤ wCov G Q (contestShare G Q R a Z) Z := by
  have hmono : MonotoneOn (fun x : ℝ => R * x ^ a / ∑ h ∈ G, Q h * Z h ^ a) (Set.Ici 0) := by
    intro x hx y hy hxy
    apply div_le_div_of_nonneg_right _ hS.le
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx hxy ha) hR
  exact wCov_comp_monotoneOn_nonneg hQ hQ0 hmono Z hZ

/-- **Rises iff under a contest.** With positive mean fitness, the costly trait rises iff
`c · Var(z) < Cov_G(share, Z)`; the right-hand side is non-negative when the trait is
non-negative, `R ≥ 0`, `a ≥ 0` and some group has positive weighted `Z ^ a`. -/
theorem contest_rises_iff {s : Finset ι} {G : Finset γ} {grp : ι → γ}
    (hgrp : ∀ i ∈ s, grp i ∈ G) {q : ι → ℝ} (hq : ∑ i ∈ s, q i = 1)
    (hq0 : ∀ i ∈ s, 0 ≤ q i) (z : ι → ℝ) (w₀ c R a : ℝ)
    (hw : 0 < wMean s q (groupBenefitFitness grp z w₀ c
      (contestShare G (groupWeight s q grp) R a (groupMean s q grp z)))) :
    0 < traitChange s q (groupBenefitFitness grp z w₀ c
        (contestShare G (groupWeight s q grp) R a (groupMean s q grp z))) z z ↔
      c * wVar s q z < wCov G (groupWeight s q grp)
        (contestShare G (groupWeight s q grp) R a (groupMean s q grp z))
        (groupMean s q grp z) :=
  group_benefit_rises_iff hgrp hq hq0 z w₀ c _ hw

end Contest

end

end Unification.Anthro.SocialStructure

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
