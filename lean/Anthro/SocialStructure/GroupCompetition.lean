/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Unification.Anthro.Price

/-!
# Multilevel selection with between-group competition

Individuals carry a cooperative trait `z i`. Cooperation costs its bearer `c · z i`. Groups
compete: an individual's fitness also rises or falls by `β` times how far its group's mean
trait sits above or below the population mean trait,

`w i = w₀ - c · z i + β · (Z_{grp i} - z̄)`  (`competitionFitness`, DEFINITION).

The competition term is zero-sum across the population: what one group gains another
loses. This is the difference from a public-goods model, where the group benefit adds to
mean fitness. `β` is the strength of between-group competition: the slope of an
individual's fitness on its group's mean trait. Group-mean fitness then has slope `β - c` on
group-mean trait, since the individual cost also enters. Individuals are the bearers of
fitness; a group is a cell of the partition `grp`, not an agent. The linear zero-sum term is
our model of competition; contest functions with other shapes are not covered.

The exact two-level Price identity is upstream
(`Unification.Anthro.Price.multilevel_price_expanded`; Price 1972, *Extension of covariance
selection mathematics*, Annals of Human Genetics **35**(4), 485–490) and is used here as a
BRIDGE result. The linear public-goods fitness model (`linear_public_goods_price`,
`costly_trait_rises_iff`) is a separate upstream BRIDGE result, not Price's paper. Group
competition as a route to costly cooperation in humans is argued by S. Bowles (2006),
*Group Competition, Reproductive Leveling, and the Evolution of Human Altruism*, Science
**314**(5805), 1569–1572, doi `10.1126/science.1134829`; nothing here reproduces his
estimates.

## Main results

1. **Competition is zero-sum** (`wMean_groupMean_comp`, `competition_zero_sum`,
   `competition_mean_fitness`): the competition term averages to zero, so mean fitness is
   `w₀ - c · z̄` whatever `β` is.
2. **Within every group the trait declines** (`within_group_change_eq`,
   `within_group_decline`, `within_group_strict_decline`): with faithful transmission the
   within-group change `W_g · ΔZ_g` equals `-c · Var_g(z)`, so it is `≤ 0` for `c ≥ 0` and
   `< 0` when `c > 0` and the group varies. When the group's mean fitness `W_g` is positive,
   the fitness-weighted mean trait of the group's offspring is strictly below the group's
   mean trait (`within_group_mean_declines`).
3. **Price decomposition under competition** (`competition_price`):
   `w̄ · Δz̄ = β · Var_G(Z) - c · Var(z)`. This is upstream `linear_public_goods_price` with
   the intercept shifted to `w₀ - β · z̄`; the new content of this module is the zero-sum
   structure (item 1) and the within-group and necessity statements.
4. **Rises overall iff** (`cooperation_rises_iff`,
   `cooperation_rises_iff_between_exceeds_within`): with `w̄ > 0`, the trait rises overall
   if and only if `c · Var(z) < β · Var_G(Z)`, equivalently
   `c · E_G[Var_g(z)] < (β - c) · Var_G(Z)`: the between-group variance times the net
   strength of group competition exceeds the expected within-group cost.
5. **Necessity** (`rise_requires_competition_and_between_variance`): if the cost is positive
   and groups vary internally, a rise needs `β > c` and `Var_G(Z) > 0`.
-/

namespace Unification.Anthro.SocialStructure

noncomputable section

open Finset Unification.Anthro.Price

variable {ι γ : Type*} [DecidableEq γ]

/-- Fitness under linear zero-sum between-group competition:
`w i = w₀ - c · z i + β · (Z_{grp i} - z̄)`. DEFINITION. -/
def competitionFitness (s : Finset ι) (q : ι → ℝ) (grp : ι → γ) (z : ι → ℝ)
    (w₀ β c : ℝ) (i : ι) : ℝ :=
  w₀ - c * z i + β * (groupMean s q grp z (grp i) - wMean s q z)

/-- The population average of each individual's group mean is the population mean. -/
theorem wMean_groupMean_comp {s : Finset ι} {G : Finset γ} {grp : ι → γ}
    (hgrp : ∀ i ∈ s, grp i ∈ G) {q : ι → ℝ} (hq0 : ∀ i ∈ s, 0 ≤ q i) (f : ι → ℝ) :
    wMean s q (fun i => groupMean s q grp f (grp i)) = wMean s q f := by
  rw [← wMean_groupMean hgrp hq0 f]
  unfold wMean
  rw [← sum_groupFiber_eq hgrp]
  refine sum_congr rfl fun g _ => ?_
  have : ∀ i ∈ groupFiber s grp g, q i * groupMean s q grp f (grp i) =
      q i * groupMean s q grp f g := fun i hi => by rw [(mem_filter.mp hi).2]
  rw [sum_congr rfl this, ← sum_mul]
  rfl

/-- The competition term is zero-sum: it averages to zero over the population. -/
theorem competition_zero_sum {s : Finset ι} {G : Finset γ} {grp : ι → γ}
    (hgrp : ∀ i ∈ s, grp i ∈ G) {q : ι → ℝ} (hq : ∑ i ∈ s, q i = 1)
    (hq0 : ∀ i ∈ s, 0 ≤ q i) (z : ι → ℝ) (β : ℝ) :
    wMean s q (fun i => β * (groupMean s q grp z (grp i) - wMean s q z)) = 0 := by
  rw [wMean_const_mul, wMean_sub, wMean_groupMean_comp hgrp hq0, wMean_const hq, sub_self,
    mul_zero]

/-- Mean fitness under competition is `w₀ - c · z̄`, independent of `β`. -/
theorem competition_mean_fitness {s : Finset ι} {G : Finset γ} {grp : ι → γ}
    (hgrp : ∀ i ∈ s, grp i ∈ G) {q : ι → ℝ} (hq : ∑ i ∈ s, q i = 1)
    (hq0 : ∀ i ∈ s, 0 ≤ q i) (z : ι → ℝ) (w₀ β c : ℝ) :
    wMean s q (competitionFitness s q grp z w₀ β c) = w₀ - c * wMean s q z := by
  unfold competitionFitness
  rw [wMean_add, wMean_sub, wMean_const hq, wMean_const_mul,
    competition_zero_sum hgrp hq hq0 z β, add_zero]

/-- Within a group of positive weight, the within-group change `W_g · ΔZ_g` under faithful
transmission equals `-c · Var_g(z)`. -/
theorem within_group_change_eq {s : Finset ι} {grp : ι → γ} {q : ι → ℝ}
    (z : ι → ℝ) (w₀ β c : ℝ) {g : γ} (hQ : groupWeight s q grp g ≠ 0) :
    withinGroupWeightedChange s q (competitionFitness s q grp z w₀ β c) z z grp g =
      -c * withinGroupCov s q grp z z g := by
  have hq_g : ∑ i ∈ groupFiber s grp g, condWeight s q grp g i = 1 := condWeight_sum grp hQ
  rw [withinGroupWeightedChange_eq grp hQ, transmissionTerm_faithful, add_zero]
  set K := w₀ + β * (groupMean s q grp z g - wMean s q z)
  have hw : withinGroupCov s q grp (competitionFitness s q grp z w₀ β c) z g =
      wCov (groupFiber s grp g) (condWeight s q grp g) (fun i => K - c * z i) z := by
    have hpt : ∀ i ∈ groupFiber s grp g,
        competitionFitness s q grp z w₀ β c i = K - c * z i := by
      intro i hi
      unfold competitionFitness
      rw [(mem_filter.mp hi).2]
      ring
    have hm : wMean (groupFiber s grp g) (condWeight s q grp g)
        (competitionFitness s q grp z w₀ β c) =
        wMean (groupFiber s grp g) (condWeight s q grp g) (fun i => K - c * z i) := by
      unfold wMean; exact sum_congr rfl fun i hi => by rw [hpt i hi]
    unfold withinGroupCov wCov
    rw [hm]
    exact sum_congr rfl fun i hi => by rw [hpt i hi]
  rw [hw, wCov_sub_left hq_g, wCov_const_left hq_g, zero_sub, wCov_const_mul_left hq_g]
  unfold withinGroupCov
  ring

/-- With `c ≥ 0`, the trait weakly declines within every group of positive weight. -/
theorem within_group_decline {s : Finset ι} {grp : ι → γ} {q : ι → ℝ}
    (hq0 : ∀ i ∈ s, 0 ≤ q i) (z : ι → ℝ) (w₀ β : ℝ) {c : ℝ} (hc : 0 ≤ c) {g : γ}
    (hQ : groupWeight s q grp g ≠ 0) :
    withinGroupWeightedChange s q (competitionFitness s q grp z w₀ β c) z z grp g ≤ 0 := by
  rw [within_group_change_eq z w₀ β c hQ]
  have hv : 0 ≤ withinGroupCov s q grp z z g :=
    wVar_nonneg (fun i hi => condWeight_nonneg hq0 grp g hi) z
  nlinarith

/-- With `c > 0`, the trait strictly declines within every group of positive weight whose
members differ in the trait. -/
theorem within_group_strict_decline {s : Finset ι} {grp : ι → γ} {q : ι → ℝ}
    (z : ι → ℝ) (w₀ β : ℝ) {c : ℝ} (hc : 0 < c) {g : γ}
    (hQ : groupWeight s q grp g ≠ 0) (hvar : 0 < withinGroupCov s q grp z z g) :
    withinGroupWeightedChange s q (competitionFitness s q grp z w₀ β c) z z grp g < 0 := by
  rw [within_group_change_eq z w₀ β c hQ]
  nlinarith

/-- With `c > 0`, a group of positive weight whose members differ in the trait and whose mean
fitness `W_g` is positive: the fitness-weighted mean trait of the group's offspring,
`E_g[w · z] / W_g`, is strictly below the group's mean trait `Z_g`. -/
theorem within_group_mean_declines {s : Finset ι} {grp : ι → γ} {q : ι → ℝ}
    (z : ι → ℝ) (w₀ β : ℝ) {c : ℝ} (hc : 0 < c) {g : γ}
    (hQ : groupWeight s q grp g ≠ 0) (hvar : 0 < withinGroupCov s q grp z z g)
    (hW : 0 < groupMean s q grp (competitionFitness s q grp z w₀ β c) g) :
    wMean (groupFiber s grp g) (condWeight s q grp g)
        (fun i => competitionFitness s q grp z w₀ β c i * z i) /
      groupMean s q grp (competitionFitness s q grp z w₀ β c) g < groupMean s q grp z g := by
  have h := within_group_strict_decline z w₀ β hc hQ hvar
  unfold withinGroupWeightedChange at h
  rw [div_lt_iff₀ hW]
  linarith

/-- Price decomposition under between-group competition with faithful transmission:
`w̄ · Δz̄ = β · Var_G(Z) - c · Var(z)`. -/
theorem competition_price {s : Finset ι} {G : Finset γ} {grp : ι → γ}
    (hgrp : ∀ i ∈ s, grp i ∈ G) {q : ι → ℝ} (hq : ∑ i ∈ s, q i = 1)
    (hq0 : ∀ i ∈ s, 0 ≤ q i) (z : ι → ℝ) (w₀ β c : ℝ)
    (hw : wMean s q (competitionFitness s q grp z w₀ β c) ≠ 0) :
    wMean s q (competitionFitness s q grp z w₀ β c) *
        traitChange s q (competitionFitness s q grp z w₀ β c) z z =
      β * wVar G (groupWeight s q grp) (groupMean s q grp z) - c * wVar s q z :=
  linear_public_goods_price hgrp hq hq0 (w₀ - β * wMean s q z) β c z _
    (fun i _ => by unfold competitionFitness; ring) hw

/-- **Rises overall iff.** With positive mean fitness, the cooperative trait rises overall if
and only if `c · Var(z) < β · Var_G(Z)`. -/
theorem cooperation_rises_iff {s : Finset ι} {G : Finset γ} {grp : ι → γ}
    (hgrp : ∀ i ∈ s, grp i ∈ G) {q : ι → ℝ} (hq : ∑ i ∈ s, q i = 1)
    (hq0 : ∀ i ∈ s, 0 ≤ q i) (z : ι → ℝ) (w₀ β c : ℝ)
    (hw : 0 < wMean s q (competitionFitness s q grp z w₀ β c)) :
    0 < traitChange s q (competitionFitness s q grp z w₀ β c) z z ↔
      c * wVar s q z < β * wVar G (groupWeight s q grp) (groupMean s q grp z) := by
  have h := competition_price hgrp hq hq0 z w₀ β c hw.ne'
  constructor
  · intro hpos
    have := mul_pos hw hpos
    linarith
  · intro hlt
    have hmul : 0 < wMean s q (competitionFitness s q grp z w₀ β c) *
        traitChange s q (competitionFitness s q grp z w₀ β c) z z := by linarith
    exact pos_of_mul_pos_right hmul hw.le

/-- **Rises overall iff, between versus within form.** With positive mean fitness, the trait
rises overall if and only if `c · E_G[Var_g(z)] < (β - c) · Var_G(Z)`: between-group variance
times net competition strength exceeds the expected within-group cost. -/
theorem cooperation_rises_iff_between_exceeds_within {s : Finset ι} {G : Finset γ}
    {grp : ι → γ} (hgrp : ∀ i ∈ s, grp i ∈ G) {q : ι → ℝ} (hq : ∑ i ∈ s, q i = 1)
    (hq0 : ∀ i ∈ s, 0 ≤ q i) (z : ι → ℝ) (w₀ β c : ℝ)
    (hw : 0 < wMean s q (competitionFitness s q grp z w₀ β c)) :
    0 < traitChange s q (competitionFitness s q grp z w₀ β c) z z ↔
      c * wMean G (groupWeight s q grp) (fun g => withinGroupCov s q grp z z g) <
        (β - c) * wVar G (groupWeight s q grp) (groupMean s q grp z) := by
  rw [cooperation_rises_iff hgrp hq hq0 z w₀ β c hw, law_of_total_variance hgrp hq hq0 z]
  constructor <;> intro h <;> linarith

/-- **Necessity.** If cooperation is costly (`c > 0`) and groups vary internally
(`E_G[Var_g(z)] > 0`), an overall rise requires competition stronger than the cost
(`β > c`) and positive between-group variance. -/
theorem rise_requires_competition_and_between_variance {s : Finset ι} {G : Finset γ}
    {grp : ι → γ} (hgrp : ∀ i ∈ s, grp i ∈ G) {q : ι → ℝ} (hq : ∑ i ∈ s, q i = 1)
    (hq0 : ∀ i ∈ s, 0 ≤ q i) (z : ι → ℝ) (w₀ β : ℝ) {c : ℝ} (hc : 0 < c)
    (hwithin : 0 < wMean G (groupWeight s q grp) (fun g => withinGroupCov s q grp z z g))
    (hw : 0 < wMean s q (competitionFitness s q grp z w₀ β c))
    (hrise : 0 < traitChange s q (competitionFitness s q grp z w₀ β c) z z) :
    c < β ∧ 0 < wVar G (groupWeight s q grp) (groupMean s q grp z) := by
  have h := (cooperation_rises_iff_between_exceeds_within hgrp hq hq0 z w₀ β c hw).mp hrise
  have hpos : 0 < (β - c) * wVar G (groupWeight s q grp) (groupMean s q grp z) :=
    lt_trans (mul_pos hc hwithin) h
  have hVB : 0 ≤ wVar G (groupWeight s q grp) (groupMean s q grp z) :=
    wVar_nonneg (fun g _ => groupWeight_nonneg hq0 grp g) _
  rcases (pos_and_pos_or_neg_and_neg_of_mul_pos hpos) with ⟨h1, h2⟩ | ⟨_, h2⟩
  · exact ⟨by linarith, h2⟩
  · exact absurd h2 (not_lt.mpr hVB)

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
