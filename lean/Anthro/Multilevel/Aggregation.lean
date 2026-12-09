/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Anthro.Multilevel.BachelorThreat
import Anthro.SocialStructure.FissionFusion

/-!
# Aggregation under predation and cold or seasonal scarcity

The hypothesis (sources in `docs/MULTILEVEL.md`): bands form because large aggregations dilute
predation risk and, in cold or highly seasonal habitats, let individuals conserve heat; the
price is foraging competition. Every actor is an individual person; a band is a set of individuals.
Whether its premises hold for any human society is THESIS.
price is foraging competition. Every actor is an individual; a band is a set of individuals.

## Model (DEFINITION, a stated model)

An individual in a band of `k` pays predation risk `P / k` (dilution), heat loss `σ h / k`
(huddling; `σ ≥ 0` is the severity of the cold season), and foraging cost `(c₀ + σ m) k`
(scramble competition, which seasonal scarcity can raise by `σ m`). The size-dependent cost is
`BachelorThreat.dilutionCost (P + σ h) (c₀ + σ m) k`.

* `optimal_size_bracket` (PROVED, reusing `BachelorThreat.isOptimal_iff`): `k ≥ 1` is optimal
  iff `(c₀ + σm)(k-1)k ≤ P + σh ≤ (c₀ + σm) k (k+1)`, and `optSize` attains it.
* `ratio_mono_iff` (PROVED): for `σ < σ'`, the benefit-to-cost ratio is weakly higher at `σ'`
  iff `P m ≤ h c₀`: cold must raise the benefit of huddling at least as fast, relative to
  baseline, as scarcity raises foraging cost.
* `optimum_rises_with_seasonality` (PROVED): if `P m ≤ h c₀` (in particular if scarcity does not
  raise foraging cost, `m = 0`), the optimal band size rises weakly with `σ`.
  `optimum_falls_with_seasonality` (PROVED): if `h c₀ ≤ P m` it falls weakly. "Rises with
  seasonality" is therefore conditional, not general.

## Aggregation and tiers (uses `Anthro.SocialStructure.FissionFusion`)

* `optimum_needs_tiers` (PROVED): if the aggregation optimum `N` exceeds the largest group in
  which every member can keep a relationship with every other within the social-time budget
  (`maxGroupSize T τ`), then no single cohesive group of `N` is sustainable, and the `N`
  individuals can be divided into `m` sustainable units iff `N ≤ m · maxGroupSize T τ`. A band
  at the predation-and-cold optimum must then be organised in units: a multilevel society.
-/

namespace Anthro.Multilevel.Aggregation

noncomputable section

open Anthro.Multilevel.BachelorThreat

/-- DEFINITION. The size-dependent cost of a band of `k` at season severity `σ`. -/
def bandCost (P h c₀ m σ : ℝ) (k : ℕ) : ℝ := dilutionCost (P + σ * h) (c₀ + σ * m) k

/-- PROVED. **Optimal band size.** With nonnegative benefits and positive foraging cost, `k ≥ 1`
minimises the band cost iff `(c₀ + σm)(k-1)k ≤ P + σh ≤ (c₀ + σm) k (k+1)`. -/
theorem optimal_size_bracket {P h c₀ m σ : ℝ} (hB : 0 ≤ P + σ * h) (hc : 0 < c₀ + σ * m)
    {k : ℕ} (hk : 1 ≤ k) :
    IsOptimal (P + σ * h) (c₀ + σ * m) k ↔
      (c₀ + σ * m) * ((k : ℝ) - 1) * k ≤ P + σ * h ∧
        P + σ * h ≤ (c₀ + σ * m) * k * (k + 1) :=
  isOptimal_iff hB hc.le hk

/-- PROVED. The optimum `optSize ((P + σh)/(c₀ + σm))` is attained. -/
theorem optimal_size_attained {P h c₀ m σ : ℝ} (hB : 0 ≤ P + σ * h) (hc : 0 < c₀ + σ * m) :
    IsOptimal (P + σ * h) (c₀ + σ * m) (optSize ((P + σ * h) / (c₀ + σ * m))) :=
  optSize_isOptimal hB hc

/-- PROVED. For `σ < σ'` with positive costs, the benefit-to-cost ratio is weakly higher at
`σ'` iff `P m ≤ h c₀`. -/
theorem ratio_mono_iff {P h c₀ m σ σ' : ℝ} (hc : 0 < c₀ + σ * m) (hc' : 0 < c₀ + σ' * m)
    (hσ : σ < σ') :
    (P + σ * h) / (c₀ + σ * m) ≤ (P + σ' * h) / (c₀ + σ' * m) ↔ P * m ≤ h * c₀ := by
  rw [div_le_div_iff₀ hc hc']
  have hd : 0 < σ' - σ := sub_pos.mpr hσ
  constructor
  · intro h1
    have : (σ' - σ) * (P * m) ≤ (σ' - σ) * (h * c₀) := by nlinarith
    exact le_of_mul_le_mul_left this hd
  · intro h1
    nlinarith [mul_le_mul_of_nonneg_left h1 hd.le]

/-- PROVED. **Rises with seasonality (conditional).** If `P m ≤ h c₀`, the optimal band size is
weakly higher in a more severe season. -/
theorem optimum_rises_with_seasonality {P h c₀ m σ σ' : ℝ} (hc : 0 < c₀ + σ * m)
    (hc' : 0 < c₀ + σ' * m) (hσ : σ ≤ σ') (hcold : P * m ≤ h * c₀) :
    optSize ((P + σ * h) / (c₀ + σ * m)) ≤ optSize ((P + σ' * h) / (c₀ + σ' * m)) := by
  rcases hσ.lt_or_eq with hlt | heq
  · exact optSize_mono ((ratio_mono_iff hc hc' hlt).2 hcold)
  · subst heq; exact le_rfl

/-- PROVED. If `h c₀ ≤ P m`, scarcity dominates and the optimal band size is weakly lower in a
more severe season. -/
theorem optimum_falls_with_seasonality {P h c₀ m σ σ' : ℝ} (hc : 0 < c₀ + σ * m)
    (hc' : 0 < c₀ + σ' * m) (hσ : σ ≤ σ') (hscarce : h * c₀ ≤ P * m) :
    optSize ((P + σ' * h) / (c₀ + σ' * m)) ≤ optSize ((P + σ * h) / (c₀ + σ * m)) := by
  rcases hσ.lt_or_eq with hlt | heq
  · apply optSize_mono
    rw [div_le_div_iff₀ hc' hc]
    have hd : 0 < σ' - σ := sub_pos.mpr hlt
    nlinarith [mul_le_mul_of_nonneg_left hscarce hd.le]
  · subst heq; exact le_rfl

/-- PROVED. **The aggregation optimum can force tiers.** For a population `s` of `N`
individuals with `maxGroupSize T τ < N`, the whole population is not a sustainable cohesive
group, and it can be divided into `m ≥ 1` sustainable units iff `N ≤ m · maxGroupSize T τ`. -/
theorem optimum_needs_tiers {ι : Type*} [DecidableEq ι] {T τ : ℝ} (hT : 0 ≤ T) (hτ : 0 < τ)
    (s : Finset ι) (hcap : Unification.Anthro.SocialStructure.maxGroupSize T τ < s.card)
    {m : ℕ} (hm : 0 < m) :
    ¬ Unification.Anthro.SocialStructure.Sustainable T τ s ∧
      ((∃ f : ι → Fin m, ∀ j,
          Unification.Anthro.SocialStructure.Sustainable T τ (s.filter fun i => f i = j)) ↔
        s.card ≤ m * Unification.Anthro.SocialStructure.maxGroupSize T τ) := by
  refine ⟨fun h => ?_, Unification.Anthro.SocialStructure.fission_iff hT hτ s hm⟩
  rw [Unification.Anthro.SocialStructure.sustainable_iff_card_le hT hτ] at h
  omega

end

end Anthro.Multilevel.Aggregation
