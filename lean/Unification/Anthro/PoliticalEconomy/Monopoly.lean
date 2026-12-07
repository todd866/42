/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Unification.Anthro.PoliticalEconomy.Tiers

/-!
# Module 1: Monopoly on Violence

Enforcement can sit at the state tier or be distributed across lower tiers
(individual, unit, band, community) of a five-tier multilevel polity.

## Main results

1. **Conservation and relocation (`enforcement_conservation`,
   `embodied_violence_revealed`, `population_relocation_bound`):**
   If each individual's enforcement demand `d i` must still be met when state-tier
   enforcement is removed (`e' i .state = 0`), lower-tier enforcement rises by at
   least the removed state enforcement `e i .state`. Removing state enforcement
   relocates enforcement to lower tiers; it does not eliminate it.
2. **Exact violence change (`total_violence_change_exact`, `violence_rises_iff`,
   `violence_falls_iff`, `population_violence_change_exact`):**
   Under relocation with lower-tier share weights `w` summing to `1` and escalation
   multiplier `κ ≥ 1`, individual realized violence changes by exactly
   `e i .state * (κ * lowerViolenceRate v w - v .state)`.
   - Realized violence strictly **rises** iff `v .state < κ * lowerViolenceRate v w`
     (a violence-saving state monopoly).
   - Realized violence strictly **falls** iff `κ * lowerViolenceRate v w < v .state`
     (a predatory or extractive state whose violence per unit enforcement exceeds
     decentralized enforcement).
3. **Multilevel cell aggregation (`multilevel_violence_tier_decomposition`):**
   Total violence across individuals equals the sum of cell totals at every tier
   of `Polity s`.

## Verified references and epistemic status

* Max Weber (1919), *Politik als Beruf* (*Politics as a Vocation*): definition of the
  state by its claim to the monopoly of legitimate physical force.
* Norbert Elias (1939), *Über den Prozess der Zivilisation* (*The Civilizing Process*):
  pacification via state monopolization of violence.

**CONJECTURE (`weberEliasConjecture`):** Identifying historical state pacification
(Elias) or predatory state collapse with the sign of `κ * lowerViolenceRate v w - v .state`
is an empirical parameterisation, not a theorem of this module.
-/

namespace Unification.Anthro.PoliticalEconomy.Monopoly

noncomputable section

open Finset BigOperators

section Definitions

variable {ι : Type*}

/-- Sum of enforcement capacity held at the four sub-state tiers for individual `i`. -/
def lowerEnforcement (e : ι → Tier → ℝ) (i : ι) : ℝ :=
  e i .individual + e i .unit + e i .band + e i .community

/-- Total enforcement capacity across all five tiers for individual `i`. -/
def totalEnforcement (e : ι → Tier → ℝ) (i : ι) : ℝ :=
  ∑ t : Tier, e i t

/-- Realized violence incurred by individual `i` under per-tier violence rates `v`. -/
def realizedViolence (v : Tier → ℝ) (e : ι → Tier → ℝ) (i : ι) : ℝ :=
  ∑ t : Tier, v t * e i t

/-- Weighted average violence rate of the four lower tiers under allocation weights `w`. -/
def lowerViolenceRate (v : Tier → ℝ) (w : Tier → ℝ) : ℝ :=
  w .individual * v .individual + w .unit * v .unit +
    w .band * v .band + w .community * v .community

/-- Sum of lower-tier relocation weights. -/
def lowerWeightSum (w : Tier → ℝ) : ℝ :=
  w .individual + w .unit + w .band + w .community

/-- Enforcement allocation obtained by removing state-tier enforcement and relocating
`κ * e i .state` across lower tiers according to weights `w`. -/
def relocatedAlloc (e : ι → Tier → ℝ) (w : Tier → ℝ) (κ : ℝ) (i : ι) : Tier → ℝ
  | .state => 0
  | t => e i t + κ * e i .state * w t

/-- Epistemic tag for empirical identification with Weber (1919) and Elias (1939). -/
def weberEliasConjecture : ClaimStatus := .conjecture

end Definitions

section Conservation

variable {ι : Type*}

private theorem sum_tier_eq (f : Tier → ℝ) :
    (∑ t : Tier, f t) =
      f .individual + f .unit + f .band + f .community + f .state := by
  change ({Tier.individual, Tier.unit, Tier.band, Tier.community, Tier.state} : Finset Tier).sum f = _
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    reduceCtorEq, or_self, not_false_eq_true]
  ring

/-- Total enforcement splits cleanly into lower-tier enforcement plus state enforcement. -/
theorem totalEnforcement_eq_lower_add_state (e : ι → Tier → ℝ) (i : ι) :
    totalEnforcement e i = lowerEnforcement e i + e i .state := by
  unfold totalEnforcement lowerEnforcement
  exact sum_tier_eq (e i)

/-- **Conservation / relocation theorem:**
If individual `i` originally meets enforcement demand `d i` without excess
(`totalEnforcement e i = d i`), and after removing state enforcement (`e' i .state = 0`)
demand is still covered (`d i ≤ totalEnforcement e' i`), then lower-tier enforcement must
increase by at least the removed state capacity `e i .state`. -/
theorem enforcement_conservation {e e' : ι → Tier → ℝ} {d : ι → ℝ} {i : ι}
    (htight : totalEnforcement e i = d i)
    (hcover : d i ≤ totalEnforcement e' i)
    (hnostate : e' i .state = 0) :
    lowerEnforcement e i + e i .state ≤ lowerEnforcement e' i := by
  rw [totalEnforcement_eq_lower_add_state] at htight hcover
  rw [hnostate, add_zero] at hcover
  linarith

/-- Strict relocation: whenever positive state enforcement is removed while maintaining
demand coverage, lower-tier enforcement strictly rises. -/
theorem enforcement_strict_relocation {e e' : ι → Tier → ℝ} {d : ι → ℝ} {i : ι}
    (htight : totalEnforcement e i = d i)
    (hcover : d i ≤ totalEnforcement e' i)
    (hnostate : e' i .state = 0)
    (hpos : 0 < e i .state) :
    lowerEnforcement e i < lowerEnforcement e' i := by
  linarith [enforcement_conservation htight hcover hnostate]

/-- **Embodied violence revealed:**
When the state withdraws (`e' i .state = 0`) while order is preserved at exact demand
(`totalEnforcement e' i = d i = totalEnforcement e i`), the observable surge in lower-tier
enforcement equals the previously latent enforcement embodied in the state. -/
theorem embodied_violence_revealed {e e' : ι → Tier → ℝ} {d : ι → ℝ} {i : ι}
    (htight : totalEnforcement e i = d i)
    (htight' : totalEnforcement e' i = d i)
    (hnostate : e' i .state = 0) :
    lowerEnforcement e' i - lowerEnforcement e i = e i .state := by
  rw [totalEnforcement_eq_lower_add_state] at htight htight'
  rw [hnostate, add_zero] at htight'
  linarith

/-- Aggregate population relocation: summing across all individuals `i ∈ s`, removing
state enforcement raises total lower-tier enforcement by at least total removed state
enforcement. -/
theorem population_relocation_bound (s : Finset ι) {e e' : ι → Tier → ℝ} {d : ι → ℝ}
    (htight : ∀ i ∈ s, totalEnforcement e i = d i)
    (hcover : ∀ i ∈ s, d i ≤ totalEnforcement e' i)
    (hnostate : ∀ i ∈ s, e' i .state = 0) :
    (∑ i ∈ s, lowerEnforcement e i) + (∑ i ∈ s, e i .state) ≤
      ∑ i ∈ s, lowerEnforcement e' i := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i hi =>
    enforcement_conservation (htight i hi) (hcover i hi) (hnostate i hi)

end Conservation

section RelocationViolence

variable {ι : Type*}

/-- Under normalized lower-tier weights (`lowerWeightSum w = 1`) and escalation factor
`κ ≥ 1`, the relocated allocation removes state enforcement and still covers demand `d i`. -/
theorem relocated_meets_demand {e : ι → Tier → ℝ} {w : Tier → ℝ} {κ : ℝ} {d : ι → ℝ} {i : ι}
    (hw : lowerWeightSum w = 1) (hκ : 1 ≤ κ) (hstate : 0 ≤ e i .state)
    (hcover : d i ≤ totalEnforcement e i) :
    relocatedAlloc e w κ i .state = 0 ∧
      d i ≤ totalEnforcement (relocatedAlloc e w κ) i := by
  refine ⟨rfl, ?_⟩
  rw [totalEnforcement_eq_lower_add_state]
  have hlow : lowerEnforcement (relocatedAlloc e w κ) i =
      lowerEnforcement e i + κ * e i .state * lowerWeightSum w := by
    unfold lowerEnforcement relocatedAlloc lowerWeightSum
    ring
  rw [hlow, hw, mul_one]
  change d i ≤ lowerEnforcement e i + κ * e i .state + 0
  rw [totalEnforcement_eq_lower_add_state] at hcover
  nlinarith

/-- **Exact violence change under state-monopoly removal:**
Relocating state enforcement `e i .state` to lower tiers with weights `w` and escalation
factor `κ` changes individual realized violence by
`e i .state * (κ * lowerViolenceRate v w - v .state)`. -/
theorem total_violence_change_exact (v : Tier → ℝ) (e : ι → Tier → ℝ)
    (w : Tier → ℝ) (κ : ℝ) (i : ι) :
    realizedViolence v (relocatedAlloc e w κ) i - realizedViolence v e i =
      e i .state * (κ * lowerViolenceRate v w - v .state) := by
  unfold realizedViolence lowerViolenceRate
  rw [sum_tier_eq, sum_tier_eq]
  simp only [relocatedAlloc, mul_zero, add_zero]
  ring

/-- **Condition under which total violence rises:**
For positive removed state enforcement `e i .state > 0`, removing state enforcement
strictly increases realized violence if and only if the state's violence rate per unit
enforcement is strictly lower than the escalated lower-tier violence rate. -/
theorem violence_rises_iff {v : Tier → ℝ} {e : ι → Tier → ℝ} {w : Tier → ℝ} {κ : ℝ} {i : ι}
    (hpos : 0 < e i .state) :
    realizedViolence v e i < realizedViolence v (relocatedAlloc e w κ) i ↔
      v .state < κ * lowerViolenceRate v w := by
  rw [← sub_pos, total_violence_change_exact, mul_pos_iff_of_pos_left hpos, sub_pos]

/-- **Condition under which total violence falls:**
For positive removed state enforcement `e i .state > 0`, removing state enforcement
strictly decreases realized violence if and only if the state's violence rate per unit
enforcement strictly exceeds the escalated lower-tier violence rate (a predatory state). -/
theorem violence_falls_iff {v : Tier → ℝ} {e : ι → Tier → ℝ} {w : Tier → ℝ} {κ : ℝ} {i : ι}
    (hpos : 0 < e i .state) :
    realizedViolence v (relocatedAlloc e w κ) i < realizedViolence v e i ↔
      κ * lowerViolenceRate v w < v .state := by
  rw [← sub_pos]
  have hneg : realizedViolence v e i - realizedViolence v (relocatedAlloc e w κ) i =
      e i .state * (v .state - κ * lowerViolenceRate v w) := by
    linarith [total_violence_change_exact v e w κ i]
  rw [hneg, mul_pos_iff_of_pos_left hpos, sub_pos]

/-- At the exact parity boundary `v .state = κ * lowerViolenceRate v w`, realized violence
is invariant to removing state enforcement. -/
theorem violence_invariant_at_boundary {v : Tier → ℝ} {e : ι → Tier → ℝ} {w : Tier → ℝ}
    {κ : ℝ} {i : ι} (hpar : v .state = κ * lowerViolenceRate v w) :
    realizedViolence v (relocatedAlloc e w κ) i = realizedViolence v e i := by
  have h := total_violence_change_exact v e w κ i
  rw [hpar, sub_self, mul_zero] at h
  linarith

/-- Aggregate population violence change across all individuals `i ∈ s`. -/
theorem population_violence_change_exact (s : Finset ι) (v : Tier → ℝ) (e : ι → Tier → ℝ)
    (w : Tier → ℝ) (κ : ℝ) :
    (∑ i ∈ s, realizedViolence v (relocatedAlloc e w κ) i) -
        (∑ i ∈ s, realizedViolence v e i) =
      (∑ i ∈ s, e i .state) * (κ * lowerViolenceRate v w - v .state) := by
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => total_violence_change_exact v e w κ i

/-- Exact multilevel cell decomposition: total population violence equals the sum of
cell totals at any tier `t` of a five-tier `Polity s`. -/
theorem multilevel_violence_tier_decomposition [DecidableEq ι] {s : Finset ι}
    (M : Polity s) (t : Tier) (v : Tier → ℝ) (e : ι → Tier → ℝ) :
    ∑ i ∈ s, realizedViolence v e i =
      ∑ c ∈ (M.tierPartition t).parts, ∑ i ∈ c, realizedViolence v e i :=
  M.sum_eq_sum_tier_parts t (realizedViolence v e)

end RelocationViolence

end

end Unification.Anthro.PoliticalEconomy.Monopoly
