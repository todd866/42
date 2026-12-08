/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-!
# One decision rule at two resolutions of the record

A finite set of states `Ω`, weights `μ : Ω → ℝ`, a finite nonempty action set `A` and a
loss `L : Ω → A → ℝ`. A *record* is a map `r : Ω → R`; the decision maker sees only
`r ω` and picks, cell by cell, an action minimising the weighted loss in that cell.
A coarser record is `g ∘ r` for some `g : R → R'`.

* `bayesRisk` (DEFINITION): the minimum weighted loss attainable from a record,
  `∑ ρ, min_a ∑_{ω : r ω = ρ} μ ω * L ω a`.
* `bayesRisk_le_coarsen` (PROVED; the easy deterministic case of the setting of
  D. Blackwell (1953), *Equivalent comparisons of experiments*, Ann. Math. Statist.
  **24**, 265–272 [verify]: no stochastic garbling and no converse, so not Blackwell's
  equivalence theorem):
  the finer record never does worse, `bayesRisk r ≤ bayesRisk (g ∘ r)`. No sign condition
  on `μ` or `L` is needed.
* `cellMin_coarsen` (PROVED): the coarse cell's minimum is
  `min_a ∑_{ρ ↦ ρ'} cellCost a ρ`, the minimum over actions of the summed fine-cell costs.
* `coarsen_gap_eq` (PROVED): the risk gap is the sum over coarse cells `ρ'` of
  `mergeGap ρ' = cellMin (g ∘ r) ρ' - ∑_{ρ ↦ ρ'} cellMin r ρ`, which by `cellMin_coarsen`
  is a minimum of sums minus a sum of minima.
* `bayesRisk_lt_coarsen_iff` (PROVED): the gap is strictly positive iff some coarse cell
  contains no action that is optimal in every fine cell it merges. Otherwise the coarse
  and fine rules attain the same risk.

"Resolution" here means the fineness of the record a decision is made from. It is not the
character/trajectory distinction of `Signalling.ByResolution.Resolution`. For squared
error and group-level verdicts the analogous monotonicity is
`Unification.Anthro.Swarm.Readout.refinement_lowers_withinVar`; this module states it for
an arbitrary finite loss and gives the exact strictness condition.

THESIS (not a theorem here): fast and slow judgement are the same weighted-loss
minimiser run on records of different resolution. The theorems say what the formal
version delivers: both rules optimise one weighted loss; the coarse rule loses
exactly the per-cell gaps of `coarsen_gap_eq`; and it loses nothing at all when one
action serves every distinction the finer record draws inside each coarse cell.
-/

namespace Unification.Anthro.Decisions.TwoResolutions

open Finset
open scoped BigOperators

set_option linter.unusedSectionVars false

variable {Ω A R R' : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype A] [Nonempty A]
  [Fintype R] [DecidableEq R] [Fintype R'] [DecidableEq R']

/-- DEFINITION. Weighted loss of action `a` on the cell `r⁻¹ ρ`. -/
def cellCost (μ : Ω → ℝ) (L : Ω → A → ℝ) (r : Ω → R) (a : A) (ρ : R) : ℝ :=
  ∑ ω ∈ univ.filter (fun ω => r ω = ρ), μ ω * L ω a

/-- DEFINITION. Minimum weighted loss on a cell. -/
noncomputable def cellMin (μ : Ω → ℝ) (L : Ω → A → ℝ) (r : Ω → R) (ρ : R) : ℝ :=
  univ.inf' univ_nonempty (fun a => cellCost μ L r a ρ)

/-- DEFINITION. Bayes risk attainable from record `r`. -/
noncomputable def bayesRisk (μ : Ω → ℝ) (L : Ω → A → ℝ) (r : Ω → R) : ℝ :=
  ∑ ρ : R, cellMin μ L r ρ

/-- The coarse cell's cost splits over the fine cells it merges. -/
lemma cellCost_coarsen (μ : Ω → ℝ) (L : Ω → A → ℝ) (r : Ω → R) (g : R → R') (a : A)
    (ρ' : R') :
    cellCost μ L (g ∘ r) a ρ' =
      ∑ ρ ∈ univ.filter (fun ρ => g ρ = ρ'), cellCost μ L r a ρ := by
  unfold cellCost
  rw [← Finset.sum_biUnion]
  · congr 1
    ext ω
    simp
  · intro x _ y _ hxy
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro ω hx hy
    simp only [mem_filter, mem_univ, true_and] at hx hy
    exact hxy (hx.symm.trans hy)

/-- PROVED. The coarse cell's minimum is the minimum over actions of the summed costs of
the fine cells it merges. -/
theorem cellMin_coarsen (μ : Ω → ℝ) (L : Ω → A → ℝ) (r : Ω → R) (g : R → R') (ρ' : R') :
    cellMin μ L (g ∘ r) ρ' =
      univ.inf' univ_nonempty
        (fun a => ∑ ρ ∈ univ.filter (fun ρ => g ρ = ρ'), cellCost μ L r a ρ) := by
  unfold cellMin
  simp_rw [cellCost_coarsen]

lemma bayesRisk_fiberwise (μ : Ω → ℝ) (L : Ω → A → ℝ) (r : Ω → R) (g : R → R') :
    bayesRisk μ L r =
      ∑ ρ' : R', ∑ ρ ∈ univ.filter (fun ρ => g ρ = ρ'), cellMin μ L r ρ := by
  unfold bayesRisk
  exact (Finset.sum_fiberwise univ g (cellMin μ L r)).symm

/-- DEFINITION. The loss from merging the fine cells of coarse cell `ρ'`. -/
noncomputable def mergeGap (μ : Ω → ℝ) (L : Ω → A → ℝ) (r : Ω → R) (g : R → R')
    (ρ' : R') : ℝ :=
  cellMin μ L (g ∘ r) ρ' - ∑ ρ ∈ univ.filter (fun ρ => g ρ = ρ'), cellMin μ L r ρ

/-- PROVED. The coarsening gap is the sum of the per-cell merge gaps. -/
theorem coarsen_gap_eq (μ : Ω → ℝ) (L : Ω → A → ℝ) (r : Ω → R) (g : R → R') :
    bayesRisk μ L (g ∘ r) - bayesRisk μ L r = ∑ ρ' : R', mergeGap μ L r g ρ' := by
  rw [bayesRisk_fiberwise μ L r g]
  unfold mergeGap bayesRisk
  rw [Finset.sum_sub_distrib]

lemma mergeGap_nonneg (μ : Ω → ℝ) (L : Ω → A → ℝ) (r : Ω → R) (g : R → R') (ρ' : R') :
    0 ≤ mergeGap μ L r g ρ' := by
  unfold mergeGap cellMin
  rw [sub_nonneg, Finset.le_inf'_iff]
  intro a _
  rw [cellCost_coarsen]
  exact sum_le_sum fun ρ _ => Finset.inf'_le _ (mem_univ a)

/-- PROVED (the easy deterministic case of the setting of Blackwell 1953; no stochastic
garbling, no converse). For one weighted loss, a finer record never has higher Bayes risk
than a deterministic coarsening of it. -/
theorem bayesRisk_le_coarsen (μ : Ω → ℝ) (L : Ω → A → ℝ) (r : Ω → R) (g : R → R') :
    bayesRisk μ L r ≤ bayesRisk μ L (g ∘ r) := by
  have h := coarsen_gap_eq μ L r g
  have : 0 ≤ ∑ ρ' : R', mergeGap μ L r g ρ' :=
    sum_nonneg fun ρ' _ => mergeGap_nonneg μ L r g ρ'
  linarith

/-- A merge gap is zero iff one action is optimal in every fine cell of that coarse cell. -/
lemma mergeGap_eq_zero_iff (μ : Ω → ℝ) (L : Ω → A → ℝ) (r : Ω → R) (g : R → R') (ρ' : R') :
    mergeGap μ L r g ρ' = 0 ↔
      ∃ a : A, ∀ ρ, g ρ = ρ' → cellCost μ L r a ρ = cellMin μ L r ρ := by
  constructor
  · intro h0
    obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_inf' (univ_nonempty (α := A))
      (fun a => cellCost μ L (g ∘ r) a ρ')
    refine ⟨a, ?_⟩
    have hsum : ∑ ρ ∈ univ.filter (fun ρ => g ρ = ρ'),
        (cellCost μ L r a ρ - cellMin μ L r ρ) = 0 := by
      rw [sum_sub_distrib, ← cellCost_coarsen]
      unfold mergeGap cellMin at h0
      unfold cellMin
      rw [← ha]; linarith
    have hnn : ∀ ρ ∈ univ.filter (fun ρ => g ρ = ρ'),
        0 ≤ cellCost μ L r a ρ - cellMin μ L r ρ :=
      fun ρ _ => sub_nonneg.mpr (Finset.inf'_le _ (mem_univ a))
    intro ρ hρ
    have := (sum_eq_zero_iff_of_nonneg hnn).mp hsum ρ (by simp [hρ])
    linarith
  · rintro ⟨a, ha⟩
    apply le_antisymm _ (mergeGap_nonneg μ L r g ρ')
    unfold mergeGap
    rw [sub_nonpos]
    calc cellMin μ L (g ∘ r) ρ' ≤ cellCost μ L (g ∘ r) a ρ' :=
          Finset.inf'_le _ (mem_univ a)
      _ = ∑ ρ ∈ univ.filter (fun ρ => g ρ = ρ'), cellCost μ L r a ρ := cellCost_coarsen ..
      _ = ∑ ρ ∈ univ.filter (fun ρ => g ρ = ρ'), cellMin μ L r ρ :=
          sum_congr rfl fun ρ hρ => ha ρ (by simpa using hρ)

/-- PROVED. The coarse record does strictly worse iff in some coarse cell no single
action is optimal in every fine cell that the coarse cell merges. -/
theorem bayesRisk_lt_coarsen_iff (μ : Ω → ℝ) (L : Ω → A → ℝ) (r : Ω → R) (g : R → R') :
    bayesRisk μ L r < bayesRisk μ L (g ∘ r) ↔
      ∃ ρ' : R', ∀ a : A, ∃ ρ, g ρ = ρ' ∧ cellMin μ L r ρ < cellCost μ L r a ρ := by
  have hgap := coarsen_gap_eq μ L r g
  have hnn := fun ρ' => mergeGap_nonneg μ L r g ρ'
  constructor
  · intro hlt
    have hpos : 0 < ∑ ρ' : R', mergeGap μ L r g ρ' := by linarith
    obtain ⟨ρ', -, hρ'⟩ := Finset.exists_lt_of_sum_lt (s := univ) (f := fun _ => (0 : ℝ))
      (by simpa using hpos)
    refine ⟨ρ', fun a => ?_⟩
    by_contra hcon
    push Not at hcon
    have hz : mergeGap μ L r g ρ' = 0 :=
      (mergeGap_eq_zero_iff μ L r g ρ').mpr ⟨a, fun ρ hρ =>
        le_antisymm (hcon ρ hρ) (Finset.inf'_le _ (mem_univ a))⟩
    linarith
  · rintro ⟨ρ', hρ'⟩
    have hne : mergeGap μ L r g ρ' ≠ 0 := by
      intro hz
      obtain ⟨a, ha⟩ := (mergeGap_eq_zero_iff μ L r g ρ').mp hz
      obtain ⟨ρ, hρ, hlt⟩ := hρ' a
      rw [ha ρ hρ] at hlt
      exact lt_irrefl _ hlt
    have hpos : 0 < mergeGap μ L r g ρ' := lt_of_le_of_ne (hnn ρ') (Ne.symm hne)
    have : mergeGap μ L r g ρ' ≤ ∑ ρ' : R', mergeGap μ L r g ρ' :=
      single_le_sum (fun x _ => hnn x) (mem_univ ρ')
    linarith

end Unification.Anthro.Decisions.TwoResolutions
