/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Order.Filter.Extr

/-!
# The scoring gap: a payoff maximiser scored by a linear readout

An agent's state is a vector `x` of a real inner-product space `V` (any dimension;
complete, i.e. a Hilbert space, for the readout theorems, which use Riesz representation).
The agent's payoff is linear, `u x = ⟪c, x⟫`. An observer scores the agent through
a continuous linear readout `P : V →L[ℝ] W` followed by a continuous linear score
`σ : W →L[ℝ] ℝ`, so the score is `s x = σ (P x)`; by the Riesz representation it is
`⟪a, x⟫` for the vector `a = scoreVector P σ`. The feasible set is the closed unit
ball (a budget on the norm of the state).

## Main results

* `maximiser_eq` (PROVED): on the unit ball the maximiser of `⟪c, ·⟫`, `c ≠ 0`,
  exists and is unique, namely `‖c‖⁻¹ • c`.
* `scoring_gap_iff` (PROVED): for nonzero payoff vector `c` and score vector `a`,
  the following are equivalent:
  (i) the payoff maximiser has strictly lower score than the score maximiser and
  strictly higher payoff;
  (ii) the payoff is not a positive multiple of the score (`‖a‖ • c ≠ ‖c‖ • a`).
  Values are exact: the payoff maximiser scores `⟪a, c⟫ / ‖c‖ < ‖a‖` and earns
  `‖c‖`, the score maximiser earns `⟪c, a⟫ / ‖a‖ < ‖c‖`.
* `readout_scoring_gap` (PROVED): if the payoff reads some direction `k` the readout
  discards (`P k = 0`, `⟪c, k⟫ ≠ 0`) and the score is not identically zero, the gap
  of `scoring_gap_iff` occurs, for every readout, score and payoff meeting those conditions.
* `scoring_gap_exists_of_ker` (PROVED): for every readout with nontrivial kernel and
  every nonzero score through it, there is a payoff of the form
  `u x = σ (P x) + ⟪k, x⟫` with `P k = 0` (the score plus a term the readout cannot
  see) for which the gap occurs; the two maximisers are exhibited, and the payoff
  maximiser's score is exactly
  `‖a‖² / ‖a + k‖` against the score maximiser's `‖a‖`.
* `no_gap_of_positive_multiple` (PROVED): conversely, if the payoff is a positive
  multiple of the score, every payoff maximiser is a score maximiser.

Upstream `Unification.Alignment.Readout.projection_goodhart` is a single numerical
instance on `ℕ × ℕ`. Here
every continuous linear readout with a nontrivial kernel, and every nonzero continuous
linear score through it, admits the payoff `σ(P x) + ⟪k, x⟫` (`P k = 0`, `k ≠ 0`) with the
stated gap, and a payoff that is a positive multiple of the score has none. An injective
readout has no such `k`.
-/

namespace Unification.Anthro.Decisions.ScoringGap

open Metric
open scoped RealInnerProductSpace

set_option linter.unusedSectionVars false

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- DEFINITION. The feasible set: states of norm at most one. -/
def Feasible : Set V := closedBall (0 : V) 1

lemma mem_feasible {x : V} : x ∈ (Feasible : Set V) ↔ ‖x‖ ≤ 1 := by
  simp [Feasible, mem_closedBall, dist_zero_right]

/-- Cauchy–Schwarz on the unit ball: a linear functional `⟪c, ·⟫` is at most `‖c‖`. -/
lemma inner_le_norm_of_feasible (c : V) {x : V} (hx : x ∈ (Feasible : Set V)) :
    ⟪c, x⟫ ≤ ‖c‖ := by
  rw [mem_feasible] at hx
  calc ⟪c, x⟫ ≤ ‖c‖ * ‖x‖ := real_inner_le_norm c x
    _ ≤ ‖c‖ * 1 := mul_le_mul_of_nonneg_left hx (norm_nonneg c)
    _ = ‖c‖ := mul_one _

lemma unit_feasible {c : V} (hc : c ≠ 0) : ‖c‖⁻¹ • c ∈ (Feasible : Set V) := by
  rw [mem_feasible, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hc)]

lemma inner_unit {c : V} (hc : c ≠ 0) : ⟪c, ‖c‖⁻¹ • c⟫ = ‖c‖ := by
  have hn : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr hc
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
  field_simp

/-- PROVED. On the unit ball, `‖c‖⁻¹ • c` maximises `⟪c, ·⟫`, and every maximiser equals it. -/
theorem maximiser_eq {c : V} (hc : c ≠ 0) :
    IsMaxOn (fun z => ⟪c, z⟫) Feasible (‖c‖⁻¹ • c) ∧
      ∀ x ∈ (Feasible : Set V), IsMaxOn (fun z => ⟪c, z⟫) Feasible x → x = ‖c‖⁻¹ • c := by
  have hn : 0 < ‖c‖ := norm_pos_iff.mpr hc
  refine ⟨?_, ?_⟩
  · rw [isMaxOn_iff]
    intro x hx
    rw [inner_unit hc]
    exact inner_le_norm_of_feasible c hx
  · intro x hx hmax
    rw [isMaxOn_iff] at hmax
    have hge : ‖c‖ ≤ ⟪c, x⟫ := by
      have := hmax _ (unit_feasible hc)
      rwa [inner_unit hc] at this
    have hxc : ⟪c, x⟫ = ‖c‖ := le_antisymm (inner_le_norm_of_feasible c hx) hge
    have hx1 : ‖x‖ ≤ 1 := mem_feasible.mp hx
    have hu : ‖‖c‖⁻¹ • c‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
    have hxu : ⟪x, ‖c‖⁻¹ • c⟫ = 1 := by
      rw [real_inner_smul_right, real_inner_comm, hxc, inv_mul_cancel₀ hn.ne']
    have hsq : ‖x - ‖c‖⁻¹ • c‖ ^ 2 ≤ 0 := by
      rw [norm_sub_sq_real, hu, hxu]
      nlinarith [norm_nonneg x]
    have h0 : ‖x - ‖c‖⁻¹ • c‖ = 0 := by
      nlinarith [norm_nonneg (x - ‖c‖⁻¹ • c)]
    exact sub_eq_zero.mp (norm_eq_zero.mp h0)

lemma inner_lt_of_not_parallel {a c : V} (h : ‖a‖ • c ≠ ‖c‖ • a) :
    ⟪a, c⟫ < ‖a‖ * ‖c‖ := by
  refine lt_of_le_of_ne (real_inner_le_norm a c) ?_
  intro heq
  exact h ((inner_eq_norm_mul_iff_real (x := a) (y := c)).mp heq).symm

/-- PROVED. The scoring gap on the unit ball, exactly characterised. For nonzero payoff
vector `c` and score vector `a`, every payoff maximiser `x` and every score maximiser `y`
satisfy `⟪a, x⟫ < ⟪a, y⟫` (lower score) and `⟪c, y⟫ < ⟪c, x⟫` (higher payoff) if and
only if the payoff is not a positive multiple of the score. -/
theorem scoring_gap_iff {a c : V} (ha : a ≠ 0) (hc : c ≠ 0) :
    (∀ x ∈ (Feasible : Set V), ∀ y ∈ (Feasible : Set V),
        IsMaxOn (fun z => ⟪c, z⟫) Feasible x → IsMaxOn (fun z => ⟪a, z⟫) Feasible y →
          ⟪a, x⟫ < ⟪a, y⟫ ∧ ⟪c, y⟫ < ⟪c, x⟫) ↔
      ‖a‖ • c ≠ ‖c‖ • a := by
  have hna : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hnc : 0 < ‖c‖ := norm_pos_iff.mpr hc
  obtain ⟨hcmax, hcuniq⟩ := maximiser_eq hc
  obtain ⟨hamax, hauniq⟩ := maximiser_eq ha
  constructor
  · intro hgap hpar
    have hgap' := (hgap _ (unit_feasible hc) _ (unit_feasible ha) hcmax hamax).1
    -- under parallelism the two maximisers coincide
    have heq : ‖c‖⁻¹ • c = ‖a‖⁻¹ • a := by
      have h1 : ‖c‖⁻¹ • c = (‖a‖ * ‖c‖)⁻¹ • (‖a‖ • c) := by
        rw [smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hna.ne', mul_one]
      have h2 : ‖a‖⁻¹ • a = (‖a‖ * ‖c‖)⁻¹ • (‖c‖ • a) := by
        rw [smul_smul, mul_inv_rev, mul_comm ‖c‖⁻¹, mul_assoc, inv_mul_cancel₀ hnc.ne', mul_one]
      rw [h1, h2, hpar]
    rw [heq] at hgap'
    exact lt_irrefl _ hgap'
  · intro hnp x hx y hy hxmax hymax
    have hx' := hcuniq x hx hxmax
    have hy' := hauniq y hy hymax
    subst hx' hy'
    have hac := inner_lt_of_not_parallel hnp
    have hca : ⟪c, a⟫ < ‖c‖ * ‖a‖ := by
      rw [real_inner_comm, mul_comm]; exact hac
    refine ⟨?_, ?_⟩
    · rw [inner_unit ha, real_inner_smul_right]
      rw [inv_mul_lt_iff₀ hnc]
      linarith [mul_comm ‖a‖ ‖c‖]
    · rw [inner_unit hc, real_inner_smul_right]
      rw [inv_mul_lt_iff₀ hna]
      linarith [mul_comm ‖a‖ ‖c‖]

/-- PROVED. Exact values at the two maximisers. -/
theorem gap_values {a c : V} (ha : a ≠ 0) (hc : c ≠ 0) :
    ⟪a, ‖c‖⁻¹ • c⟫ = ⟪a, c⟫ / ‖c‖ ∧ ⟪c, ‖c‖⁻¹ • c⟫ = ‖c‖ ∧
      ⟪a, ‖a‖⁻¹ • a⟫ = ‖a‖ ∧ ⟪c, ‖a‖⁻¹ • a⟫ = ⟪c, a⟫ / ‖a‖ := by
  refine ⟨?_, inner_unit hc, inner_unit ha, ?_⟩ <;>
    rw [real_inner_smul_right, inv_mul_eq_div]

/-- PROVED. Boundary: if the payoff is a positive multiple of the score (the readout misses
nothing the payoff values), every payoff maximiser is a score maximiser: no gap. -/
theorem no_gap_of_positive_multiple {a c : V} {t : ℝ} (ht : 0 < t)
    (hca : c = t • a) {x : V}
    (hxmax : IsMaxOn (fun z => ⟪c, z⟫) Feasible x) :
    IsMaxOn (fun z => ⟪a, z⟫) Feasible x := by
  rw [isMaxOn_iff] at hxmax ⊢
  intro z hz
  have := hxmax z hz
  simp only [hca, real_inner_smul_left] at this ⊢
  exact le_of_mul_le_mul_left this ht

section Readout

variable [CompleteSpace V] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- DEFINITION. The Riesz vector of the score `σ ∘ P`. -/
noncomputable def scoreVector (P : V →L[ℝ] W) (σ : W →L[ℝ] ℝ) : V :=
  (InnerProductSpace.toDual ℝ V).symm (σ.comp P)

lemma inner_scoreVector (P : V →L[ℝ] W) (σ : W →L[ℝ] ℝ) (z : V) :
    ⟪scoreVector P σ, z⟫ = σ (P z) := by
  unfold scoreVector
  rw [InnerProductSpace.toDual_symm_apply]
  rfl

lemma scoreVector_ne_zero {P : V →L[ℝ] W} {σ : W →L[ℝ] ℝ} {z₀ : V} (hz : σ (P z₀) ≠ 0) :
    scoreVector P σ ≠ 0 := by
  intro h
  apply hz
  rw [← inner_scoreVector, h, inner_zero_left]

/-- PROVED. The readout scoring gap. Let the score be `σ ∘ P` for any continuous linear
readout `P` and score `σ`, not identically zero. If the linear payoff `⟪c, ·⟫` reads a
direction `k` that the readout discards (`P k = 0`, `⟪c, k⟫ ≠ 0`), then on the unit ball
every payoff maximiser has strictly lower score, and strictly higher payoff, than every
score maximiser. -/
theorem readout_scoring_gap (P : V →L[ℝ] W) (σ : W →L[ℝ] ℝ) {z₀ : V} (hz : σ (P z₀) ≠ 0)
    {c k : V} (hk : P k = 0) (hck : ⟪c, k⟫ ≠ 0) :
    ∀ x ∈ (Feasible : Set V), ∀ y ∈ (Feasible : Set V),
      IsMaxOn (fun z => ⟪c, z⟫) Feasible x → IsMaxOn (fun z => σ (P z)) Feasible y →
        σ (P x) < σ (P y) ∧ ⟪c, y⟫ < ⟪c, x⟫ := by
  set a := scoreVector P σ with ha_def
  have ha : a ≠ 0 := scoreVector_ne_zero hz
  have hc : c ≠ 0 := by
    rintro rfl; exact hck (inner_zero_left k)
  have hnp : ‖a‖ • c ≠ ‖c‖ • a := by
    intro hpar
    have hak : ⟪a, k⟫ = 0 := by rw [inner_scoreVector, hk, map_zero]
    have : ‖a‖ * ⟪c, k⟫ = ‖c‖ * ⟪a, k⟫ := by
      rw [← real_inner_smul_left, ← real_inner_smul_left, hpar]
    rw [hak, mul_zero] at this
    exact hck ((mul_eq_zero.mp this).resolve_left (norm_ne_zero_iff.mpr ha))
  have hscore : (fun z => σ (P z)) = fun z => ⟪a, z⟫ := by
    funext z; rw [inner_scoreVector]
  intro x hx y hy hxmax hymax
  rw [hscore] at hymax
  have := (scoring_gap_iff ha hc).mpr hnp x hx y hy hxmax hymax
  rwa [inner_scoreVector, inner_scoreVector] at this

/-- PROVED. Existence for every readout with nontrivial kernel. If `P k = 0` with
`k ≠ 0` and the score `σ ∘ P` is not identically zero, the payoff
`u x = σ (P x) + ⟪k, x⟫` (the score plus a term only the discarded direction carries)
produces the gap: `c / ‖c‖` (with `c = a + k`) maximises the payoff and `a / ‖a‖` the score
on the unit ball, every payoff maximiser scores strictly lower and earns strictly more than
every score maximiser, and the payoff maximiser's score is exactly `‖a‖² / ‖a + k‖`,
strictly below the score maximiser's `‖a‖`, where `a = scoreVector P σ`. -/
theorem scoring_gap_exists_of_ker (P : V →L[ℝ] W) (σ : W →L[ℝ] ℝ) {z₀ : V}
    (hz : σ (P z₀) ≠ 0) {k : V} (hk : P k = 0) (hk0 : k ≠ 0) :
    let a := scoreVector P σ
    let c := a + k
    (∀ z, ⟪c, z⟫ = σ (P z) + ⟪k, z⟫) ∧
      IsMaxOn (fun z => ⟪c, z⟫) Feasible (‖c‖⁻¹ • c) ∧
      IsMaxOn (fun z => σ (P z)) Feasible (‖a‖⁻¹ • a) ∧
      (∀ x ∈ (Feasible : Set V), ∀ y ∈ (Feasible : Set V),
        IsMaxOn (fun z => ⟪c, z⟫) Feasible x → IsMaxOn (fun z => σ (P z)) Feasible y →
          σ (P x) < σ (P y) ∧ ⟪c, y⟫ < ⟪c, x⟫) ∧
      σ (P (‖c‖⁻¹ • c)) = ‖a‖ ^ 2 / ‖c‖ ∧ σ (P (‖a‖⁻¹ • a)) = ‖a‖ ∧
      ‖a‖ ^ 2 / ‖c‖ < ‖a‖ := by
  intro a c
  have hav : ∀ z, ⟪a, z⟫ = σ (P z) := inner_scoreVector P σ
  have hcv : ∀ z, ⟪c, z⟫ = ⟪a, z⟫ + ⟪k, z⟫ := fun z => inner_add_left a k z
  have hak : ⟪a, k⟫ = 0 := by rw [hav, hk, map_zero]
  have ha : a ≠ 0 := scoreVector_ne_zero hz
  have hck : ⟪c, k⟫ ≠ 0 := by
    rw [hcv, hak, zero_add, real_inner_self_eq_norm_sq]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hk0)
  have hc : c ≠ 0 := by rintro h; exact hck (by rw [h, inner_zero_left])
  have hnorm : ‖c‖ ^ 2 = ‖a‖ ^ 2 + ‖k‖ ^ 2 := by
    show ‖a + k‖ ^ 2 = _
    rw [norm_add_sq_real, hak]; ring
  have hac : ⟪a, c⟫ = ‖a‖ ^ 2 := by
    show ⟪a, a + k⟫ = _
    rw [inner_add_right, hak, add_zero, real_inner_self_eq_norm_sq]
  have hna : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hnc : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hnk : 0 < ‖k‖ := norm_pos_iff.mpr hk0
  have hscore : (fun z => σ (P z)) = fun z => ⟪a, z⟫ := by
    funext z; rw [hav]
  refine ⟨fun z => by rw [hcv, hav], (maximiser_eq hc).1, by rw [hscore]; exact (maximiser_eq ha).1,
    readout_scoring_gap P σ hz hk hck, ?_, ?_, ?_⟩
  · rw [← hav, real_inner_smul_right, hac, inv_mul_eq_div]
  · rw [← hav, inner_unit ha]
  · rw [div_lt_iff₀ hnc]
    have hlt : ‖a‖ < ‖c‖ := by
      have : ‖a‖ ^ 2 < ‖c‖ ^ 2 := by rw [hnorm]; nlinarith
      exact lt_of_pow_lt_pow_left₀ 2 hnc.le this
    nlinarith

end Readout

end Unification.Anthro.Decisions.ScoringGap
