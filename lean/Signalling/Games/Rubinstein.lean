/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

set_option linter.unusedSectionVars false

/-!
# Rubinstein alternating-offers bargaining: the stationary characterisation

Two individuals divide a surplus of size `1`. Individual 1 proposes in even periods,
individual 2 in odd periods; the responder accepts or rejects; after a rejection the
responder becomes the proposer one period later. Individual `i` discounts by `δᵢ ∈ [0, 1)`.

A stationary profile is described by two proposals and two acceptance thresholds:
individual `i` always claims `xᵢ` when proposing and accepts any share at least `rᵢ` when
responding. The one-shot optimality conditions for such a profile with immediate agreement
are (`IsStationaryEq`):

* a responder's threshold is the discounted value of proposing next period:
  `r₁ = δ₁ x₁`, `r₂ = δ₂ x₂`;
* a proposer leaves the responder exactly the threshold: `x₁ = 1 - r₂`, `x₂ = 1 - r₁`.

* `isStationaryEq_iff`: these conditions have exactly one solution,
  `x₁ = (1 - δ₂)/(1 - δ₁δ₂)`, `x₂ = (1 - δ₁)/(1 - δ₁δ₂)`.
* `symmetric_share`: with a common discount factor `δ`, the first proposer's share is
  `1/(1 + δ)`.
* `agreement_beats_delay`: at the solution, each proposer prefers the acceptable proposal to
  any proposal the responder rejects.
* `shakedSutton_squeeze` (CONDITIONAL): if `M₁, m₁` (`M₂, m₂`) bound individual 1's (2's)
  SPE payoffs as proposer from above and below and satisfy the four Shaked–Sutton
  inequalities, then `m₁ = M₁ = (1 - δ₂)/(1 - δ₁δ₂)`, and likewise for individual 2.

Scope. The derivation of the one-shot conditions from the game tree, and of the four
Shaked–Sutton inequalities from subgame perfection, is not formalised; so Rubinstein's
theorem (the SPE is unique) is not proved here; it is proved on the game itself in
`RubinsteinSPE` (`RubinsteinSPE.spe_unique`). The labels here say so.

## References
* A. Rubinstein, *Perfect equilibrium in a bargaining model*, Econometrica 50 (1982),
  97–109.
* A. Shaked & J. Sutton, *Involuntary unemployment as a perfect equilibrium in a bargaining
  model*, Econometrica 52 (1984), 1351–1364. [verify: the sup/inf argument is from this paper]
-/

namespace Unification.Signalling.GameTheory.Rubinstein

noncomputable section

/-- DEFINITION. Proposals and acceptance thresholds of a stationary profile. -/
structure Stationary where
  x₁ : ℝ
  x₂ : ℝ
  r₁ : ℝ
  r₂ : ℝ

/-- DEFINITION. The one-shot optimality conditions for a stationary profile with immediate
agreement. -/
def IsStationaryEq (δ₁ δ₂ : ℝ) (s : Stationary) : Prop :=
  s.r₁ = δ₁ * s.x₁ ∧ s.r₂ = δ₂ * s.x₂ ∧ s.x₁ = 1 - s.r₂ ∧ s.x₂ = 1 - s.r₁

/-- DEFINITION. The Rubinstein shares. -/
def share₁ (δ₁ δ₂ : ℝ) : ℝ := (1 - δ₂) / (1 - δ₁ * δ₂)
def share₂ (δ₁ δ₂ : ℝ) : ℝ := (1 - δ₁) / (1 - δ₁ * δ₂)

theorem one_sub_mul_pos {δ₁ δ₂ : ℝ} (h1 : 0 ≤ δ₁) (h1' : δ₁ < 1) (_h2 : 0 ≤ δ₂) (h2' : δ₂ < 1) :
    0 < 1 - δ₁ * δ₂ := by
  have : δ₁ * δ₂ < 1 := by nlinarith
  linarith

/-- PROVED-WEAKER (stationary class only). The one-shot conditions hold iff the proposals are
the Rubinstein shares and the thresholds are their discounted values. -/
theorem isStationaryEq_iff {δ₁ δ₂ : ℝ} (h1 : 0 ≤ δ₁) (h1' : δ₁ < 1) (h2 : 0 ≤ δ₂)
    (h2' : δ₂ < 1) (s : Stationary) :
    IsStationaryEq δ₁ δ₂ s ↔
      s.x₁ = share₁ δ₁ δ₂ ∧ s.x₂ = share₂ δ₁ δ₂ ∧
        s.r₁ = δ₁ * share₁ δ₁ δ₂ ∧ s.r₂ = δ₂ * share₂ δ₁ δ₂ := by
  have hD := one_sub_mul_pos h1 h1' h2 h2'
  unfold share₁ share₂
  constructor
  · rintro ⟨hr1, hr2, hx1, hx2⟩
    have a1 : s.x₁ = 1 - δ₂ * s.x₂ := by rw [hx1, hr2]
    have a2 : s.x₂ = 1 - δ₁ * s.x₁ := by rw [hx2, hr1]
    have e1 : s.x₁ * (1 - δ₁ * δ₂) = 1 - δ₂ := by linear_combination a1 - δ₂ * a2
    have e2 : s.x₂ * (1 - δ₁ * δ₂) = 1 - δ₁ := by linear_combination a2 - δ₁ * a1
    have hx1' : s.x₁ = (1 - δ₂) / (1 - δ₁ * δ₂) := by
      rw [eq_div_iff hD.ne']; exact e1
    have hx2' : s.x₂ = (1 - δ₁) / (1 - δ₁ * δ₂) := by
      rw [eq_div_iff hD.ne']; exact e2
    exact ⟨hx1', hx2', by rw [hr1, hx1'], by rw [hr2, hx2']⟩
  · rintro ⟨hx1, hx2, hr1, hr2⟩
    refine ⟨by rw [hr1, hx1], by rw [hr2, hx2], ?_, ?_⟩
    · rw [hx1, hr2, eq_sub_iff_add_eq, ← mul_div_assoc, ← add_div, div_eq_one_iff_eq hD.ne']; ring
    · rw [hx2, hr1, eq_sub_iff_add_eq, ← mul_div_assoc, ← add_div, div_eq_one_iff_eq hD.ne']; ring

/-- BRIDGE. The Rubinstein shares satisfy the one-shot conditions (existence in the
stationary class). -/
theorem rubinstein_exists {δ₁ δ₂ : ℝ} (h1 : 0 ≤ δ₁) (h1' : δ₁ < 1) (h2 : 0 ≤ δ₂)
    (h2' : δ₂ < 1) :
    IsStationaryEq δ₁ δ₂ ⟨share₁ δ₁ δ₂, share₂ δ₁ δ₂, δ₁ * share₁ δ₁ δ₂, δ₂ * share₂ δ₁ δ₂⟩ :=
  (isStationaryEq_iff h1 h1' h2 h2' _).mpr ⟨rfl, rfl, rfl, rfl⟩

/-- PROVED-WEAKER (stationary class only). With a common discount factor `δ`, in every
profile satisfying the stationary conditions the first proposer's share is `1/(1 + δ)`, which
exceeds `1/2` when `δ < 1`. -/
theorem symmetric_share {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) (s : Stationary)
    (hs : IsStationaryEq δ δ s) : s.x₁ = 1 / (1 + δ) ∧ 1 / 2 < s.x₁ := by
  have hpos : 0 < 1 - δ * δ := one_sub_mul_pos h0 h1 h0 h1
  have hx := ((isStationaryEq_iff h0 h1 h0 h1 s).mp hs).1
  have heq : s.x₁ = 1 / (1 + δ) := by
    rw [hx]
    unfold share₁
    rw [div_eq_div_iff hpos.ne' (by linarith)]
    ring
  refine ⟨heq, ?_⟩
  rw [heq, lt_div_iff₀ (by linarith)]
  linarith

/-- PROVED (as an inequality). At the Rubinstein shares, `δ₁ (1 - x₂) ≤ x₁` and
`δ₂ (1 - x₁) ≤ x₂`: a proposer's share is at least the discounted share it would receive as
responder one period later. Reading this as "the proposer prefers agreement to delay" needs
the game tree, which is not formalised. -/
theorem agreement_beats_delay {δ₁ δ₂ : ℝ} (h1 : 0 ≤ δ₁) (h1' : δ₁ < 1) (h2 : 0 ≤ δ₂)
    (h2' : δ₂ < 1) :
    δ₁ * (1 - share₂ δ₁ δ₂) ≤ share₁ δ₁ δ₂ ∧ δ₂ * (1 - share₁ δ₁ δ₂) ≤ share₂ δ₁ δ₂ := by
  have hD := one_sub_mul_pos h1 h1' h2 h2'
  have hs1 : 0 ≤ share₁ δ₁ δ₂ := div_nonneg (by linarith) hD.le
  have hs2 : 0 ≤ share₂ δ₁ δ₂ := div_nonneg (by linarith) hD.le
  obtain ⟨_, _, hx1, hx2⟩ := rubinstein_exists h1 h1' h2 h2'
  simp only at hx1 hx2
  -- `1 - x₂ = δ₁ x₁` and `1 - x₁ = δ₂ x₂`.
  constructor
  · have : 1 - share₂ δ₁ δ₂ = δ₁ * share₁ δ₁ δ₂ := by linarith
    rw [this]
    have : δ₁ * δ₁ ≤ 1 := by nlinarith
    nlinarith
  · have : 1 - share₁ δ₁ δ₂ = δ₂ * share₂ δ₁ δ₂ := by linarith
    rw [this]
    have : δ₂ * δ₂ ≤ 1 := by nlinarith
    nlinarith

/-- CONDITIONAL on the four Shaked–Sutton inequalities (NAMED PREMISES: each follows from
subgame perfection in the alternating-offers game; that derivation is not formalised). If
`m₁ ≤ M₁` and `m₂ ≤ M₂` bound the individuals' SPE payoffs as proposer and
`m₁ ≥ 1 - δ₂ M₂`, `M₁ ≤ 1 - δ₂ m₂`, `m₂ ≥ 1 - δ₁ M₁`, `M₂ ≤ 1 - δ₁ m₁`, then both bounds
collapse to the Rubinstein shares. -/
theorem shakedSutton_squeeze {δ₁ δ₂ : ℝ} (h1 : 0 ≤ δ₁) (h1' : δ₁ < 1) (h2 : 0 ≤ δ₂)
    (h2' : δ₂ < 1) {m₁ M₁ m₂ M₂ : ℝ} (hle₁ : m₁ ≤ M₁) (hle₂ : m₂ ≤ M₂)
    (hm₁ : 1 - δ₂ * M₂ ≤ m₁) (hM₁ : M₁ ≤ 1 - δ₂ * m₂)
    (hm₂ : 1 - δ₁ * M₁ ≤ m₂) (hM₂ : M₂ ≤ 1 - δ₁ * m₁) :
    m₁ = share₁ δ₁ δ₂ ∧ M₁ = share₁ δ₁ δ₂ ∧ m₂ = share₂ δ₁ δ₂ ∧ M₂ = share₂ δ₁ δ₂ := by
  have hD := one_sub_mul_pos h1 h1' h2 h2'
  -- `M₁ ≤ 1 - δ₂ (1 - δ₁ M₁)` and `m₁ ≥ 1 - δ₂ (1 - δ₁ m₁)`.
  have hM₁' : M₁ * (1 - δ₁ * δ₂) ≤ 1 - δ₂ := by nlinarith
  have hm₁' : 1 - δ₂ ≤ m₁ * (1 - δ₁ * δ₂) := by nlinarith
  have hM₂' : M₂ * (1 - δ₁ * δ₂) ≤ 1 - δ₁ := by nlinarith
  have hm₂' : 1 - δ₁ ≤ m₂ * (1 - δ₁ * δ₂) := by nlinarith
  have e1 : m₁ * (1 - δ₁ * δ₂) = 1 - δ₂ := by nlinarith
  have e2 : M₁ * (1 - δ₁ * δ₂) = 1 - δ₂ := by nlinarith
  have e3 : m₂ * (1 - δ₁ * δ₂) = 1 - δ₁ := by nlinarith
  have e4 : M₂ * (1 - δ₁ * δ₂) = 1 - δ₁ := by nlinarith
  unfold share₁ share₂
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [eq_div_iff hD.ne'] <;> assumption

end

end Unification.Signalling.GameTheory.Rubinstein

#print axioms Unification.Signalling.GameTheory.Rubinstein.isStationaryEq_iff
#print axioms Unification.Signalling.GameTheory.Rubinstein.rubinstein_exists
#print axioms Unification.Signalling.GameTheory.Rubinstein.symmetric_share
#print axioms Unification.Signalling.GameTheory.Rubinstein.agreement_beats_delay
#print axioms Unification.Signalling.GameTheory.Rubinstein.shakedSutton_squeeze
