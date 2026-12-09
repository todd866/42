/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Field

set_option linter.unusedSectionVars false

/-!
# Agreeing to disagree: commonly known posteriors are equal

A finite set of states `Ω` with a common prior `μ` (positive on every state). Each of two
individuals has an information partition, given as the map `Pᵢ : Ω → Finset Ω` sending a state
to the cell containing it (`IsPartition`). Individual `i`'s posterior of an event `A` at `x` is
`μ(A ∩ Pᵢ x) / μ(Pᵢ x)` (`post`).

An event `E` is common knowledge at `x` (`CommonKnowledge`) if some set `M ∋ x` inside `E` is a
union of cells of both partitions (`SelfEvident`: whatever the true state in `M`, each
individual's cell stays in `M`). This is Aumann's characterisation of common knowledge through
the meet of the partitions; its equivalence with "everyone knows that everyone knows …" at every
finite depth is not formalised here.

* `tower` (PROVED): on a self-evident set, averaging the posterior gives the prior probability:
  `∑_{x ∈ M} μ x · post x = μ(A ∩ M)`.
* `agree` (BRIDGE, Aumann 1976): if it is common knowledge at some state that individual 1's
  posterior of `A` is `a` and individual 2's is `b`, then `a = b`.

## Reference
* R. J. Aumann, *Agreeing to disagree*, Annals of Statistics 4 (1976), 1236–1239.
-/

namespace Unification.Signalling.GameTheory.AgreeToDisagree

open Finset

noncomputable section

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- DEFINITION. `P` maps each state to its cell of a partition. -/
def IsPartition (P : Ω → Finset Ω) : Prop := (∀ x, x ∈ P x) ∧ ∀ x y, y ∈ P x → P y = P x

/-- DEFINITION. Prior mass of a set. -/
def mass (μ : Ω → ℝ) (s : Finset Ω) : ℝ := ∑ x ∈ s, μ x

/-- DEFINITION. Posterior of the event `A` at `x` given the partition `P`. -/
def post (μ : Ω → ℝ) (P : Ω → Finset Ω) (A : Finset Ω) (x : Ω) : ℝ :=
  mass μ (A ∩ P x) / mass μ (P x)

/-- DEFINITION. `M` is self-evident for `P`: a union of cells. -/
def SelfEvident (P : Ω → Finset Ω) (M : Finset Ω) : Prop := ∀ x ∈ M, P x ⊆ M

/-- DEFINITION. `E` is common knowledge at `x`: some set containing `x`, inside `E`, is
self-evident for both individuals. -/
def CommonKnowledge (P₁ P₂ : Ω → Finset Ω) (E : Ω → Prop) (x : Ω) : Prop :=
  ∃ M : Finset Ω, x ∈ M ∧ SelfEvident P₁ M ∧ SelfEvident P₂ M ∧ ∀ y ∈ M, E y

/-- PROVED. On a self-evident set the posterior averages to the prior mass of `A ∩ M`:
`∑_{x ∈ M} μ x · post x = μ(A ∩ M)`. -/
theorem tower {μ : Ω → ℝ} (hμ : ∀ x, 0 < μ x) {P : Ω → Finset Ω} (hP : IsPartition P)
    (A : Finset Ω) {M : Finset Ω} (hM : SelfEvident P M) :
    ∑ x ∈ M, μ x * post μ P A x = ∑ y ∈ M, μ y * (if y ∈ A then 1 else 0) := by
  have hpos : ∀ x, 0 < mass μ (P x) := fun x =>
    Finset.sum_pos (fun y _ => hμ y) ⟨x, hP.1 x⟩
  have hsymm : ∀ x y, y ∈ P x → x ∈ P y := fun x y h => by rw [hP.2 x y h]; exact hP.1 x
  -- expand the posterior as a sum over the cell
  have e1 : ∀ x, post μ P A x = ∑ y ∈ P x, μ y * (if y ∈ A then 1 else 0) / mass μ (P x) := by
    intro x
    unfold post mass
    rw [← Finset.sum_div]
    congr 1
    simp only [mul_ite, mul_one, mul_zero]
    rw [← sum_filter]
    congr 1
    ext y; simp [and_comm]
  simp_rw [e1, mul_sum]
  rw [Finset.sum_comm' (t' := M) (s' := fun y => P y)]
  · apply sum_congr rfl
    intro y hy
    have : ∀ x ∈ P y, μ x * (μ y * (if y ∈ A then 1 else 0) / mass μ (P x)) =
        μ y * (if y ∈ A then 1 else 0) * (μ x / mass μ (P y)) := by
      intro x hx
      rw [hP.2 y x hx]
      ring
    rw [sum_congr rfl this, ← mul_sum, ← Finset.sum_div]
    have : (∑ i ∈ P y, μ i) / mass μ (P y) = 1 := div_self (hpos y).ne'
    rw [this, mul_one]
  · intro x y
    constructor
    · rintro ⟨hx, hy⟩
      exact ⟨hsymm x y hy, hM x hx hy⟩
    · rintro ⟨hx, hy⟩
      exact ⟨hM y hy hx, hsymm y x hx⟩

/-- BRIDGE (Aumann 1976). With a common prior, if at some state it is common knowledge that
individual 1's posterior of `A` is `a` and individual 2's is `b`, then `a = b`. -/
theorem agree {μ : Ω → ℝ} (hμ : ∀ x, 0 < μ x) {P₁ P₂ : Ω → Finset Ω} (h₁ : IsPartition P₁)
    (h₂ : IsPartition P₂) (A : Finset Ω) {a b : ℝ} {x₀ : Ω}
    (hck : CommonKnowledge P₁ P₂ (fun x => post μ P₁ A x = a ∧ post μ P₂ A x = b) x₀) :
    a = b := by
  obtain ⟨M, hx₀, hM₁, hM₂, hE⟩ := hck
  have t1 := tower hμ h₁ A hM₁
  have t2 := tower hμ h₂ A hM₂
  have s1 : ∑ x ∈ M, μ x * post μ P₁ A x = a * mass μ M := by
    rw [mass, mul_sum]; exact sum_congr rfl fun x hx => by rw [(hE x hx).1]; ring
  have s2 : ∑ x ∈ M, μ x * post μ P₂ A x = b * mass μ M := by
    rw [mass, mul_sum]; exact sum_congr rfl fun x hx => by rw [(hE x hx).2]; ring
  have hm : 0 < mass μ M := Finset.sum_pos (fun y _ => hμ y) ⟨x₀, hx₀⟩
  have : a * mass μ M = b * mass μ M := by rw [← s1, ← s2, t1, t2]
  exact mul_right_cancel₀ hm.ne' this

end

end Unification.Signalling.GameTheory.AgreeToDisagree

#print axioms Unification.Signalling.GameTheory.AgreeToDisagree.tower
#print axioms Unification.Signalling.GameTheory.AgreeToDisagree.agree
