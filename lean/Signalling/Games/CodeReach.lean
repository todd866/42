/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Signalling.Games.FocalPoints

set_option linter.unusedSectionVars false

/-!
# The reach of a code: coordination is worth exactly `1/(size of the finest class)`

A code `ℓ` partitions the `N` actions of the pure coordination game into labelled classes of
sizes `s₁, …, s_k`. Individuals whose strategies may depend only on what the code
distinguishes (`FocalPoints.Invariant`) can coordinate with probability at most `1/min sᵢ`, and
both picking uniformly within a smallest class achieves it.

* `max_coord`: the largest coordination probability of two invariant strategies is exactly
  `1/min sᵢ` (`IsGreatest`).
* `max_coord_no_code`: with no code it is `1/N`, the value counted in
  `Coordination.coordination_prob`.
* `focal_iff_cls`, `max_coord_singleton`: a code with a singleton class (a focal action, as in
  `FocalPoints`) gives certainty.
* `refine_cls_le`, `refine_value`: refining a code never lowers its value.

So the value of a code is set by how fine its finest class is. The model assumes the labels
themselves are shared, not only the partition. Remark, not proved here: if only the partition
were shared, classes of equal size would be interchangeable too (two singleton classes would
give `1/2`, not `1`).

## References
* M. Bacharach, *Variable universe games*, in K. Binmore, A. Kirman & P. Tani (eds.),
  *Frontiers of Game Theory*, MIT Press (1993). [verify]
* M. C. W. Janssen, *Rationalizing focal points*, Theory and Decision 50 (2001), 119–148.
  [verify]
* V. P. Crawford & H. Haller, *Learning how to cooperate: optimal play in repeated
  coordination games*, Econometrica 58 (1990), 571–595. [verify]
* T. C. Schelling, *The Strategy of Conflict*, Harvard University Press (1960).
-/

open Finset

namespace Unification.Signalling.GameTheory.CodeReach

open FocalPoints

noncomputable section

variable {N : ℕ} {β : Type*} [DecidableEq β]

/-- DEFINITION. Uniform over the class of `i₀`. -/
def uniformOn (ℓ : Fin N → β) (i₀ : Fin N) : Fin N → ℝ :=
  fun j => if ℓ j = ℓ i₀ then 1 / cls ℓ i₀ else 0

/-- PROVED. Every class is nonempty. -/
theorem cls_pos (ℓ : Fin N → β) (i : Fin N) : 0 < cls ℓ i :=
  Finset.card_pos.mpr ⟨i, by simp⟩

/-- PROVED. Uniform over a class is invariant under code-preserving relabellings. -/
theorem uniformOn_invariant (ℓ : Fin N → β) (i₀ : Fin N) : Invariant ℓ (uniformOn ℓ i₀) := by
  intro σ hσ j
  simp only [uniformOn, hσ j]

/-- PROVED. It is a mixed strategy. -/
theorem uniformOn_dist (ℓ : Fin N → β) (i₀ : Fin N) : IsDist (uniformOn ℓ i₀) := by
  have hc : (0 : ℝ) < cls ℓ i₀ := by exact_mod_cast cls_pos ℓ i₀
  refine ⟨fun j => by unfold uniformOn; split_ifs <;> positivity, ?_⟩
  unfold uniformOn
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  change (cls ℓ i₀ : ℝ) * (1 / cls ℓ i₀) = 1
  field_simp

/-- PROVED. Two individuals both uniform over a class of size `s` match with probability
`1/s`. -/
theorem coord_uniformOn (ℓ : Fin N → β) (i₀ : Fin N) :
    coord (uniformOn ℓ i₀) (uniformOn ℓ i₀) = 1 / cls ℓ i₀ := by
  have hc : (0 : ℝ) < cls ℓ i₀ := by exact_mod_cast cls_pos ℓ i₀
  unfold coord uniformOn
  have : ∀ j, (if ℓ j = ℓ i₀ then 1 / (cls ℓ i₀ : ℝ) else 0) *
      (if ℓ j = ℓ i₀ then 1 / (cls ℓ i₀ : ℝ) else 0) =
      if ℓ j = ℓ i₀ then 1 / (cls ℓ i₀ : ℝ) ^ 2 else 0 := by
    intro j; split_ifs <;> ring
  simp only [this]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  change (cls ℓ i₀ : ℝ) * (1 / (cls ℓ i₀ : ℝ) ^ 2) = 1 / cls ℓ i₀
  field_simp

/-- DEFINITION. The coordination probabilities reachable by two strategies invariant under the
code. -/
def Reachable (ℓ : Fin N → β) : Set ℝ :=
  {x | ∃ p q, Invariant ℓ p ∧ Invariant ℓ q ∧ IsDist p ∧ IsDist q ∧ coord p q = x}

/-- BRIDGE (the rule of picking from the rarest class; Bacharach, Janssen [verify]). If `i₀` lies
in a smallest class, the largest coordination probability of
invariant strategies is exactly `1/(size of that class)`. -/
theorem max_coord (ℓ : Fin N → β) {i₀ : Fin N} (hmin : ∀ i, cls ℓ i₀ ≤ cls ℓ i) :
    IsGreatest (Reachable ℓ) (1 / cls ℓ i₀) := by
  refine ⟨⟨_, _, uniformOn_invariant ℓ i₀, uniformOn_invariant ℓ i₀, uniformOn_dist ℓ i₀,
    uniformOn_dist ℓ i₀, coord_uniformOn ℓ i₀⟩, ?_⟩
  rintro x ⟨p, q, hp, _, hpd, hqd, rfl⟩
  exact coord_le hp hpd hqd (cls_pos ℓ i₀) hmin

/-- PROVED. A smallest class exists. -/
theorem exists_min_class (ℓ : Fin N → β) (hN : 0 < N) : ∃ i₀, ∀ i, cls ℓ i₀ ≤ cls ℓ i := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  obtain ⟨i₀, _, h⟩ := Finset.exists_min_image Finset.univ (cls ℓ) Finset.univ_nonempty
  exact ⟨i₀, fun i => h i (Finset.mem_univ i)⟩

/-- PROVED. With no code (one class of size `N`), the value is `1/N`, the fraction of matched
profiles in `Coordination.coordination_prob`. -/
theorem max_coord_no_code {d : Fin N → ℝ} (hd : ∀ i, 0 < d i) (hN : 0 < N) :
    IsGreatest (Reachable (fun _ : Fin N => ()))
      (((univ.filter fun x : Fin N × Fin N => Coordination.IsPureNE d x.1 x.2).card : ℝ) /
        Fintype.card (Fin N × Fin N)) := by
  have hcls : ∀ i : Fin N, cls (fun _ : Fin N => ()) i = N := by
    intro i; simp [cls]
  have h := max_coord (fun _ : Fin N => ()) (i₀ := ⟨0, hN⟩) (fun i => by rw [hcls, hcls])
  rw [hcls] at h
  rwa [Coordination.coordination_prob hd hN]

/-- PROVED. An action is focal (the only one with its label) iff its class has size `1`. -/
theorem focal_iff_cls (ℓ : Fin N → β) (i : Fin N) : Focal ℓ i ↔ cls ℓ i = 1 := by
  rw [cls, Finset.card_eq_one]
  constructor
  · intro h
    refine ⟨i, ?_⟩
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨h j, fun hj => hj ▸ rfl⟩
  · rintro ⟨a, ha⟩ j hj
    have hj' : j ∈ univ.filter fun j => ℓ j = ℓ i := by simp [hj]
    have hi' : i ∈ univ.filter fun j => ℓ j = ℓ i := by simp
    rw [ha, Finset.mem_singleton] at hj' hi'
    rw [hj', hi']

/-- PROVED. A code with a focal action gives certainty. -/
theorem max_coord_singleton (ℓ : Fin N → β) {i : Fin N} (hi : Focal ℓ i) :
    IsGreatest (Reachable ℓ) 1 := by
  have hc := (focal_iff_cls ℓ i).mp hi
  have h := max_coord ℓ (i₀ := i) (fun j => by rw [hc]; exact cls_pos ℓ j)
  rwa [hc, Nat.cast_one, div_one] at h

/-- PROVED. Refining a code (`ℓ'` distinguishes at least what `ℓ` does) never enlarges a class. -/
theorem refine_cls_le {γ : Type*} [DecidableEq γ] (ℓ : Fin N → β) (ℓ' : Fin N → γ)
    (href : ∀ i j, ℓ' i = ℓ' j → ℓ i = ℓ j) (i : Fin N) : cls ℓ' i ≤ cls ℓ i := by
  unfold cls
  exact Finset.card_le_card fun j hj => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact href j i hj

/-- PROVED. So refining a code never lowers its value: the value `1/min` of the finer code is at
least `1/(size of any class)` of the coarser one, in particular `1/min` of it. -/
theorem refine_value {γ : Type*} [DecidableEq γ] (ℓ : Fin N → β) (ℓ' : Fin N → γ)
    (href : ∀ i j, ℓ' i = ℓ' j → ℓ i = ℓ j) {i₀ i₀' : Fin N}
    (hmin' : ∀ i, cls ℓ' i₀' ≤ cls ℓ' i) :
    (1 : ℝ) / cls ℓ i₀ ≤ 1 / cls ℓ' i₀' := by
  have h1 : cls ℓ' i₀' ≤ cls ℓ i₀ := (hmin' i₀).trans (refine_cls_le ℓ ℓ' href i₀)
  have hpos : (0 : ℝ) < cls ℓ' i₀' := by exact_mod_cast cls_pos ℓ' i₀'
  exact one_div_le_one_div_of_le hpos (by exact_mod_cast h1)

end

end Unification.Signalling.GameTheory.CodeReach

#print axioms Unification.Signalling.GameTheory.CodeReach.max_coord
#print axioms Unification.Signalling.GameTheory.CodeReach.max_coord_no_code
#print axioms Unification.Signalling.GameTheory.CodeReach.max_coord_singleton
#print axioms Unification.Signalling.GameTheory.CodeReach.refine_value
