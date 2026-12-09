/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Anthro.Cities.KulaCycle
import Mathlib.GroupTheory.OrderOfElement

/-!
# Restricted versus generalised exchange (Lévi-Strauss)

C. Lévi-Strauss (1949), *Les Structures élémentaires de la parenté*, Paris: Presses
Universitaires de France, parts I–II (échange restreint, échange généralisé).

A finite set `α` of `k` lineages. Women of lineage `x` marry men of lineage `w x`, for a
permutation `w`. Persons marry; the lineages are labels, not agents. (This `w` runs from the
wife-giving to the wife-taking lineage, the inverse direction of the class map `w` in
`Weil.lean`; the results are the same for `w` and `w⁻¹`.) Here the set acted on is taken to be
the lineages themselves.

* Restricted exchange: `w` is an involution: every group gives to the group it receives from.
* Generalised exchange: `A → B → C → … → A`, a single cycle through all `k` groups.

## Results

* `cycle_order`: if every group's women eventually reach every other group (`w` links all
  groups), then the order of `w` is exactly `k`, the number of groups, and every exchange cycle
  has that length (`KulaCycle.period_eq_card`).
* `no_direct_reciprocity`: then, for `k ≥ 3`, no group gives to the group it receives from.
* `restricted_reciprocal`, `restricted_splits`: restricted exchange is directly reciprocal, and
  for `k ≥ 3` it cannot link all groups: it splits them into pairs.
* `generalised_is_ring`: a linking generalised exchange is the kula ring relabelled: one step of
  `w` is one step of the necklace rule of `Anthro/Gifts/Kula.lean`.
-/

namespace Unification.Anthro.KinshipAlgebra.Exchange

open Equiv Function

variable {α : Type*} [Fintype α]

/-- Every group's women eventually reach every other group. -/
def Links (w : Perm α) : Prop := ∀ i j : α, ∃ t, w^[t] j = i

/-- **The exchange cycle is as long as the number of groups.** -/
theorem cycle_order [Nonempty α] {w : Perm α} (hl : Links w) :
    orderOf w = Fintype.card α ∧ ∀ x, minimalPeriod w x = Fintype.card α := by
  have hper : ∀ x, minimalPeriod w x = Fintype.card α :=
    Unification.Anthro.Cities.KulaCycle.period_eq_card w.bijective hl
  refine ⟨?_, hper⟩
  have hpos : 0 < Fintype.card α := Fintype.card_pos
  rw [orderOf_eq_iff hpos]
  constructor
  · ext x
    rw [Perm.coe_pow, ← hper x, iterate_minimalPeriod]
    rfl
  · intro m hm hm0 h
    obtain ⟨x⟩ := ‹Nonempty α›
    have hp : IsPeriodicPt w m x := by
      show w^[m] x = x
      rw [← Perm.coe_pow, h]; rfl
    have := hp.minimalPeriod_le hm0
    rw [hper x] at this
    omega

/-- **No direct reciprocity in generalised exchange among three or more groups.** -/
theorem no_direct_reciprocity {w : Perm α} (hl : Links w) (hk : 3 ≤ Fintype.card α) (x : α) :
    w (w x) ≠ x := by
  intro h
  have hp : IsPeriodicPt w 2 x := h
  have := hp.minimalPeriod_le (by norm_num)
  rw [Unification.Anthro.Cities.KulaCycle.period_eq_card w.bijective hl x] at this
  omega

omit [Fintype α] in
/-- **Restricted exchange is directly reciprocal.** -/
theorem restricted_reciprocal {w : Perm α} (h : w * w = 1) (x : α) : w (w x) = x := by
  have := congrArg (fun g : Perm α => g x) h
  simpa [Perm.mul_apply] using this

/-- **Restricted exchange cannot link three or more groups.** -/
theorem restricted_splits {w : Perm α} (h : w * w = 1) (hk : 3 ≤ Fintype.card α) :
    ¬ Links w := by
  intro hl
  obtain ⟨x⟩ : Nonempty α := Fintype.card_pos_iff.1 (by omega)
  exact no_direct_reciprocity hl hk x (restricted_reciprocal h x)

/-- **Generalised exchange is the kula ring relabelled.** PROVED: `KulaCycle.ring_relabelling`
applied to the permutation `w`. -/
theorem generalised_is_ring {k : ℕ} [NeZero k] (hk : Fintype.card α = k) {w : Perm α}
    (hl : Links w) (x : α) :
    ∃ e : ZMod k → α, Bijective e ∧ ∀ m, w (e m) = e (Unification.Anthro.Gifts.Kula.necklace m 1) :=
  Unification.Anthro.Cities.KulaCycle.ring_relabelling hk w.bijective hl x

/-- Witness: three groups in a cycle link everyone, with order `3`. -/
theorem witness : Links (finRotate 3) ∧ orderOf (finRotate 3) = 3 := by
  have hl : Links (finRotate 3) := by
    intro i j
    refine ⟨((i : ℕ) + 3 - j) % 3, ?_⟩
    fin_cases i <;> fin_cases j <;> rfl
  exact ⟨hl, by simpa using (cycle_order hl).1⟩

end Unification.Anthro.KinshipAlgebra.Exchange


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
