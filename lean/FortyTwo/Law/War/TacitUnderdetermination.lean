/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import FortyTwo.Law.War.Conflict

/-!
# No size-only prediction of tacit coordination

Reading (THESIS): this is the law-level half of the owner's "no single derivation from
dimension to law". At fixed size and capacity, the law endpoint is underdetermined by the
numbers the lower levels supply.

`no_size_only_tacit_coordination` (PROVED): no predicate on the number of actions and the
code capacity decides whether perfect tacit coordination is possible. With four actions and
two labels, `[0, 1, 1, 1]` allows it (`tacit_gain`) and `[0, 0, 1, 1]` does not (`coord_le`
at `m = 2`). Both labellings are surjective. The result is only a fact about this bargaining
model.
-/

namespace FortyTwo.Law.War.TacitUnderdetermination

open Unification.Signalling.GameTheory.FocalPoints
open FortyTwo.Law.War.Conflict

/-- **PROVED.** There is no predicate on `(number of actions, code capacity)` that decides
whether perfect tacit coordination is possible. At four actions and two labels,
`[0, 1, 1, 1]` allows an invariant strategy that self-coordinates with probability `1`, and
`[0, 0, 1, 1]` does not. Both labellings are surjective. This is only inside the bargaining
model. -/
theorem no_size_only_tacit_coordination :
    ¬ ∃ predict : ℕ → ℕ → Prop,
      ∀ ℓ : Fin 4 → Fin 2, Function.Surjective ℓ →
        ((∃ p, Invariant ℓ p ∧ IsDist p ∧ coord p p = 1) ↔ predict 4 2) := by
  rintro ⟨predict, hpredict⟩
  let yes : Fin 4 → Fin 2 := ![0, 1, 1, 1]
  let no : Fin 4 → Fin 2 := ![0, 0, 1, 1]
  have hyes : Function.Surjective yes := by
    intro b
    fin_cases b
    · exact ⟨0, by simp [yes]⟩
    · exact ⟨1, by simp [yes]⟩
  have hno : Function.Surjective no := by
    intro b
    fin_cases b
    · exact ⟨0, by simp [no]⟩
    · exact ⟨2, by simp [no]⟩
  have hfocal : ∃! i, Focal yes i := by
    refine ⟨0, ?_, ?_⟩
    · intro j hj
      fin_cases j <;> simp_all [yes]
    · intro y hy
      fin_cases y
      · rfl
      · exact absurd (hy 2 (by simp [yes])) (by decide)
      · exact absurd (hy 1 (by simp [yes])) (by decide)
      · exact absurd (hy 1 (by simp [yes])) (by decide)
  have hyes_coord : ∃ p, Invariant yes p ∧ IsDist p ∧ coord p p = 1 :=
    (tacit_gain yes hfocal).1
  have hno_coord : ¬ ∃ p, Invariant no p ∧ IsDist p ∧ coord p p = 1 := by
    rintro ⟨p, hp, hpd, hc⟩
    have hcls : ∀ i, 2 ≤ cls no i := by
      intro i
      have pair {a b : Fin 4} (hab : a ≠ b) (ha : no a = no i) (hb : no b = no i) :
          2 ≤ cls no i := by
        have hsub : ({a, b} : Finset (Fin 4)) ⊆
            Finset.univ.filter fun j => no j = no i := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_⟩
          rcases hx with rfl | rfl
          · exact ha
          · exact hb
        have hcard : ({a, b} : Finset (Fin 4)).card = 2 :=
          Finset.card_pair_eq_two_iff.mpr hab
        have hle := Finset.card_le_card hsub
        rw [hcard] at hle
        simpa [cls] using hle
      fin_cases i
      · exact pair (a := 0) (b := 1) (by decide) (by simp [no]) (by simp [no])
      · exact pair (a := 0) (b := 1) (by decide) (by simp [no]) (by simp [no])
      · exact pair (a := 2) (b := 3) (by decide) (by simp [no]) (by simp [no])
      · exact pair (a := 2) (b := 3) (by decide) (by simp [no]) (by simp [no])
    have hle := coord_le hp hpd hpd (m := 2) (by decide : 0 < 2) hcls
    rw [hc] at hle
    norm_num at hle
  have hpos : predict 4 2 := (hpredict yes hyes).mp hyes_coord
  exact hno_coord ((hpredict no hno).mpr hpos)

end FortyTwo.Law.War.TacitUnderdetermination
