/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Anthro.Gifts.Kula
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# The kula ring is forced by "every valuable reaches everyone"

Completes `Anthro/Gifts/Kula.lean`. There, "must pass on" plus no accumulation forced the passing
rule `f` only to be a bijection (`no_accumulation_iff_bijective`), and two pairs trading among
themselves (`twoPairs_counterexample`) showed that was all. Here the extra condition that every
valuable reaches every partner is added.

## Results

* `period_eq_card`: if `f` is a bijection on a finite set of partners and every valuable reaches
  everyone, then every valuable returns to its starting partner after exactly `n` steps and not
  before, where `n` is the number of partners: `f` is a single `n`-cycle.
* `ring_relabelling`: then there is a relabelling `e` of the partners by `ZMod n` under which `f`
  is the necklace step of `Kula.necklace` (`k ↦ k + 1`).
-/

namespace Unification.Anthro.Cities.KulaCycle

open Function

variable {α : Type*} [Fintype α]

/-- **A single `n`-cycle.** -/
theorem period_eq_card {f : α → α} (hf : Bijective f) (hreach : ∀ i j : α, ∃ t, f^[t] j = i)
    (x : α) : minimalPeriod f x = Fintype.card α := by
  set p := minimalPeriod f x with hp
  have hpos : 0 < p := minimalPeriod_pos_of_mem_periodicPts (hf.1.mem_periodicPts x)
  let h : Fin p → α := fun k => f^[k] x
  have hinj : Injective h := by
    intro a b hab
    exact Fin.ext (iterate_injOn_Iio_minimalPeriod (Set.mem_Iio.2 a.2) (Set.mem_Iio.2 b.2) hab)
  have hsurj : Surjective h := by
    intro i
    obtain ⟨t, ht⟩ := hreach i x
    exact ⟨⟨t % p, Nat.mod_lt _ hpos⟩, by simp only [h]; rw [iterate_mod_minimalPeriod_eq, ht]⟩
  have := Fintype.card_of_bijective ⟨hinj, hsurj⟩
  rw [Fintype.card_fin] at this
  exact this

/-- **The rule is the ring, relabelled.** -/
theorem ring_relabelling {n : ℕ} [NeZero n] (hn : Fintype.card α = n) {f : α → α}
    (hf : Bijective f) (hreach : ∀ i j : α, ∃ t, f^[t] j = i) (x : α) :
    ∃ e : ZMod n → α, Bijective e ∧ ∀ k, f (e k) = e (Unification.Anthro.Gifts.Kula.necklace k 1) := by
  have hper : minimalPeriod f x = n := (period_eq_card hf hreach x).trans hn
  refine ⟨fun k => f^[k.val] x, ?_, ?_⟩
  · have hinj : Injective fun k : ZMod n => f^[k.val] x := by
      intro a b hab
      have hv := iterate_injOn_Iio_minimalPeriod (f := f) (x := x)
        (Set.mem_Iio.2 (hper ▸ ZMod.val_lt a)) (Set.mem_Iio.2 (hper ▸ ZMod.val_lt b)) hab
      exact ZMod.val_injective n hv
    exact (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, by rw [ZMod.card, hn]⟩
  · intro k
    simp only [Unification.Anthro.Gifts.Kula.necklace, Nat.cast_one]
    rw [← iterate_succ_apply' f k.val x, ← iterate_mod_minimalPeriod_eq (n := k.val.succ), hper,
      ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod]

end Unification.Anthro.Cities.KulaCycle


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
