/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# The kula ring as a cyclic code (stylised)

B. Malinowski (1922), *Argonauts of the Western Pacific*, London: Routledge. Partners sit at
`n` places around a cycle, indexed by `ZMod n`. Two kinds of valuables circulate: necklaces
pass to the next partner clockwise (`i ↦ i + 1`), armshells counter-clockwise (`i ↦ i - 1`).
The rule is that a valuable received must be passed on. Initially each partner holds one of
each kind.

## Results

* `necklace_holders`, `armshell_holders`: at every time each partner holds exactly one necklace
  and one armshell.
* `necklace_visits_once`, `armshell_visits_once`: over any `n` consecutive steps (here the
  first `n`), each valuable is held by each partner exactly once: a fraction `1/n` of the time.
* `no_accumulation_iff_bijective`: for any passing rule `f` (each partner passes everything to
  `f i`), starting from one each, nobody gains or loses valuables after a step iff `f` is a
  bijection. The cycle is such a bijection that also reaches everyone
  (`necklace_reaches_all`). That every bijection reaching everyone is a single `n`-cycle, and
  hence a relabelling of the ring, is `Anthro/Cities/KulaCycle.lean` (`ring_relabelling`).
* `two_way_on_each_edge`: along each edge `{i, i+1}` necklaces go one way and armshells the
  other: obligations run both ways. `partners_card`: for `n ≥ 3` each partner has exactly two
  partners.
* `twoPairs_counterexample`: on four partners, two pairs exchanging only with each other form a
  bijection (no accumulation) that is not a ring, so "must pass on" plus no accumulation does not
  by itself force the ring.

Readings (that the ring binds island communities through partnership rather than trade) are
THESIS.
-/

namespace Unification.Anthro.Gifts.Kula

open Finset

variable {n : ℕ} [NeZero n]

/-- Where the necklace that started with partner `j` is after `t` steps. -/
def necklace (j : ZMod n) (t : ℕ) : ZMod n := j + t

/-- Where the armshell that started with partner `j` is after `t` steps. -/
def armshell (j : ZMod n) (t : ℕ) : ZMod n := j - t

/-- **Each partner holds exactly one necklace at every time.** -/
theorem necklace_holders (i : ZMod n) (t : ℕ) :
    #(univ.filter fun j : ZMod n => necklace j t = i) = 1 := by
  rw [card_eq_one]
  refine ⟨i - t, ?_⟩
  ext j
  rw [Finset.mem_filter, mem_singleton]; simp only [necklace, mem_univ, true_and]
  constructor <;> intro h
  · rw [← h]; ring
  · rw [h]; ring

theorem armshell_holders (i : ZMod n) (t : ℕ) :
    #(univ.filter fun j : ZMod n => armshell j t = i) = 1 := by
  rw [card_eq_one]
  refine ⟨i + t, ?_⟩
  ext j
  rw [Finset.mem_filter, mem_singleton]; simp only [armshell, mem_univ, true_and]
  constructor <;> intro h
  · rw [← h]; ring
  · rw [h]; ring

/-- A step count below `n` is determined by its residue. -/
theorem cast_eq_iff_val {t : ℕ} (ht : t < n) (a : ZMod n) : (t : ZMod n) = a ↔ t = a.val := by
  constructor
  · intro h; rw [← h, ZMod.val_natCast, Nat.mod_eq_of_lt ht]
  · intro h; rw [h, ZMod.natCast_zmod_val]

/-- **Each necklace is held by each partner exactly once in `n` steps.** -/
theorem necklace_visits_once (i j : ZMod n) :
    #((range n).filter fun t => necklace j t = i) = 1 := by
  rw [card_eq_one]
  refine ⟨(i - j).val, ?_⟩
  ext t
  rw [Finset.mem_filter, mem_singleton, mem_range]; simp only [necklace]
  constructor
  · rintro ⟨ht, h⟩
    exact (cast_eq_iff_val ht (i - j)).1 (by rw [← h]; ring)
  · intro h
    have hv : (i - j).val < n := ZMod.val_lt _
    refine ⟨h ▸ hv, ?_⟩
    rw [h, ZMod.natCast_zmod_val]; ring

theorem armshell_visits_once (i j : ZMod n) :
    #((range n).filter fun t => armshell j t = i) = 1 := by
  rw [card_eq_one]
  refine ⟨(j - i).val, ?_⟩
  ext t
  rw [Finset.mem_filter, mem_singleton, mem_range]; simp only [armshell]
  constructor
  · rintro ⟨ht, h⟩
    exact (cast_eq_iff_val ht (j - i)).1 (by rw [← h]; ring)
  · intro h
    have hv : (j - i).val < n := ZMod.val_lt _
    refine ⟨h ▸ hv, ?_⟩
    rw [h, ZMod.natCast_zmod_val]; ring

/-- **Each necklace reaches every partner.** -/
theorem necklace_reaches_all (i j : ZMod n) : ∃ t < n, necklace j t = i :=
  ⟨(i - j).val, ZMod.val_lt _, by simp [necklace]⟩

/-- **No accumulation iff the passing rule is a bijection.** For any finite set of partners and
any rule `f`, starting from one valuable each, every partner holds exactly one after a step iff
`f` is bijective. -/
theorem no_accumulation_iff_bijective {α : Type*} [Fintype α] [DecidableEq α] (f : α → α) :
    (∀ i, #(univ.filter fun j => f j = i) = 1) ↔ Function.Bijective f := by
  constructor
  · intro h
    have hsurj : Function.Surjective f := fun i => by
      obtain ⟨j, hj⟩ := card_eq_one.1 (h i)
      have : j ∈ univ.filter fun k => f k = i := by rw [hj]; exact mem_singleton_self j
      exact ⟨j, (mem_filter.1 this).2⟩
    exact ⟨Finite.injective_iff_surjective.2 hsurj, hsurj⟩
  · intro hf i
    rw [card_eq_one]
    obtain ⟨j, hj⟩ := hf.2 i
    refine ⟨j, ?_⟩
    ext k
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro hk; exact hf.1 (hk.trans hj.symm)
    · intro hk; rw [hk, hj]

omit [NeZero n] in
/-- **Obligations run both ways along every edge**: the necklace at `i` goes to `i + 1`, the
armshell at `i + 1` goes to `i`. -/
theorem two_way_on_each_edge (i : ZMod n) :
    necklace i 1 = i + 1 ∧ armshell (i + 1) 1 = i := by
  simp [necklace, armshell]

omit [NeZero n] in
/-- **Each partner has exactly two partners** (`n ≥ 3`). -/
theorem partners_card (hn : 3 ≤ n) (i : ZMod n) : #({i + 1, i - 1} : Finset (ZMod n)) = 2 := by
  apply card_pair
  intro h
  have h2 : ((2 : ℕ) : ZMod n) = 0 := by
    have : (i + 1) - (i - 1) = 0 := by rw [h]; ring
    rw [show (i + 1) - (i - 1) = (2 : ZMod n) by ring] at this
    exact_mod_cast this
  rw [ZMod.natCast_eq_zero_iff] at h2
  have := Nat.le_of_dvd (by norm_num) h2
  omega

/-- Two pairs who only exchange with each other: a passing rule on four partners. -/
def twoPairs : Fin 4 → Fin 4 := ![1, 0, 3, 2]

/-- **No accumulation does not force a ring**: `twoPairs` is a bijection (so nobody accumulates)
but the valuable starting at partner `0` never reaches partner `2`. -/
theorem twoPairs_counterexample :
    Function.Bijective twoPairs ∧ ∀ t : ℕ, twoPairs^[t] 0 ≠ 2 := by
  refine ⟨by decide, fun t => ?_⟩
  have : ∀ t : ℕ, twoPairs^[t] 0 = 0 ∨ twoPairs^[t] 0 = 1 := by
    intro t
    induction t with
    | zero => left; rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with h | h <;> rw [h] <;> decide
  rcases this t with h | h <;> rw [h] <;> decide

end Unification.Anthro.Gifts.Kula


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
