/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Schelling segregation on a ring (stylised)

T. C. Schelling (1971), "Dynamic models of segregation", *Journal of Mathematical Sociology*
1(2):143–186, doi 10.1080/0022250X.1971.9989794.

`n` homes on a ring (`ZMod n`), each held by a person of one of two types (`Bool`). Each person
looks at their two neighbours and wants to move if fewer than a fraction `θ` of them share
their type, i.e. if `same < 2θ`. A configuration is stable if nobody wants to move.

## Results (exact, finite ring, neighbourhood of radius 1)

* `stable_mild_iff`: for `0 < θ ≤ 1/2` (a person is content when half their neighbours are of the
  other type), a configuration is stable iff nobody is surrounded by the other type on both
  sides. `mild_block_two`: in a stable configuration every block of one type has at least two
  members (whoever starts a block is followed by someone of the same type).
* `stable_strict_iff`: for `1/2 < θ ≤ 1`, a configuration is stable iff everyone is of one type:
  the whole ring is one block. `strict_mixed_unstable`: if both types are present, some person
  wants to move.
* `witness`: on four homes, two blocks of two are stable at `θ = 1/2` and unstable at `θ = 3/4`.
* `sameW`, `boundary_bound`, `stableW_strict_iff`: with neighbourhoods of any radius `w ≥ 1`
  (the sites at offsets `1..w` on each side: `2w` distinct neighbours when `2w < n`; on a
  smaller ring sites are counted with multiplicity), two neighbours of different types have at most `2w` same-type neighbours
  between them; so for `1/2 < θ ≤ 1` a configuration is stable iff the ring is one block.

With `θ > 1/2` nobody accepts being in a local minority, so the result for that range says
nothing about preferences that accept a minority. At radius 1 no `θ` gives those: every
`θ ∈ (0, 1/2]` is the same test, `same ≥ 1` (tie-accepting, still rejecting being surrounded).
For that range only the radius-1 bound (blocks of at least two) is proved.
-/

namespace Unification.Anthro.Cities.Schelling

variable {n : ℕ}

/-- Number of a person's two neighbours who share their type. -/
def same (t : ZMod n → Bool) (i : ZMod n) : ℕ :=
  (if t (i - 1) = t i then 1 else 0) + (if t (i + 1) = t i then 1 else 0)

/-- Nobody wants to move. -/
def Stable (θ : ℝ) (t : ZMod n → Bool) : Prop := ∀ i, 2 * θ ≤ (same t i : ℝ)

/-- **Mild preferences: stable iff nobody is surrounded.** -/
theorem stable_mild_iff {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1 / 2) (t : ZMod n → Bool) :
    Stable θ t ↔ ∀ i, t (i - 1) = t i ∨ t (i + 1) = t i := by
  unfold Stable
  refine forall_congr' fun i => ?_
  unfold same
  by_cases ha : t (i - 1) = t i <;> by_cases hb : t (i + 1) = t i <;>
    simp only [ha, hb, ↓reduceIte, true_or, or_true, or_self] <;> norm_num <;> linarith

/-- **Every block has at least two members** under mild preferences. -/
theorem mild_block_two {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1 / 2) {t : ZMod n → Bool}
    (hs : Stable θ t) {i : ZMod n} (hstart : t (i - 1) ≠ t i) : t (i + 1) = t i :=
  ((stable_mild_iff h0 h1 t).1 hs i).resolve_left hstart

theorem const_of_succ [NeZero n] {t : ZMod n → Bool} (h : ∀ i, t (i + 1) = t i) (i : ZMod n) :
    t i = t 0 := by
  have : ∀ k : ℕ, t (k : ZMod n) = t 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.cast_succ, h, ih]
  rw [← ZMod.natCast_zmod_val i]
  exact this _

/-- **Strict preferences: stable iff the ring is one block.** -/
theorem stable_strict_iff [NeZero n] {θ : ℝ} (h0 : 1 / 2 < θ) (h1 : θ ≤ 1)
    (t : ZMod n → Bool) : Stable θ t ↔ ∀ i, t i = t 0 := by
  constructor
  · intro hs
    apply const_of_succ
    intro i
    have := hs i
    unfold same at this
    by_contra hb
    simp only [hb, ↓reduceIte, add_zero] at this
    split_ifs at this <;> norm_num at this <;> linarith
  · intro hc i
    unfold same
    rw [hc (i - 1), hc (i + 1), hc i]
    simp only [↓reduceIte]
    norm_num
    linarith

/-- **With strict preferences a mixed ring is never stable.** -/
theorem strict_mixed_unstable [NeZero n] {θ : ℝ} (h0 : 1 / 2 < θ) (h1 : θ ≤ 1)
    {t : ZMod n → Bool} {i j : ZMod n} (hij : t i ≠ t j) : ∃ k, (same t k : ℝ) < 2 * θ := by
  by_contra hne
  push Not at hne
  have hc := (stable_strict_iff h0 h1 t).1 hne
  exact hij ((hc i).trans (hc j).symm)

/-- Two blocks of two on four homes. -/
def twoBlocks : ZMod 4 → Bool := ![true, true, false, false]

theorem witness : Stable (1 / 2) twoBlocks ∧ ¬ Stable (3 / 4) twoBlocks := by
  constructor
  · rw [stable_mild_iff (by norm_num) le_rfl]
    decide
  · rw [stable_strict_iff (by norm_num) (by norm_num)]
    intro h
    exact absurd (h 2) (by decide)

/-! ## Neighbourhoods of radius `w` -/

/-- Same-type sites at offsets `1..w` on either side. These are `2w` distinct neighbours
when `2w < n`; on a smaller ring sites are counted with multiplicity (and for `w ≥ n` the
person's own site is included). `stableW_strict_iff` holds for this count at every `w ≥ 1`. -/
def sameW (w : ℕ) (t : ZMod n → Bool) (i : ZMod n) : ℕ :=
  (∑ d ∈ Finset.range w, if t (i - ((d + 1 : ℕ) : ZMod n)) = t i then 1 else 0) +
    ∑ d ∈ Finset.range w, if t (i + ((d + 1 : ℕ) : ZMod n)) = t i then 1 else 0

/-- Nobody wants to move (radius `w`). -/
def StableW (θ : ℝ) (w : ℕ) (t : ZMod n → Bool) : Prop :=
  ∀ i, 2 * w * θ ≤ (sameW w t i : ℝ)

theorem ind_pair {a b c : Bool} (h : a ≠ b) :
    (if c = a then 1 else 0) + (if c = b then 1 else 0) ≤ 1 := by
  split_ifs with h1 h2 <;> first | omega | exact absurd (h1.symm.trans h2) h

/-- Shifting an indicator sum that starts at `1` does not increase it. -/
theorem shift_le (f : ℕ → ℕ) (h0 : f 0 = 1) (hle : ∀ d, f d ≤ 1) (w : ℕ) :
    ∑ d ∈ Finset.range w, f (d + 1) ≤ ∑ d ∈ Finset.range w, f d := by
  have e1 := Finset.sum_range_succ' f w
  have e2 := Finset.sum_range_succ f w
  have := hle w
  omega

/-- **At a boundary, two neighbours of different types have at most `2w` same-type neighbours
between them.** -/
theorem boundary_bound (w : ℕ) (t : ZMod n → Bool) (i : ZMod n) (h : t (i - 1) ≠ t i) :
    sameW w t i + sameW w t (i - 1) ≤ 2 * w := by
  have ind_le : ∀ (x : ZMod n) (c : Bool), (if t x = c then 1 else 0) ≤ 1 := by
    intro x c; split_ifs <;> omega
  -- right side
  set a : ℕ → ℕ := fun d => if t (i + ((d : ℕ) : ZMod n)) = t i then 1 else 0 with ha
  set b : ℕ → ℕ := fun d => if t (i + ((d : ℕ) : ZMod n)) = t (i - 1) then 1 else 0 with hb
  have hR1 : (∑ d ∈ Finset.range w, if t (i - 1 + ((d + 1 : ℕ) : ZMod n)) = t (i - 1) then 1 else 0)
      = ∑ d ∈ Finset.range w, b d := by
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [hb]
    congr 3
    push_cast; ring
  have hR0 : ∑ d ∈ Finset.range w, a (d + 1) ≤ ∑ d ∈ Finset.range w, a d :=
    shift_le a (by simp [ha]) (fun d => ind_le _ _) w
  have hRp : ∑ d ∈ Finset.range w, (a d + b d) ≤ w := by
    calc ∑ d ∈ Finset.range w, (a d + b d) ≤ ∑ d ∈ Finset.range w, 1 :=
          Finset.sum_le_sum fun d _ => ind_pair (Ne.symm h)
      _ = w := by simp
  -- left side
  set c : ℕ → ℕ := fun d => if t (i - 1 - ((d : ℕ) : ZMod n)) = t (i - 1) then 1 else 0 with hc
  set e : ℕ → ℕ := fun d => if t (i - 1 - ((d : ℕ) : ZMod n)) = t i then 1 else 0 with he
  have hL0 : (∑ d ∈ Finset.range w, if t (i - ((d + 1 : ℕ) : ZMod n)) = t i then 1 else 0)
      = ∑ d ∈ Finset.range w, e d := by
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [he]
    congr 3
    push_cast; ring
  have hL1 : (∑ d ∈ Finset.range w, if t (i - 1 - ((d + 1 : ℕ) : ZMod n)) = t (i - 1) then 1 else 0)
      ≤ ∑ d ∈ Finset.range w, c d :=
    shift_le c (by simp [hc]) (fun d => ind_le _ _) w
  have hLp : ∑ d ∈ Finset.range w, (e d + c d) ≤ w := by
    calc ∑ d ∈ Finset.range w, (e d + c d) ≤ ∑ d ∈ Finset.range w, 1 :=
          Finset.sum_le_sum fun d _ => ind_pair (Ne.symm h)
      _ = w := by simp
  rw [Finset.sum_add_distrib] at hRp hLp
  unfold sameW
  rw [hL0, hR1]
  have hRa : (∑ d ∈ Finset.range w, if t (i + ((d + 1 : ℕ) : ZMod n)) = t i then 1 else 0)
      = ∑ d ∈ Finset.range w, a (d + 1) := rfl
  rw [hRa]
  omega

/-- **Strict preferences at any radius: stable iff the ring is one block.** -/
theorem stableW_strict_iff [NeZero n] {θ : ℝ} (h0 : 1 / 2 < θ) (h1 : θ ≤ 1) {w : ℕ} (hw : 1 ≤ w)
    (t : ZMod n → Bool) : StableW θ w t ↔ ∀ i, t i = t 0 := by
  constructor
  · intro hs
    apply const_of_succ
    intro i
    by_contra hb
    have hbd : t (i + 1 - 1) ≠ t (i + 1) := by rw [add_sub_cancel_right]; exact Ne.symm hb
    have hsum := boundary_bound w t (i + 1) hbd
    rw [add_sub_cancel_right] at hsum
    have a1 := hs (i + 1)
    have a2 := hs i
    have hw' : (1 : ℝ) ≤ w := by exact_mod_cast hw
    have : ((sameW w t (i + 1) + sameW w t i : ℕ) : ℝ) ≤ 2 * w := by exact_mod_cast hsum
    push_cast at this
    nlinarith
  · intro hc i
    unfold sameW
    simp only [hc (i - _), hc (i + _), hc i, ↓reduceIte, Finset.sum_const, Finset.card_range,
      smul_eq_mul]
    push_cast
    nlinarith

end Unification.Anthro.Cities.Schelling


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
