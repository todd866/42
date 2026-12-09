/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Tactic
import Mathlib.Data.Sym.Card

/-!
# Measured-flat is not flat: a sampled tie census

A group of `n + 1` persons. In the flat group every pair of distinct persons is tied (`flat`).
In a hierarchy every person other than the top one keeps one tie, to a superior with a smaller
index (`hier p`, for a superior map `p` with `p j < j + 1`); it has exactly `n` ties.

An observer does not see every pair. They sample a nonempty set `S` of pairs of distinct persons
and record which of those are tied: the census of ties `G` on `S` is `G ∩ S`.

## Main results (PROVED)

* `hier_card`: a hierarchy on `n + 1` persons has exactly `n` ties; `flat_card`: the flat group
  has `(n + 1)·n / 2`.
* `indistinguishable_iff`: **the exact sampling condition.** The hierarchy's census on `S`
  equals the flat group's iff every sampled pair is a hierarchy tie, `S ⊆ hier p`.
* `exists_indistinguishable`: for every hierarchy there is a nonempty sample, of `n` pairs, on
  which it reads as flat.
* `large_sample_detects`: every sample of more than `n` pairs tells the two apart.
* `count_indistinguishable`: of the `C((n+1)n/2, s)` samples of `s` pairs, exactly `C(n, s)`
  read as flat. Under uniform sampling of `s` pairs that ratio is the probability that the
  hierarchy is recorded as flat.
* `measured_flat`: the headline. For `n ≥ 2` every hierarchy differs from the flat group and
  reads as flat on some nonempty sample of `n` pairs.
* `hier_ne_flat`: for `n ≥ 2` the hierarchy is not the flat group, so the condition is not
  vacuous. `star` (one person tied to all) is an example of a superior map.

The measured-flatness module of the 42 main tree proves the companion result for
status: a measurement that ignores a coordinate cannot tell a strict order from a tie. This
module is the sampling version for ties.

THESIS (not proved): that some human groups recorded as flat and egalitarian are hierarchical in
the ties not sampled.
-/

namespace Unification.Anthro.Scaling.MeasuredFlat

open Finset

variable {n : ℕ}

/-- All pairs of distinct persons: the flat group's ties. -/
def flat (n : ℕ) : Finset (Sym2 (Fin (n + 1))) := univ.filter (fun e => ¬ e.IsDiag)

/-- The hierarchy's ties: each person `j + 1` to their superior `p j`. -/
def hier (p : Fin n → Fin (n + 1)) : Finset (Sym2 (Fin (n + 1))) :=
  univ.image (fun j => s(p j, j.succ))

/-- A superior map: each superior has a smaller index. -/
def IsSuperior (p : Fin n → Fin (n + 1)) : Prop := ∀ j, p j < j.succ

/-- The census of ties `G` on the sampled pairs `S`. -/
def census (G S : Finset (Sym2 (Fin (n + 1)))) : Finset (Sym2 (Fin (n + 1))) := G ∩ S

/-- One person at the top, tied to everyone. -/
def star (n : ℕ) : Fin n → Fin (n + 1) := fun _ => 0

theorem star_isSuperior (n : ℕ) : IsSuperior (star n) := fun j => Fin.succ_pos j

theorem hier_card {p : Fin n → Fin (n + 1)} (hp : IsSuperior p) : (hier p).card = n := by
  unfold hier
  rw [card_image_of_injective _ ?_, card_univ, Fintype.card_fin]
  intro j k h
  simp only [Sym2.eq_iff] at h
  rcases h with ⟨_, h⟩ | ⟨h1, h2⟩
  · exact Fin.succ_injective _ h
  · have a := hp j; have b := hp k
    rw [h1] at a; rw [← h2] at b
    exact absurd (a.trans b) (lt_irrefl _)

theorem hier_sub_flat {p : Fin n → Fin (n + 1)} (hp : IsSuperior p) : hier p ⊆ flat n := by
  intro e he
  simp only [hier, mem_image, mem_univ, true_and] at he
  obtain ⟨j, rfl⟩ := he
  simp only [flat, mem_filter, mem_univ, true_and, Sym2.mk_isDiag_iff]
  exact (hp j).ne

theorem flat_card (n : ℕ) : (flat n).card = (n + 1).choose 2 := by
  rw [flat, ← Fintype.card_subtype, Sym2.card_subtype_not_diag, Fintype.card_fin]

/-- **The exact sampling condition.** -/
theorem indistinguishable_iff {p : Fin n → Fin (n + 1)} {S : Finset (Sym2 (Fin (n + 1)))}
    (hS : S ⊆ flat n) : census (hier p) S = census (flat n) S ↔ S ⊆ hier p := by
  unfold census
  rw [inter_eq_right.2 hS, inter_eq_right]

theorem exists_indistinguishable {p : Fin n → Fin (n + 1)} (hp : IsSuperior p) :
    ∃ S, S ⊆ flat n ∧ S.card = n ∧ census (hier p) S = census (flat n) S :=
  ⟨hier p, hier_sub_flat hp, hier_card hp, (indistinguishable_iff (hier_sub_flat hp)).2 le_rfl⟩

theorem large_sample_detects {p : Fin n → Fin (n + 1)} (hp : IsSuperior p)
    {S : Finset (Sym2 (Fin (n + 1)))} (hS : S ⊆ flat n) (hc : n < S.card) :
    census (hier p) S ≠ census (flat n) S := by
  intro h
  have := card_le_card ((indistinguishable_iff hS).1 h)
  rw [hier_card hp] at this
  omega

/-- **How many samples read as flat.** -/
theorem count_indistinguishable {p : Fin n → Fin (n + 1)} (hp : IsSuperior p) (s : ℕ) :
    (((flat n).powersetCard s).filter
        (fun S => census (hier p) S = census (flat n) S)).card = n.choose s ∧
      ((flat n).powersetCard s).card = ((n + 1).choose 2).choose s := by
  refine ⟨?_, by rw [card_powersetCard, flat_card]⟩
  have : ((flat n).powersetCard s).filter
      (fun S => census (hier p) S = census (flat n) S) = (hier p).powersetCard s := by
    ext S
    simp only [mem_filter, mem_powersetCard]
    constructor
    · rintro ⟨⟨hS, hc⟩, h⟩
      exact ⟨(indistinguishable_iff hS).1 h, hc⟩
    · rintro ⟨hS, hc⟩
      have hS' := hS.trans (hier_sub_flat hp)
      exact ⟨⟨hS', hc⟩, (indistinguishable_iff hS').2 hS⟩
  rw [this, card_powersetCard, hier_card hp]

theorem hier_ne_flat {p : Fin n → Fin (n + 1)} (hp : IsSuperior p) (hn : 2 ≤ n) :
    hier p ≠ flat n := by
  intro h
  have h1 := hier_card hp
  rw [h, flat_card, Nat.choose_two_right, Nat.add_sub_cancel] at h1
  have : n + 1 ≤ (n + 1) * n / 2 := (Nat.le_div_iff_mul_le two_pos).2 (by nlinarith)
  omega

/-- **Measured-flat is not flat.** -/
theorem measured_flat {p : Fin n → Fin (n + 1)} (hp : IsSuperior p) (hn : 2 ≤ n) :
    hier p ≠ flat n ∧ ∃ S, S.Nonempty ∧ S ⊆ flat n ∧ S.card = n ∧
      census (hier p) S = census (flat n) S := by
  obtain ⟨S, h1, h2, h3⟩ := exists_indistinguishable hp
  exact ⟨hier_ne_flat hp hn, S, card_pos.1 (by omega), h1, h2, h3⟩

end Unification.Anthro.Scaling.MeasuredFlat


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
