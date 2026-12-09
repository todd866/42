/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Anthro.KinshipAlgebra.Weil

/-!
# Section and subsection systems: which cousins one may marry

The Kariera four-section system and the Aranda eight-subsection system of Aboriginal Australia,
as recorded in A. R. Radcliffe-Brown (1913), "Three tribes of Western Australia", *Journal of the
Royal Anthropological Institute* 43:143–194, and (1931), *The Social Organization of Australian
Tribes*, Oceania Monographs 1; B. Spencer and F. J. Gillen (1899), *The Native Tribes of Central
Australia*, London: Macmillan; and in the formal treatments of White (1963, ch. 3) and P. Courrège
(1965), "Un modèle mathématique des structures élémentaires de parenté", *L'Homme* 5(3–4):248–290.
The systems are modelled here only as rules on classes, in the notation of `Weil.lean`
(marriage `w`, patrilineal descent `c`), with the section labelling of White (1963).

## Results

Kariera (`kariera_w`, `kariera_c` on four sections):

* `kariera_mbd`, `kariera_fzd`: both first cross-cousins are of the wife's class: bilateral
  cross-cousin marriage is permitted.
* `kariera_parallel_forbidden`: parallel cousins (of ego's own class) are never of the wife's class.
* `kariera_connected`: the four sections form one society.
* `kariera_terms`, `kariera_terms_card`: compositions of parent, child and spouse give exactly
  four distinct class relations: `1, w, c, w c`.

Aranda (`aranda_w`, `aranda_c` on eight subsections):

* `aranda_first_cousins_forbidden`: neither first cross-cousin is of the wife's class.
* `aranda_mmbdd`: the mother's mother's brother's daughter's daughter (a second cousin) always
  is.
* `aranda_connected`: the eight subsections form one society.
* `aranda_terms`, `aranda_terms_card`: compositions give exactly eight class relations.

Group identification:

* `kariera_group_iff`, `kariera_klein`: `⟨w, c⟩` is exactly `{1, w, c, w c}`, and each of those
  four squares to `1` and commutes with the others. With `kariera_terms_card` (four elements)
  this describes a group of order 4 and exponent 2. PROVED-WEAKER: no theorem here states an
  isomorphism with the Klein four-group.
* `aranda_group_iff`, `aranda_dihedral`: `⟨w, c⟩` is exactly the eight `arandaTerms`
  (`aranda_terms_card`); `w` and `c` are involutions, `(w c)⁴ = 1`, `(w c)² ≠ 1` and
  `w c ≠ c w`. PROVED-WEAKER: no theorem here states an isomorphism with the dihedral group of
  order 8.

NAMED PREMISE: the tables `kariera_w`, `kariera_c`, `aranda_w`, `aranda_c` encode the recorded
systems (labelling after White 1963 [verify against the sources]).
-/

namespace Unification.Anthro.KinshipAlgebra.Sections

open Equiv Unification.Anthro.KinshipAlgebra.Weil

/-! ## Kariera -/

/-- Kariera marriage: sections `0 ↔ 1`, `2 ↔ 3`. -/
def kariera_w : Perm (Fin 4) := Function.Involutive.toPerm ![1, 0, 3, 2] (fun x => by fin_cases x <;> rfl)

/-- Kariera patrilineal descent: sections `0 ↔ 2`, `1 ↔ 3`. -/
def kariera_c : Perm (Fin 4) := Function.Involutive.toPerm ![2, 3, 0, 1] (fun x => by fin_cases x <;> rfl)

theorem kariera_mbd : ∀ x, kariera_c (mother kariera_w kariera_c x) = kariera_w x := by decide

theorem kariera_fzd :
    ∀ x, childOfWoman kariera_w kariera_c (kariera_c⁻¹ x) = kariera_w x := by decide

/-- **Parallel cousins are never of the wife's class** (Kariera): ego's wife's class differs from
the class of a father's brother's or mother's sister's daughter, which is ego's own class. -/
theorem kariera_parallel_forbidden :
    ∀ x, kariera_w x ≠ childOfWoman kariera_w kariera_c (mother kariera_w kariera_c x) := by
  decide

/-- DEFINITION: `1`, `w`, `c` lie in the group they generate. -/
theorem mem_classGroup_words {α : Type*} {w c : Perm α} :
    (1 : Perm α) ∈ classGroup w c ∧ w ∈ classGroup w c ∧ c ∈ classGroup w c := by
  refine ⟨Subgroup.one_mem _, Subgroup.subset_closure (by simp),
    Subgroup.subset_closure (by simp)⟩

theorem connected_of_base {α : Type*} {w c : Perm α} (x₀ : α)
    (h : ∀ y, ∃ g ∈ classGroup w c, g x₀ = y) : ∀ x y, Related w c x y := by
  intro x y
  have hx := related_iff_mem_orbit.2 (h x)
  have hy := related_iff_mem_orbit.2 (h y)
  exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hx) hy

theorem kariera_connected : ∀ x y, Related kariera_w kariera_c x y := by
  obtain ⟨h1, hw, hc⟩ := mem_classGroup_words (w := kariera_w) (c := kariera_c)
  have hwc := Subgroup.mul_mem _ hw hc
  apply connected_of_base 0
  intro y
  fin_cases y
  · exact ⟨1, h1, rfl⟩
  · exact ⟨kariera_w, hw, rfl⟩
  · exact ⟨kariera_c, hc, rfl⟩
  · exact ⟨kariera_w * kariera_c, hwc, rfl⟩

/-- The class relation named by a word in spouse (`true`) and parent/child (`false`); in both
systems `w` and `c` are involutions, so parent and child give the same class map. -/
def word (w c : Perm (Fin n)) : List Bool → Perm (Fin n)
  | [] => 1
  | b :: l => (if b then w else c) * word w c l

/-- **Kariera has exactly four class relations.** -/
theorem kariera_terms (l : List Bool) :
    word kariera_w kariera_c l ∈
      ({1, kariera_w, kariera_c, kariera_w * kariera_c} : Finset (Perm (Fin 4))) := by
  induction l with
  | nil => simp [word]
  | cons b l ih =>
    simp only [word]
    generalize word kariera_w kariera_c l = g at ih
    simp only [Finset.mem_insert, Finset.mem_singleton] at ih
    rcases ih with rfl | rfl | rfl | rfl <;> cases b <;> decide

theorem kariera_terms_card :
    ({1, kariera_w, kariera_c, kariera_w * kariera_c} : Finset (Perm (Fin 4))).card = 4 := by
  decide

/-- Every Kariera class relation is named by some word. -/
theorem kariera_words_onto :
    ∀ g ∈ ({1, kariera_w, kariera_c, kariera_w * kariera_c} : Finset (Perm (Fin 4))),
      ∃ l, word kariera_w kariera_c l = g := by
  intro g hg
  simp only [Finset.mem_insert, Finset.mem_singleton] at hg
  rcases hg with rfl | rfl | rfl | rfl
  · exact ⟨[], rfl⟩
  · exact ⟨[true], by simp [word]⟩
  · exact ⟨[false], by simp [word]⟩
  · exact ⟨[true, false], by simp [word]⟩

/-- **The Kariera class group is `{1, w, c, w c}`.** -/
theorem kariera_group_iff (g : Perm (Fin 4)) :
    g ∈ classGroup kariera_w kariera_c ↔
      g ∈ ({1, kariera_w, kariera_c, kariera_w * kariera_c} : Finset (Perm (Fin 4))) := by
  constructor
  · intro h
    induction h using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | hx
      · decide
      · rw [Set.mem_singleton_iff] at hx; subst hx; decide
    | one => decide
    | mul x y _ _ hx hy =>
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;> decide
    | inv x _ hx =>
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> decide
  · intro h
    obtain ⟨h1, hw, hc⟩ := mem_classGroup_words (w := kariera_w) (c := kariera_c)
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact h1
    · exact hw
    · exact hc
    · exact Subgroup.mul_mem _ hw hc

/-- **Klein-four relations** (PROVED-WEAKER than an isomorphism): the four elements each square to
`1` and commute. -/
theorem kariera_klein :
    ∀ a ∈ ({1, kariera_w, kariera_c, kariera_w * kariera_c} : Finset (Perm (Fin 4))),
      a * a = 1 ∧ ∀ b ∈ ({1, kariera_w, kariera_c, kariera_w * kariera_c} : Finset (Perm (Fin 4))),
        a * b = b * a := by
  decide

/-! ## Aranda -/

/-- Aranda marriage (White's labelling): `0 ↔ 1`, `2 ↔ 3`, `4 ↔ 6`, `5 ↔ 7`. -/
def aranda_w : Perm (Fin 8) := Function.Involutive.toPerm ![1, 0, 3, 2, 6, 7, 4, 5] (fun x => by fin_cases x <;> rfl)

/-- Aranda patrilineal descent: `i ↔ i + 4`. -/
def aranda_c : Perm (Fin 8) := Function.Involutive.toPerm ![4, 5, 6, 7, 0, 1, 2, 3] (fun x => by fin_cases x <;> rfl)

/-- **Neither first cross-cousin may be married.** -/
theorem aranda_first_cousins_forbidden :
    (∀ x, aranda_c (mother aranda_w aranda_c x) ≠ aranda_w x) ∧
      ∀ x, childOfWoman aranda_w aranda_c (aranda_c⁻¹ x) ≠ aranda_w x := by
  constructor <;> decide

/-- **Parallel cousins are never of the wife's class** (Aranda). -/
theorem aranda_parallel_forbidden :
    ∀ x, aranda_w x ≠ childOfWoman aranda_w aranda_c (mother aranda_w aranda_c x) := by
  decide

/-- **The mother's mother's brother's daughter's daughter may.** -/
theorem aranda_mmbdd :
    ∀ x, childOfWoman aranda_w aranda_c
      (aranda_c (mother aranda_w aranda_c (mother aranda_w aranda_c x))) = aranda_w x := by
  decide

theorem aranda_connected : ∀ x y, Related aranda_w aranda_c x y := by
  obtain ⟨h1, hw, hc⟩ := mem_classGroup_words (w := aranda_w) (c := aranda_c)
  have m := fun {a b} (ha : a ∈ classGroup aranda_w aranda_c)
    (hb : b ∈ classGroup aranda_w aranda_c) => Subgroup.mul_mem _ ha hb
  apply connected_of_base 0
  intro y
  fin_cases y
  · exact ⟨1, h1, rfl⟩
  · exact ⟨aranda_w, hw, rfl⟩
  · exact ⟨aranda_c * aranda_w * aranda_c, m (m hc hw) hc, by decide⟩
  · exact ⟨aranda_w * aranda_c * aranda_w * aranda_c, m (m (m hw hc) hw) hc, by decide⟩
  · exact ⟨aranda_c, hc, rfl⟩
  · exact ⟨aranda_c * aranda_w, m hc hw, by decide⟩
  · exact ⟨aranda_w * aranda_c, m hw hc, by decide⟩
  · exact ⟨aranda_w * aranda_c * aranda_w, m (m hw hc) hw, by decide⟩

/-- The eight Aranda class relations. -/
def arandaTerms : Finset (Perm (Fin 8)) :=
  {1, aranda_w, aranda_c, aranda_w * aranda_c, aranda_c * aranda_w,
    aranda_w * aranda_c * aranda_w, aranda_c * aranda_w * aranda_c,
    aranda_w * aranda_c * aranda_w * aranda_c}

set_option maxRecDepth 20000 in
/-- **Aranda has exactly eight class relations.** -/
theorem aranda_terms (l : List Bool) : word aranda_w aranda_c l ∈ arandaTerms := by
  induction l with
  | nil => simp [word, arandaTerms]
  | cons b l ih =>
    simp only [word]
    generalize word aranda_w aranda_c l = g at ih
    simp only [arandaTerms, Finset.mem_insert, Finset.mem_singleton] at ih
    rcases ih with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases b <;> decide

set_option maxRecDepth 20000 in
theorem aranda_terms_card : arandaTerms.card = 8 := by decide

/-- Every Aranda class relation is named by some word. -/
theorem aranda_words_onto : ∀ g ∈ arandaTerms, ∃ l, word aranda_w aranda_c l = g := by
  intro g hg
  simp only [arandaTerms, Finset.mem_insert, Finset.mem_singleton] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨[], rfl⟩
  · exact ⟨[true], by simp [word]⟩
  · exact ⟨[false], by simp [word]⟩
  · exact ⟨[true, false], by simp [word]⟩
  · exact ⟨[false, true], by simp [word]⟩
  · exact ⟨[true, false, true], by simp [word, mul_assoc]⟩
  · exact ⟨[false, true, false], by simp [word, mul_assoc]⟩
  · exact ⟨[true, false, true, false], by simp [word, mul_assoc]⟩

/-- **The Aranda class group is exactly the eight relations.** -/
theorem aranda_group_iff (g : Perm (Fin 8)) :
    g ∈ classGroup aranda_w aranda_c ↔ g ∈ arandaTerms := by
  constructor
  · intro h
    induction h using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | hx
      · decide
      · rw [Set.mem_singleton_iff] at hx; subst hx; decide
    | one => decide
    | mul x y _ _ hx hy =>
      simp only [arandaTerms, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    | inv x _ hx =>
      simp only [arandaTerms, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · intro h
    obtain ⟨l, rfl⟩ := aranda_words_onto g h
    induction l with
    | nil => exact Subgroup.one_mem _
    | cons b l ih =>
      obtain ⟨_, hw, hc⟩ := mem_classGroup_words (w := aranda_w) (c := aranda_c)
      have hl := ih (aranda_terms l)
      cases b
      · exact Subgroup.mul_mem _ hc hl
      · exact Subgroup.mul_mem _ hw hl

/-- **Dihedral-eight relations** (PROVED-WEAKER than an isomorphism): `w`, `c` involutions,
`(w c)⁴ = 1`, `(w c)² ≠ 1`, and `w c ≠ c w`. -/
theorem aranda_dihedral :
    aranda_w * aranda_w = 1 ∧ aranda_c * aranda_c = 1 ∧ (aranda_w * aranda_c) ^ 4 = 1 ∧
      (aranda_w * aranda_c) ^ 2 ≠ 1 ∧ aranda_w * aranda_c ≠ aranda_c * aranda_w := by
  decide

end Unification.Anthro.KinshipAlgebra.Sections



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