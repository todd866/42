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
* `kariera_parallel_forbidden`: parallel cousins never are.
* `kariera_connected`: the four sections form one society.
* `kariera_terms`, `kariera_terms_card`: compositions of parent, child and spouse give exactly
  four distinct class relations: `1, w, c, w c`.

Aranda (`aranda_w`, `aranda_c` on eight subsections):

* `aranda_first_cousins_forbidden`: neither first cross-cousin is of the wife's class.
* `aranda_mmbdd`: the mother's mother's brother's daughter's daughter (a second cousin) always
  is.
* `aranda_connected`: the eight subsections form one society.
* `aranda_terms`, `aranda_terms_card`: compositions give exactly eight class relations.

That the Kariera group is the Klein four-group and the Aranda group the dihedral group of order
8 is proved in the kinship census library (`lean/Kinship/Classical.lean`, `kariera_isKleinFour`,
`aranda_same_sectionGroup`), which is not imported here.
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

theorem kariera_parallel_forbidden : ∀ x, kariera_w x ≠ x := by decide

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
