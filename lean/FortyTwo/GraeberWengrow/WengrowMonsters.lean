/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import FortyTwo.Primitives
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith

/-!
# Wengrow: Modular Composite Figures and Administrative Marking Capacity

Our combinatorial formalisation of the modular-recombination argument in David Wengrow,
*The Origins of Monsters: Image and Cognition in the First Age of Mechanical Reproduction*
(Princeton University Press, 2014), with background reference to *What Makes Civilization?*
(Oxford University Press, 2010).

## Verified Conceptual Sources (Wengrow 2014)

The book states these archaeological and cognitive arguments qualitatively in prose; the
product-space repertoire `ModularSign k m` and the pigeonhole capacity theorems below are
**our combinatorial formalisation** of Wengrow's observation, not theorems stated on p. 71:

* **Sealing, standardisation, and administration** (*The Origins of Monsters*, 2014, p. 71):
  *"Through the medium of sealing practices, miniature depiction remained closely tied to the
  practice of administration, which required the multiplication of standardized and clearly
  distinguishable signs for the official marking of commodities and documents."*
* **Composite figures (*Mischwesen*) & modular recombination** (*The Origins of Monsters*,
  2014, Ch. 1–2): rare prehistoric isolation versus Bronze Age urban proliferation of
  modularly decomposed and recombined anatomical parts alongside mechanical reproduction
  (cylinder seals, moulds, standardised templates).

## Declarations and Epistemic Roles

* **Modular part-grammar (`ModularSign`, `naturalForms`, `IsComposite`, `compositeForms`)**:
  `DEFINITION` of a `k`-slot × `m`-template product repertoire (`Fin k → Fin m`), with
  `modular_space_card_eq_pow` (`ILLUSTRATION`: one-step `simp` unpacking `Fintype.card (Fin k → Fin m) = m ^ k`).
* **Combinatorial capacity & forced composites** (`PROVED` for our `ModularSign k m` model):
  * `naturalForm_injective`, `natural_forms_card_eq`,
    `isComposite_iff_not_mem_naturalForms`, `compositeForms_eq_sdiff`,
    `composites_card_eq`, `composites_strictly_exceed_natural` — for `k ≥ 1`, natural
    whole-body forms number `m`, modular signs number `m ^ k`, and strictly composite forms
    number `m ^ k - m` (strictly positive whenever `k ≥ 2` and `m ≥ 2`).
  * `natural_forms_insufficient_for_large_administration` — pigeonhole: when `m < |Office|`,
    no map `Office → Fin m` is injective.
  * `composite_recombination_solves_administration_marking` — when `1 ≤ k` and
    `|Office| ≤ m ^ k`, an injective map `Office → ModularSign k m` exists; and whenever
    `m < |Office| ≤ m ^ k`, every injective marking into `ModularSign k m` necessarily uses at
    least one strictly composite sign.
* **Mechanical reproduction (`MechanicalSealSystem`)**:
  `DEFINITION` only (occasion-invariance and seal-faithfulness are defining properties of a
  deterministic sealing matrix, not derived theorems).
-/

namespace FortyTwo.GraeberWengrow.WengrowMonsters

noncomputable section

open Finset
open FortyTwo.Primitives

/-! ## Section 1: Natural Whole-Body Forms Versus Modular Composite Recombination -/

/-- **DEFINITION:** A modular sign formed by assigning one of `m` base templates to each of
`k` modular structural slots (e.g., head, torso, wings/limbs). -/
abbrev ModularSign (k m : ℕ) := Fin k → Fin m

/-- **DEFINITION:** A whole-body depiction of base template `t : Fin m`: every modular slot
carries the same template `t`. -/
def naturalForm (k : ℕ) {m : ℕ} (t : Fin m) : ModularSign k m :=
  fun _ => t

/-- **DEFINITION:** The set of all uniform whole-body depictions inside `ModularSign k m`. -/
def naturalForms (k m : ℕ) : Finset (ModularSign k m) :=
  Finset.univ.image (naturalForm k)

/-- **DEFINITION:** A sign `c : ModularSign k m` is a **composite figure (*Mischwesen*)** iff
it combines parts from at least two distinct base templates (`∃ i j, c i ≠ c j`). -/
def IsComposite {k m : ℕ} (c : ModularSign k m) : Prop :=
  ∃ i j : Fin k, c i ≠ c j

instance {k m : ℕ} (c : ModularSign k m) : Decidable (IsComposite c) := by
  unfold IsComposite
  infer_instance

/-- **DEFINITION:** The set of all strictly composite figures inside `ModularSign k m`. -/
def compositeForms (k m : ℕ) : Finset (ModularSign k m) :=
  Finset.univ.filter IsComposite

/-- **PROVED:** For `k ≥ 1`, distinct base templates produce distinct uniform whole-body
depictions. -/
theorem naturalForm_injective {k m : ℕ} (hk : 1 ≤ k) :
    Function.Injective (naturalForm k (m := m)) := by
  intro t₁ t₂ h
  exact congrFun h ⟨0, hk⟩

/-- **PROVED:** For `k ≥ 1`, the number of uniform whole-body forms equals `m`. -/
theorem natural_forms_card_eq {k m : ℕ} (hk : 1 ≤ k) :
    (naturalForms k m).card = m := by
  unfold naturalForms
  rw [Finset.card_image_of_injective _ (naturalForm_injective hk), Finset.card_univ,
    Fintype.card_fin]

/-- **ILLUSTRATION (definitional unpacking):** The full modular recombined sign space
`ModularSign k m` (`Fin k → Fin m`) has cardinality `m ^ k`. -/
theorem modular_space_card_eq_pow (k m : ℕ) :
    Fintype.card (ModularSign k m) = m ^ k := by
  simp [ModularSign, Fintype.card_fin]

/-- **PROVED:** For `k ≥ 1`, a modular sign is composite iff it is not a uniform whole-body
form. -/
theorem isComposite_iff_not_mem_naturalForms {k m : ℕ} (hk : 1 ≤ k) (c : ModularSign k m) :
    IsComposite c ↔ c ∉ naturalForms k m := by
  unfold IsComposite naturalForms naturalForm
  simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
  constructor
  · rintro ⟨i, j, hij⟩ t ht
    have hi : t = c i := congrFun ht i
    have hj : t = c j := congrFun ht j
    exact hij (hi.symm.trans hj)
  · intro hnot
    by_contra hsame
    push Not at hsame
    have hfun : (fun _ : Fin k => c ⟨0, hk⟩) = c := by
      funext i
      exact hsame ⟨0, hk⟩ i
    exact hnot (c ⟨0, hk⟩) hfun

/-- **PROVED:** Exact complement partition `compositeForms k m = Finset.univ \ naturalForms k m`
for `k ≥ 1`. -/
theorem compositeForms_eq_sdiff {k m : ℕ} (hk : 1 ≤ k) :
    compositeForms k m = Finset.univ \ naturalForms k m := by
  ext c
  simp [compositeForms, isComposite_iff_not_mem_naturalForms hk]

/-- **PROVED (Exact count of composite figures in `ModularSign k m`):**
with `k ≥ 1` modular slots and `m` base templates, there are `m ^ k - m` strictly composite
figures. -/
theorem composites_card_eq {k m : ℕ} (hk : 1 ≤ k) :
    (compositeForms k m).card = m ^ k - m := by
  rw [compositeForms_eq_sdiff hk, Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_univ, modular_space_card_eq_pow, natural_forms_card_eq hk]

/-- **PROVED (Combinatorial surplus of modular recombination in `ModularSign k m`):**
for `k ≥ 2` modular slots and `m ≥ 2` base templates, `m < m ^ k` and the set of strictly
composite figures is nonempty (`0 < (compositeForms k m).card`). -/
theorem composites_strictly_exceed_natural {k m : ℕ} (hk : 2 ≤ k) (hm : 2 ≤ m) :
    m < m ^ k ∧ 0 < (compositeForms k m).card := by
  have hpow : m < m ^ k := by
    calc
      m = m ^ 1 := (pow_one m).symm
      _ < m ^ k := Nat.pow_lt_pow_right (by omega) (by omega)
  refine ⟨hpow, ?_⟩
  rw [composites_card_eq (by omega)]
  omega

/-! ## Section 2: Combinatorial Capacity Threshold (Our Model of Marking Multiplication) -/

/-- **PROVED (Pigeonhole collision below the template count `m`):**
in our finite marking model, if `m < |Office|`, then any marking map restricted to `m` base
templates (`Office → Fin m`) assigns the same mark to two distinct offices. (This is our
combinatorial formalisation of the sign-multiplication pressure discussed qualitatively in
Wengrow 2014, p. 71.) -/
theorem natural_forms_insufficient_for_large_administration {Office : Type*} [Fintype Office]
    {m : ℕ} (hadmin : m < Fintype.card Office) (mark : Office → Fin m) :
    ∃ o₁ o₂ : Office, o₁ ≠ o₂ ∧ mark o₁ = mark o₂ := by
  have hlt : Fintype.card (Fin m) < Fintype.card Office := by
    simpa [Fintype.card_fin] using hadmin
  exact Fintype.exists_ne_map_eq_of_card_lt mark hlt

/-- **PROVED (Modular capacity and forced composite use in `ModularSign k m`):**
in our `k`-slot × `m`-template product model (`1 ≤ k`):
1. whenever `|Office| ≤ m ^ k`, there exists an injective marking `mark : Office → ModularSign k m`;
2. whenever `m < |Office|`, every injective marking `mark : Office → ModularSign k m`
   necessarily assigns at least one office a strictly composite figure (`IsComposite (mark o)`).

(This is our combinatorial formalisation of Wengrow's qualitative observation on p. 71 about
multiplying distinguishable administrative signs; Wengrow p. 71 does not state this theorem.) -/
theorem composite_recombination_solves_administration_marking {Office : Type*} [Fintype Office]
    {k m : ℕ} (hk : 1 ≤ k) (hfit : Fintype.card Office ≤ m ^ k) :
    (∃ mark : Office → ModularSign k m, Function.Injective mark) ∧
      (m < Fintype.card Office →
        ∀ mark : Office → ModularSign k m, Function.Injective mark →
          ∃ o : Office, IsComposite (mark o)) := by
  constructor
  · have hle : Fintype.card Office ≤ Fintype.card (ModularSign k m) := by
      simpa [modular_space_card_eq_pow] using hfit
    obtain ⟨embed⟩ := Fin.nonempty_embedding_iff.mpr hle
    let mark : Office → ModularSign k m :=
      (Fintype.equivFin (ModularSign k m)).symm ∘ embed ∘ Fintype.equivFin Office
    have hinj : Function.Injective mark :=
      (Fintype.equivFin (ModularSign k m)).symm.injective.comp
        (embed.injective.comp (Fintype.equivFin Office).injective)
    exact ⟨mark, hinj⟩
  · intro hlarge mark hinj
    by_contra hnone
    push Not at hnone
    have hmem : ∀ o : Office, mark o ∈ naturalForms k m := fun o => by
      have hnot := hnone o
      rw [isComposite_iff_not_mem_naturalForms hk] at hnot
      exact Classical.byContradiction hnot
    let restrict : Office → {c // c ∈ naturalForms k m} := fun o => ⟨mark o, hmem o⟩
    have hrinj : Function.Injective restrict := fun o₁ o₂ h =>
      hinj (congrArg Subtype.val h)
    have hle := Fintype.card_le_of_injective restrict hrinj
    rw [Fintype.card_coe, natural_forms_card_eq hk] at hle
    omega

/-! ## Section 3: Mechanical Reproduction (Definition Only) -/

/-- **DEFINITION:** A deterministic sealing system mapping `(seal, occasion)` to impressions,
defined by occasion-invariance and seal-faithfulness. Recorded purely as a definition;
replaying its two fields as an equivalence is not presented as a proved theorem. -/
structure MechanicalSealSystem (Seal Occasion Impression : Type*) where
  stamp : Seal → Occasion → Impression
  occasion_invariant : ∀ s o₁ o₂, stamp s o₁ = stamp s o₂
  seal_faithful : ∀ s₁ s₂ o, stamp s₁ o = stamp s₂ o → s₁ = s₂

/-! ## Epistemic Status Tag -/

/-- Identifying specific archaeological corpora in Wengrow (2010, 2014) — such as Uruk-period
cylinder seals, bevel-rimmed bowls, Mesopotamian bullae/tokens, and Bronze Age *Mischwesen*
(griffins, sphinxes, lamassu) — with `ModularSign` and `MechanicalSealSystem` instances is
an archaeological identification (`ClaimStatus.conjecture`). -/
def wengrowArchaeologicalStatus : ClaimStatus := .conjecture

end

end FortyTwo.GraeberWengrow.WengrowMonsters
