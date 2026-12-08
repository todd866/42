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
# Wengrow: Composite Figures, Mechanical Reproduction, and Early Urban Administration

Formalises the structural core of David Wengrow's archaeological and cognitive arguments in
*What Makes Civilization? The Ancient Near East and the Future of the West* (Oxford
University Press, 2010) and *The Origins of Monsters: Image and Cognition in the First Age
of Mechanical Reproduction* (Princeton University Press, 2014).

## Verified Conceptual Sources (Wengrow 2010, 2014)

* **Sealing, standardisation, and administration** (*The Origins of Monsters*, 2014, p. 71):
  *"Through the medium of sealing practices, miniature depiction remained closely tied to the
  practice of administration, which required the multiplication of standardized and clearly
  distinguishable signs for the official marking of commodities and documents."*
* **Composite figures (*Mischwesen*) & modular recombination** (*The Origins of Monsters*,
  2014, pp. 1–40, esp. pp. 24–25): rare prehistoric isolation versus Bronze Age urban
  proliferation of modularly decomposed and recombined anatomical parts alongside mechanical
  reproduction (cylinder seals, moulds, standardised templates).
* **Standardised accounting & commodity marking** (*What Makes Civilization?*, 2010,
  Chs. 1, 3–4, pp. 30–90): early Near Eastern accounting devices, tokens, sealing, and
  standardisation of modular commodity units.

## Main Proved Results

1. **Combinatorial Explosion of Modular Composite Figures (`ModularSignSpace`)**:
   `natural_forms_card_eq`, `modular_space_card_eq_pow`, `composites_card_eq`,
   `composites_strictly_exceed_natural` — given `k ≥ 2` modular anatomical slots and `m ≥ 2`
   natural species templates, natural whole-body forms number exactly `m`, whereas modular
   recombination produces `m ^ k` total signs and `m ^ k - m > 0` strictly composite
   (*Mischwesen*) figures.
2. **Wengrow's Administrative Marking Wall (`natural_forms_insufficient_for_large_administration`,
   `composite_recombination_solves_administration_marking`)**:
   whenever an urban administration requires `M` clearly distinguishable official signs with
   `m < M ≤ m ^ k`, **no** natural-only whole-body repertoire can injectively mark all `M`
   offices/commodities (forced collision by pigeonhole), whereas modular recombination
   explicitly admits an injective marking code!
3. **Mechanical Reproduction as Occasion-Invariant Code Identity (`MechanicalSealSystem`)**:
   `mechanical_reproduction_standardises_identity` — deterministic stamping from a carved
   matrix makes impressions independent of individual scribe/occasion and faithfully recovers
   seal identity across distributed administrative sites.
4. **Structural Isomorphism of Composite Imagery and Modular Accounting
   (`composite_imagery_equiv_modular_accounting`)**:
   proves the exact mathematical bijection (`Equiv`) between a `k`-slot modular composite
   image grammar and a `k`-attribute modular commodity/token accounting register — showing
   that Wengrow's modular anatomical decomposition and modular administrative accounting are
   the exact same product-space construction.
-/

namespace FortyTwo.GraeberWengrow.WengrowMonsters

noncomputable section

open Finset
open FortyTwo.Primitives

/-! ## Section 1: Natural Whole-Body Forms Versus Modular Composite Recombination -/

/-- A sign formed by assigning one of `m` species/part templates to each of `k` modular
structural slots (e.g. head, torso, wings/limbs). -/
abbrev ModularSign (k m : ℕ) := Fin k → Fin m

/-- A **natural whole-body depiction** of species `s : Fin m`: every modular slot carries
the part belonging to the same species `s`. -/
def naturalForm (k : ℕ) {m : ℕ} (s : Fin m) : ModularSign k m :=
  fun _ => s

/-- The set of all natural whole-body depictions inside `ModularSign k m`. -/
def naturalForms (k m : ℕ) : Finset (ModularSign k m) :=
  Finset.univ.image (naturalForm k)

/-- A sign `c : ModularSign k m` is a **composite figure (*Mischwesen*)** iff it combines
parts from at least two distinct natural templates (`∃ i j, c i ≠ c j`). -/
def IsComposite {k m : ℕ} (c : ModularSign k m) : Prop :=
  ∃ i j : Fin k, c i ≠ c j

instance {k m : ℕ} (c : ModularSign k m) : Decidable (IsComposite c) := by
  unfold IsComposite
  infer_instance

/-- The set of all strictly composite figures inside `ModularSign k m`. -/
def compositeForms (k m : ℕ) : Finset (ModularSign k m) :=
  Finset.univ.filter IsComposite

/-- For `k ≥ 1`, distinct species produce distinct natural whole-body depictions. -/
theorem naturalForm_injective {k m : ℕ} (hk : 1 ≤ k) :
    Function.Injective (naturalForm k (m := m)) := by
  intro s₁ s₂ h
  exact congrFun h ⟨0, hk⟩

/-- For `k ≥ 1`, the number of natural whole-body forms equals exactly `m`. -/
theorem natural_forms_card_eq {k m : ℕ} (hk : 1 ≤ k) :
    (naturalForms k m).card = m := by
  unfold naturalForms
  rw [Finset.card_image_of_injective _ (naturalForm_injective hk), Finset.card_univ,
    Fintype.card_fin]

/-- The full modular recombined sign space has exact cardinality `m ^ k`. -/
theorem modular_space_card_eq_pow (k m : ℕ) :
    Fintype.card (ModularSign k m) = m ^ k := by
  simp [ModularSign, Fintype.card_fun, Fintype.card_fin]

/-- For `k ≥ 1`, a modular sign is a composite figure iff it is NOT a natural whole-body form. -/
theorem isComposite_iff_not_mem_naturalForms {k m : ℕ} (hk : 1 ≤ k) (c : ModularSign k m) :
    IsComposite c ↔ c ∉ naturalForms k m := by
  unfold IsComposite naturalForms naturalForm
  simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
  constructor
  · rintro ⟨i, j, hij⟩ s hs
    have hi : s = c i := congrFun hs i
    have hj : s = c j := congrFun hs j
    exact hij (hi.symm.trans hj)
  · intro hnot
    by_contra hsame
    push Not at hsame
    have hfun : (fun _ : Fin k => c ⟨0, hk⟩) = c := by
      funext i
      exact hsame ⟨0, hk⟩ i
    exact hnot (c ⟨0, hk⟩) hfun

/-- Exact partition: `compositeForms k m = Finset.univ \ naturalForms k m` for `k ≥ 1`. -/
theorem compositeForms_eq_sdiff {k m : ℕ} (hk : 1 ≤ k) :
    compositeForms k m = Finset.univ \ naturalForms k m := by
  ext c
  simp [compositeForms, isComposite_iff_not_mem_naturalForms hk]

/-- **Exact count of composite figures (*Mischwesen*):**
with `k ≥ 1` modular slots and `m` species templates, there are exactly `m ^ k - m`
strictly composite figures. -/
theorem composites_card_eq {k m : ℕ} (hk : 1 ≤ k) :
    (compositeForms k m).card = m ^ k - m := by
  rw [compositeForms_eq_sdiff hk, Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_univ, modular_space_card_eq_pow, natural_forms_card_eq hk]

/-- **Combinatorial surplus of modular recombination (`m < m ^ k`):**
for `k ≥ 2` modular slots and `m ≥ 2` natural species templates, modular recombination
strictly expands the sign repertoire beyond natural forms (`m < m ^ k`), generating a
nonempty space of composite figures (`0 < m ^ k - m`). -/
theorem composites_strictly_exceed_natural {k m : ℕ} (hk : 2 ≤ k) (hm : 2 ≤ m) :
    m < m ^ k ∧ 0 < (compositeForms k m).card := by
  have hpow : m < m ^ k := by
    calc
      m = m ^ 1 := (pow_one m).symm
      _ < m ^ k := Nat.pow_lt_pow_right (by omega) (by omega)
  refine ⟨hpow, ?_⟩
  rw [composites_card_eq (by omega)]
  omega

/-! ## Section 2: Wengrow's Administrative Marking Wall (2014, p. 71) -/

/-- **Natural forms cannot injectively mark an administration larger than `m`:**
if an urban administration has `M` distinct commodities, offices, or documents (`m < M`)
requiring *"clearly distinguishable signs"* (Wengrow 2014, p. 71), then any marking code
restricted to `m` natural whole-body depictions suffers an unavoidable collision between
two distinct administrative entities. -/
theorem natural_forms_insufficient_for_large_administration {Office : Type*} [Fintype Office]
    {m : ℕ} (hadmin : m < Fintype.card Office) (mark : Office → Fin m) :
    ∃ o₁ o₂ : Office, o₁ ≠ o₂ ∧ mark o₁ = mark o₂ := by
  have hlt : Fintype.card (Fin m) < Fintype.card Office := by
    simpa [Fintype.card_fin] using hadmin
  exact Fintype.exists_ne_map_eq_of_card_lt mark hlt

/-- **Modular composite recombination solves the administrative marking wall:**
for any finite set of `M` administrative entities with `M ≤ m ^ k`, there exists an
injective (collision-free) marking code `mark : Office → ModularSign k m`; and whenever
`m < M ≤ m ^ k`, any such injective marking code *necessarily* employs at least one
strictly composite (*Mischwesen*) figure! -/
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

/-! ## Section 3: Mechanical Reproduction (Cylinder Seals & Standardised Templates) -/

/-- A mechanical reproduction / sealing system mapping `(seal, occasion)` to clay
impressions: deterministic stamping depends purely on the carved seal matrix (`Seal`),
independent of occasion/artisan (`Occasion`), and faithfully distinguishes distinct seals. -/
structure MechanicalSealSystem (Seal Occasion Impression : Type*) where
  stamp : Seal → Occasion → Impression
  occasion_invariant : ∀ s o₁ o₂, stamp s o₁ = stamp s o₂
  seal_faithful : ∀ s₁ s₂ o, stamp s₁ o = stamp s₂ o → s₁ = s₂

/-- **Standardised cross-site verification via mechanical reproduction:**
under a `MechanicalSealSystem`, two impressions stamped on arbitrary occasions `o₁, o₂`
match **if and only if** they originate from the exact same carved seal matrix `s₁ = s₂`. -/
theorem mechanical_reproduction_standardises_identity {Seal Occasion Impression : Type*}
    (M : MechanicalSealSystem Seal Occasion Impression)
    (s₁ s₂ : Seal) (o₁ o₂ : Occasion) :
    M.stamp s₁ o₁ = M.stamp s₂ o₂ ↔ s₁ = s₂ := by
  constructor
  · intro h
    rw [M.occasion_invariant s₂ o₂ o₁] at h
    exact M.seal_faithful s₁ s₂ o₁ h
  · intro h
    subst h
    exact M.occasion_invariant s₁ o₁ o₂

/-! ## Section 4: Structural Isomorphism Between Composite Imagery and Modular Accounting -/

/-- A `k`-attribute modular commodity/token accounting register (Wengrow 2010, Chs. 1, 3–4):
recording a standardised commodity by `k` independent attribute dimensions of size `m`
(e.g., commodity class, vessel/ration standard, origin, administrative bureau). -/
abbrev ModularAccountRecord (k m : ℕ) := Fin k → Fin m

/-- **One modular product-space operation underlies both composite imagery and early
accounting:** `ModularSign k m` and `ModularAccountRecord k m` are canonically isomorphic
as product spaces (`Equiv.refl`), preserving cardinality `m ^ k` and slot-wise
recombination. -/
def composite_imagery_equiv_modular_accounting (k m : ℕ) :
    ModularSign k m ≃ ModularAccountRecord k m :=
  Equiv.refl (Fin k → Fin m)

/-- Both modular domains share the exact same combinatorial capacity `m ^ k`. -/
theorem composite_and_accounting_equal_capacity (k m : ℕ) :
    Fintype.card (ModularSign k m) = Fintype.card (ModularAccountRecord k m) ∧
      Fintype.card (ModularAccountRecord k m) = m ^ k := by
  exact ⟨Fintype.card_congr (composite_imagery_equiv_modular_accounting k m),
    modular_space_card_eq_pow k m⟩

/-! ## Epistemic Status Tag -/

/-- Identifying specific archaeological corpora in Wengrow (2010, 2014) — such as Uruk-period
cylinder seals, bevel-rimmed bowls, Mesopotamian bullae/tokens, and Bronze Age *Mischwesen*
(griffins, sphinxes, lamassu) — with `ModularSign` and `MechanicalSealSystem` instances is
an archaeological identification (`ClaimStatus.conjecture`). -/
def wengrowArchaeologicalStatus : ClaimStatus := .conjecture

end

end FortyTwo.GraeberWengrow.WengrowMonsters
