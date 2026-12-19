/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Tactic
import Unification.Signalling.SelfOpaque

/-!
# Inventory: the sign list as a quotient of the glyph tokens

Abstract model of a disputed sign inventory. A corpus is a finite sequence `w : Fin N → T` of
graph-level **tokens** (each drawn glyph as it stands on the support). A **grouping** is a map
`g : T → G` into a type of cells: the reader who holds it treats two tokens as the same sign
exactly when `g` sends them to the same cell. Allographs merged, ligatures split, and so on, are
choices of `g`.

A grouping `h` is **coarser** than `g` when it factors through `g` (`Coarser g h`): every cell of
`g` lies in one cell of `h`. A dispute between readers is a family of admissible groupings that
all refine a common coarsest one `g₀`.

Readers are individuals, each holding one grouping; groups of tokens enter only as cells.

## Results

* `readers_agree`: any statistic of the coarsest transcription comes out the same whichever
  admissible grouping a reader starts from.
* `coarse_count_eq`: concretely, a reader's sign counts summed over a coarse cell give the coarse
  count of that cell.
* `types_coarsen_le`, `types_coarsen_lt`: the number of distinct sign types in a token set falls
  weakly under coarsening, strictly when two used cells are merged.
* `freq_coarsen`, `entropy_coarsen_le`: the frequency distribution of a coarser grouping is the
  pushforward of the finer one, and its Shannon entropy is no larger (data processing for a
  deterministic merge).

Entropy reuses the upstream `whole` definitions: `Unification.Landauer.ProbDist`,
`Unification.Landauer.shannonEntropy` (a sum of `Real.negMulLog`),
`Unification.Signalling.SelfOpaque.push`, `push_comp` and `shannonEntropy_push_le`. Nothing is
redefined here.

Which inventory is right for any particular script is THESIS and stays out of the statements.
-/

namespace Unification.Anthro.Script.Inventory

open Finset Unification.Landauer Unification.Signalling.SelfOpaque

variable {T G G₀ H L : Type*}

/-! ## Coarser groupings -/

/-- `h` is coarser than `g`: `h` factors through `g`, so each `g`-cell lies in one `h`-cell. -/
def Coarser (g : T → G) (h : T → H) : Prop :=
  ∃ m : G → H, ∀ t, h t = m (g t)

/-- Every grouping is coarser than itself. -/
theorem coarser_refl (g : T → G) : Coarser g g :=
  ⟨id, fun _ => rfl⟩

/-- Coarsening composes. -/
theorem Coarser.trans {g : T → G} {h : T → H} {k : T → L} (hgh : Coarser g h)
    (hhk : Coarser h k) : Coarser g k := by
  obtain ⟨m, hm⟩ := hgh
  obtain ⟨m', hm'⟩ := hhk
  exact ⟨m' ∘ m, fun t => by rw [hm', hm]; rfl⟩

/-- A coarser grouping never separates tokens the finer one merges. -/
theorem Coarser.eq_of_eq {g : T → G} {h : T → H} (hgh : Coarser g h) {t t' : T}
    (heq : g t = g t') : h t = h t' := by
  obtain ⟨m, hm⟩ := hgh
  rw [hm, hm, heq]

/-! ## Statistics of the coarsest grouping -/

/-- **Readers agree on the coarsest grouping.** Two readers hold groupings `g₁`, `g₂`, each
refining the coarsest `g₀` through `m₁`, `m₂`. Any statistic `F` of the coarse transcription
takes the same value whether computed from the first reader's transcription or the second's. -/
theorem readers_agree {G₁ G₂ : Type*} {α : Sort*} {N : ℕ} {g₁ : T → G₁} {g₂ : T → G₂}
    {g₀ : T → G₀} {m₁ : G₁ → G₀} {m₂ : G₂ → G₀} (h₁ : ∀ t, g₀ t = m₁ (g₁ t))
    (h₂ : ∀ t, g₀ t = m₂ (g₂ t)) (F : (Fin N → G₀) → α) (w : Fin N → T) :
    F (m₁ ∘ g₁ ∘ w) = F (m₂ ∘ g₂ ∘ w) := by
  congr 1
  funext j
  simp only [Function.comp_apply, ← h₁, ← h₂]

/-- The coarse transcription a reader computes is the coarsest grouping's transcription. -/
theorem coarse_transcription {N : ℕ} {g : T → G} {g₀ : T → G₀} {m : G → G₀}
    (hm : ∀ t, g₀ t = m (g t)) (w : Fin N → T) : m ∘ g ∘ w = g₀ ∘ w := by
  funext j
  simp only [Function.comp_apply, ← hm]

/-- **Counts add up across a dispute.** A reader's per-sign counts, summed over the signs that
fall in coarse cell `c`, give the number of tokens in `c`. -/
theorem coarse_count_eq [Fintype G] [DecidableEq G] [DecidableEq G₀] {N : ℕ} {g : T → G}
    {g₀ : T → G₀} {m : G → G₀} (hm : ∀ t, g₀ t = m (g t)) (w : Fin N → T) (c : G₀) :
    ∑ x ∈ univ.filter (fun x => m x = c), (univ.filter fun j => g (w j) = x).card =
      (univ.filter fun j => g₀ (w j) = c).card := by
  rw [card_eq_sum_card_fiberwise (f := fun j => g (w j))
    (t := univ.filter fun x => m x = c)]
  · refine sum_congr rfl fun x hx => ?_
    rw [mem_filter] at hx
    congr 1
    ext j
    simp only [mem_filter, mem_univ, true_and, hm]
    constructor
    · intro h
      exact ⟨by rw [h, hx.2], h⟩
    · exact fun h => h.2
  · intro j hj
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hj ⊢
    rw [← hm]
    exact hj

/-! ## Number of sign types -/

/-- Number of distinct sign types the grouping `g` finds in the token set `Ts`. -/
def types [DecidableEq G] (g : T → G) (Ts : Finset T) : ℕ :=
  (Ts.image g).card

/-- The coarser image is the image of the finer one. -/
theorem image_coarsen [DecidableEq G] [DecidableEq H] {g : T → G} {h : T → H} {m : G → H}
    (hm : ∀ t, h t = m (g t)) (Ts : Finset T) :
    Ts.image h = (Ts.image g).image m := by
  rw [image_image]
  congr 1
  funext t
  exact hm t

/-- **Sign types fall under coarsening.** -/
theorem types_coarsen_le [DecidableEq G] [DecidableEq H] {g : T → G} {h : T → H}
    (hc : Coarser g h) (Ts : Finset T) : types h Ts ≤ types g Ts := by
  obtain ⟨m, hm⟩ := hc
  unfold types
  rw [image_coarsen hm]
  exact card_image_le

/-- **Strictly, when two used cells merge.** If two tokens of `Ts` lie in different `g`-cells
but the same `h`-cell, the coarser grouping finds strictly fewer types. -/
theorem types_coarsen_lt [DecidableEq G] [DecidableEq H] {g : T → G} {h : T → H} {m : G → H}
    (hm : ∀ t, h t = m (g t)) {Ts : Finset T} {t t' : T} (ht : t ∈ Ts) (ht' : t' ∈ Ts)
    (hne : g t ≠ g t') (heq : h t = h t') : types h Ts < types g Ts := by
  unfold types
  rw [image_coarsen hm]
  refine lt_of_le_of_ne card_image_le fun hcard => hne ?_
  have hinj := card_image_iff.1 hcard
  refine hinj (mem_coe.2 (mem_image_of_mem g ht)) (mem_coe.2 (mem_image_of_mem g ht')) ?_
  rw [← hm, ← hm]
  exact heq

/-- Every admissible grouping finds at least as many types as the coarsest. -/
theorem types_coarsest_le [DecidableEq G] [DecidableEq G₀] {g : T → G} {g₀ : T → G₀}
    (hc : Coarser g g₀) (Ts : Finset T) : types g₀ Ts ≤ types g Ts :=
  types_coarsen_le hc Ts

/-! ## Frequency entropy -/

variable [Fintype G] [DecidableEq G] [Fintype H] [DecidableEq H]

/-- Frequency distribution of sign types in the corpus `w` under grouping `g`: the law of
`g (w j)` for a position `j` drawn uniformly. Built from the upstream `push` and
`ProbDist.uniform`. -/
noncomputable def freq {N : ℕ} [NeZero N] (g : T → G) (w : Fin N → T) : ProbDist G :=
  push (ProbDist.uniform : ProbDist (Fin N)) (g ∘ w)

/-- **A coarser frequency vector is a deterministic merge of the finer one.** -/
theorem freq_coarsen {N : ℕ} [NeZero N] {g : T → G} {h : T → H} {m : G → H}
    (hm : ∀ t, h t = m (g t)) (w : Fin N → T) :
    freq h w = push (freq g w) m := by
  unfold freq
  have : h ∘ w = m ∘ (g ∘ w) := by
    funext j
    exact hm (w j)
  rw [this, push_comp]

/-- **Entropy does not rise under coarsening** (data processing for a deterministic merge),
from the upstream `shannonEntropy_push_le`. -/
theorem entropy_coarsen_le {N : ℕ} [NeZero N] {g : T → G} {h : T → H} (hc : Coarser g h)
    (w : Fin N → T) :
    shannonEntropy (freq h w) ≤ shannonEntropy (freq g w) := by
  obtain ⟨m, hm⟩ := hc
  rw [freq_coarsen hm]
  exact shannonEntropy_push_le _ m

/-- The coarsest admissible grouping has the least entropy of all admissible groupings, and
every reader who merges up to it computes the same value. -/
theorem entropy_coarsest {N : ℕ} [NeZero N] [Fintype G₀] [DecidableEq G₀] {g : T → G}
    {g₀ : T → G₀} {m : G → G₀} (hm : ∀ t, g₀ t = m (g t)) (w : Fin N → T) :
    shannonEntropy (push (freq g w) m) = shannonEntropy (freq g₀ w) ∧
      shannonEntropy (freq g₀ w) ≤ shannonEntropy (freq g w) := by
  refine ⟨by rw [freq_coarsen hm], entropy_coarsen_le ⟨m, hm⟩ w⟩

end Unification.Anthro.Script.Inventory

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
