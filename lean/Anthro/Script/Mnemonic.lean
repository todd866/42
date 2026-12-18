/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Tactic

/-!
# Mnemonic: writing against a memory aid, as a readout

An utterance (a recitation as performed: words, order, voice, the occasion, what the reciter
knows) is the high-dimensional whole. A record on a support is a low-dimensional readout of it,
`r : U → R`. This is 42's framing of a low-dimensional readout of a high-dimensional whole,
applied to writing; the theorems below are about abstract maps only.

* **Full writing** (`FullWriting`): `r` is injective on the utterances in use, so the record
  alone determines the utterance.
* **Memory aid** (`MemoryAid`): `r` is not injective there. Recovery then needs a **reciter
  state** `s : U → S` (what one trained person brings to the record) and a decoder
  `d : R × S → U` with `d (r u, s u) = u` (`RecoversWith`).

The reciter is an individual; a school of reciters enters only as a set of such persons, never as
an agent.

## Results

* `consistent_eq_fibre`: without `S`, the utterances consistent with a record are exactly its
  fibre.
* `decoder_fails`: if some fibre has two utterances, every decoder from records alone fails on one
  of them; `exists_decoder_iff` says a decoder from records alone exists iff the writing is full.
* `exists_reciter_decoder_iff`, `reciter_separates`: a reciter state makes recovery possible iff
  it separates the utterances within each fibre.
* `card_fibre_le_card_reciter`, `maxFibre_le_card_reciter`: the reciter must have at least as
  many states as the largest fibre has utterances.
* `maxFibre_le_one_iff`, `card_image_eq_iff`: on a finite set of utterances, maximal fibre size
  `≤ 1` is equivalent to full writing.
* `card_recovered_le`, `card_failed_ge`: a decoder from records alone recovers at most one
  utterance per fibre, so it fails on at least `|U| - |r(U)|` utterances.
* `constant_reciter_useless`: a reciter state that is the same for every utterance (no knowledge
  holder left) recovers only what full writing would.

What any particular script was, and what was lost with its readers, is THESIS and stays out of
the statements.
-/

namespace Unification.Anthro.Script.Mnemonic

open Finset

variable {U R S : Type*}

/-! ## Full writing and memory aids -/

/-- **Full writing**: the readout is injective on the utterances in use. -/
def FullWriting (r : U → R) (Us : Set U) : Prop :=
  Set.InjOn r Us

/-- **Memory aid**: the readout merges two utterances in use. -/
def MemoryAid (r : U → R) (Us : Set U) : Prop :=
  ¬ FullWriting r Us

/-- A memory aid is exactly a record shared by two distinct utterances in use. -/
theorem memoryAid_iff {r : U → R} {Us : Set U} :
    MemoryAid r Us ↔ ∃ u₁ ∈ Us, ∃ u₂ ∈ Us, u₁ ≠ u₂ ∧ r u₁ = r u₂ := by
  unfold MemoryAid FullWriting Set.InjOn
  push Not
  constructor
  · rintro ⟨u₁, h₁, u₂, h₂, he, hne⟩
    exact ⟨u₁, h₁, u₂, h₂, hne, he⟩
  · rintro ⟨u₁, h₁, u₂, h₂, hne, he⟩
    exact ⟨u₁, h₁, u₂, h₂, he, hne⟩

/-- Utterances in use that are consistent with the record `x`. -/
def consistent (r : U → R) (Us : Set U) (x : R) : Set U :=
  {u | u ∈ Us ∧ r u = x}

/-- **Without a reciter, the consistent utterances are the fibre.** -/
theorem consistent_eq_fibre (r : U → R) (Us : Set U) (x : R) :
    consistent r Us x = Us ∩ r ⁻¹' {x} := by
  ext u
  simp [consistent]

/-- A decoder from records alone recovers every utterance in use. -/
def RecoversAlone (r : U → R) (Us : Set U) (d : R → U) : Prop :=
  ∀ u ∈ Us, d (r u) = u

/-- A decoder that also reads the reciter state recovers every utterance in use. -/
def RecoversWith (r : U → R) (s : U → S) (Us : Set U) (d : R × S → U) : Prop :=
  ∀ u ∈ Us, d (r u, s u) = u

/-- **Any decoder from records alone fails** once a fibre holds two utterances. -/
theorem decoder_fails {r : U → R} {Us : Set U} {u₁ u₂ : U} (h₁ : u₁ ∈ Us) (h₂ : u₂ ∈ Us)
    (hne : u₁ ≠ u₂) (heq : r u₁ = r u₂) (d : R → U) : ∃ u ∈ Us, d (r u) ≠ u := by
  by_contra hall
  push Not at hall
  exact hne ((hall u₁ h₁).symm.trans (heq ▸ hall u₂ h₂))

/-- A decoder from records alone exists iff the writing is full. -/
theorem exists_decoder_iff [Nonempty U] {r : U → R} {Us : Set U} :
    (∃ d, RecoversAlone r Us d) ↔ FullWriting r Us := by
  constructor
  · rintro ⟨d, hd⟩ u₁ h₁ u₂ h₂ heq
    rw [← hd u₁ h₁, ← hd u₂ h₂, heq]
  · intro hinj
    exact ⟨Function.invFunOn r Us, fun u hu => hinj.leftInvOn_invFunOn hu⟩

/-- **A reciter makes recovery possible iff the pair (record, reciter state) separates the
utterances in use.** -/
theorem exists_reciter_decoder_iff [Nonempty U] {r : U → R} {s : U → S} {Us : Set U} :
    (∃ d, RecoversWith r s Us d) ↔ Set.InjOn (fun u => (r u, s u)) Us := by
  constructor
  · rintro ⟨d, hd⟩ u₁ h₁ u₂ h₂ heq
    rw [← hd u₁ h₁, ← hd u₂ h₂]
    exact congrArg d heq
  · intro hinj
    exact ⟨Function.invFunOn (fun u => (r u, s u)) Us,
      fun u hu => hinj.leftInvOn_invFunOn hu⟩

/-- **The reciter separates each fibre.** Two utterances with the same record and the same
reciter state are equal. -/
theorem reciter_separates {r : U → R} {s : U → S} {Us : Set U} {d : R × S → U}
    (hd : RecoversWith r s Us d) {u₁ u₂ : U} (h₁ : u₁ ∈ Us) (h₂ : u₂ ∈ Us)
    (hr : r u₁ = r u₂) (hs : s u₁ = s u₂) : u₁ = u₂ := by
  rw [← hd u₁ h₁, ← hd u₂ h₂, hr, hs]

/-- Full writing needs no reciter: any reciter state will do. -/
theorem fullWriting_reciter [Nonempty U] {r : U → R} (s : U → S) {Us : Set U}
    (hfull : FullWriting r Us) : ∃ d, RecoversWith r s Us d := by
  refine exists_reciter_decoder_iff.2 fun u₁ h₁ u₂ h₂ heq => hfull h₁ h₂ ?_
  exact congrArg Prod.fst heq

/-- **A constant reciter state is no reciter.** If the reciter state is the same for every
utterance in use, recovery with it implies the writing was full. -/
theorem constant_reciter_useless {r : U → R} {s : U → S} {Us : Set U} {d : R × S → U}
    (hd : RecoversWith r s Us d) (hconst : ∀ u₁ ∈ Us, ∀ u₂ ∈ Us, s u₁ = s u₂) :
    FullWriting r Us :=
  fun _ h₁ _ h₂ hr => reciter_separates hd h₁ h₂ hr (hconst _ h₁ _ h₂)

/-! ## Fibre sizes on a finite set of utterances -/

variable [DecidableEq R]

/-- The fibre of the record `x` among the utterances in use. -/
def fibre (r : U → R) (Us : Finset U) (x : R) : Finset U :=
  Us.filter fun u => r u = x

theorem mem_fibre {r : U → R} {Us : Finset U} {x : R} {u : U} :
    u ∈ fibre r Us x ↔ u ∈ Us ∧ r u = x := by
  simp [fibre]

/-- The fibres over the records in use partition the utterances. -/
theorem sum_card_fibre (r : U → R) (Us : Finset U) :
    ∑ x ∈ Us.image r, (fibre r Us x).card = Us.card :=
  (card_eq_sum_card_fiberwise fun _ hu => mem_image_of_mem r (mem_coe.1 hu)).symm

/-- Largest fibre size. -/
def maxFibre (r : U → R) (Us : Finset U) : ℕ :=
  Us.sup fun u => (fibre r Us (r u)).card

/-- **Maximal fibre size one is full writing.** -/
theorem maxFibre_le_one_iff {r : U → R} {Us : Finset U} :
    maxFibre r Us ≤ 1 ↔ FullWriting r (Us : Set U) := by
  constructor
  · intro h u₁ h₁ u₂ h₂ heq
    have hle : (fibre r Us (r u₁)).card ≤ 1 :=
      (le_sup (f := fun u => (fibre r Us (r u)).card) (mem_coe.1 h₁)).trans h
    exact card_le_one.1 hle u₁ (mem_fibre.2 ⟨mem_coe.1 h₁, rfl⟩) u₂
      (mem_fibre.2 ⟨mem_coe.1 h₂, heq.symm⟩)
  · intro hinj
    refine Finset.sup_le fun u _ => card_le_one.2 fun a ha b hb => ?_
    rw [mem_fibre] at ha hb
    exact hinj (mem_coe.2 ha.1) (mem_coe.2 hb.1) (ha.2.trans hb.2.symm)

/-- Full writing iff the records in use are as many as the utterances. -/
theorem card_image_eq_iff {r : U → R} {Us : Finset U} :
    (Us.image r).card = Us.card ↔ FullWriting r (Us : Set U) :=
  card_image_iff

/-- **The reciter needs as many states as the fibre has utterances.** -/
theorem card_fibre_le_card_reciter [Fintype S] {r : U → R} {s : U → S} {Us : Finset U}
    {d : R × S → U} (hd : RecoversWith r s (Us : Set U) d) (x : R) :
    (fibre r Us x).card ≤ Fintype.card S := by
  rw [← card_univ]
  refine card_le_card_of_injOn s (fun _ _ => mem_coe.2 (mem_univ _)) ?_
  intro a ha b hb hs
  rw [mem_coe, mem_fibre] at ha hb
  exact reciter_separates hd (mem_coe.2 ha.1) (mem_coe.2 hb.1) (ha.2.trans hb.2.symm) hs

/-- **The largest fibre bounds the reciter from below.** -/
theorem maxFibre_le_card_reciter [Fintype S] {r : U → R} {s : U → S} {Us : Finset U}
    {d : R × S → U} (hd : RecoversWith r s (Us : Set U) d) :
    maxFibre r Us ≤ Fintype.card S :=
  Finset.sup_le fun u _ => card_fibre_le_card_reciter hd (r u)

/-- **Records alone recover at most one utterance per fibre.** -/
theorem card_recovered_le [DecidableEq U] (r : U → R) (Us : Finset U) (d : R → U) :
    (Us.filter fun u => d (r u) = u).card ≤ (Us.image r).card := by
  refine card_le_card_of_injOn r (fun u hu => ?_) ?_
  · exact mem_coe.2 (mem_image_of_mem r (mem_filter.1 (mem_coe.1 hu)).1)
  · intro a ha b hb hr
    rw [mem_coe, mem_filter] at ha hb
    rw [← ha.2, ← hb.2, hr]

/-- **What records alone cannot recover.** Any decoder from records alone fails on at least
`|Us| - |r(Us)|` utterances in use. -/
theorem card_failed_ge [DecidableEq U] (r : U → R) (Us : Finset U) (d : R → U) :
    Us.card - (Us.image r).card ≤ (Us.filter fun u => d (r u) ≠ u).card := by
  have hsplit := card_filter_add_card_filter_not (s := Us) (fun u => d (r u) = u)
  have hrec := card_recovered_le r Us d
  have heq : (Us.filter fun u => d (r u) ≠ u) = Us.filter fun u => ¬ d (r u) = u := by
    ext u
    simp
  rw [heq]
  omega

/-- **The Mamari nights.** In Guy's reading of the Mamari calendar (Ca6–Ca9) each crescent
marks one night, and the corpus writes the night slots with two crescent signs (040, 041).
Thomson (1891) records a distinct name for each night of the month. Take 28 named nights written
with two signs: any decoder from the signs alone gets at least 26 night names wrong. The
counts are from the Barthel-coded corpus. The night names and Guy's reading are named
premises: Thomson 1891 (dated by Guy 1990); Rjabchikov, arXiv:1405.6092; arXiv:2512.17525. -/
theorem mamari_nights (r : Fin 28 → Fin 2) (d : Fin 2 → Fin 28) :
    26 ≤ (univ.filter fun u => d (r u) ≠ u).card := by
  have h := card_failed_ge r univ d
  have h2 : (univ.image r).card ≤ 2 := by
    simpa using card_le_univ (univ.image r)
  simp only [card_univ, Fintype.card_fin] at h
  omega

end Unification.Anthro.Script.Mnemonic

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
