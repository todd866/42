/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import FortyTwo.Primitives
import FortyTwo.GraeberWengrow.DawnOfEverything
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

/-!
# Fragments of an Anarchist Anthropology: Conceptual Definitions and Consistency Illustrations

Our formalisation of structural concepts from David Graeber, *Fragments of an Anarchist
Anthropology* (Prickly Paradigm Press, 2004).

**Honest scope note:** *Fragments of an Anarchist Anthropology* is a short programmatic essay
whose core claims — multiplicity of non-domination worlds, imaginary counterpower, exodus vs.
seizing state power, and consensus praxis — are conceptual proposals and political-theoretical
theses rather than deductive theorems. Once translated into formal predicates, properties like
"counterpower prevents domination lock-in" and "unanimity does not override a dissenter" hold
directly by definition. We therefore record those concepts as `DEFINITION`s and finite
consistency `ILLUSTRATION`s rather than claiming them as derived theorems.

## Verified Conceptual Sources (Graeber 2004)

* **Multiplicity of possible worlds** (p. 12): *"another world is possible."*
* **Imaginary counterpower** (pp. 24–25): institutional mechanisms inside stateless societies
  that work against permanent coercive monopolies crystallising.
* **Consensus as containment of inner violence** (p. 3): qualitative discussion of consensus
  decision-making avoiding coercive override of dissenting minorities.

## Declarations and Epistemic Roles

* `ArrangementSystem`, `MultipleNonDominationForms`, `HasCounterpower`, `RetainsFreedoms`,
  `SatisfiesAnarchistConstraints` (`DEFINITION`): three-part structural constraint predicate
  (multiplicity of non-domination forms, counterpower transitions out of domination states,
  and all three primordial freedoms; note that consensus voting is defined separately in
  Section 2 and is *not* a field of `SatisfiesAnarchistConstraints`).
* `WitnessForm`, `witnessAnarchistSystem`, `anarchist_feasible_subspace_nonempty`
  (`ILLUSTRATION`): explicit 3-state consistency witness showing those three defined
  constraints are jointly satisfiable.
* `consensusPasses`, `majorityPasses`, `CoercesDissent` (`DEFINITION`): unanimity vs.
  strict-majority voting rules on `Fin n → Bool`.
* `majority_overrides_strict_minority` (`PROVED` / `ILLUSTRATION`): finite counting fact
  that strict majority rule on `2k + 1` voters (`k ≥ 1`) admits a `(k + 1)`-to-`k` profile
  passing over `k` dissenting votes.
-/

namespace FortyTwo.GraeberWengrow.AnarchistAnthropology

noncomputable section

open Finset
open FortyTwo.Primitives
open FortyTwo.GraeberWengrow.DawnOfEverything

/-! ## Section 1: Structural Constraints (Definitions & Consistency Witness) -/

/-- **DEFINITION:** A social-arrangement system pairing a branch space `branch`, a state type
`Form`, an internal transition relation `step`, and a domination predicate `IsDomination`. -/
structure ArrangementSystem where
  branch : SocialBranchSpace
  Form : Type
  step : Form → Form → Prop
  IsDomination : Form → Prop

namespace ArrangementSystem

/-- **DEFINITION (Multiplicity of non-domination forms):** there exist at least two distinct
non-domination arrangements. -/
def MultipleNonDominationForms (A : ArrangementSystem) : Prop :=
  ∃ f₁ f₂ : A.Form, f₁ ≠ f₂ ∧ ¬ A.IsDomination f₁ ∧ ¬ A.IsDomination f₂

/-- **DEFINITION (Active counterpower):** from every proto-domination state `d`, an internal
transition leads to a non-domination state `s`. (Non-absorption of domination states holds
immediately by this definition and is therefore not restated as a separate theorem.) -/
def HasCounterpower (A : ArrangementSystem) : Prop :=
  ∀ d : A.Form, A.IsDomination d → ∃ s : A.Form, ¬ A.IsDomination s ∧ A.step d s

/-- **DEFINITION (Primordial freedoms retained):** exit, refusal, and re-partition all hold
on `A.branch`. -/
def RetainsFreedoms (A : ArrangementSystem) : Prop :=
  A.branch.HasAllThreeFreedoms

/-- **DEFINITION:** The three-part constraint predicate combining multiplicity of
non-domination forms, active counterpower, and all three primordial freedoms. (Consensus
voting is modelled separately below and is not part of this predicate.) -/
def SatisfiesAnarchistConstraints (A : ArrangementSystem) : Prop :=
  A.MultipleNonDominationForms ∧ A.HasCounterpower ∧ A.RetainsFreedoms

end ArrangementSystem

/-- Three-state witness space: two distinct egalitarian forms plus one proto-domination state
with an outgoing transition back to `.communalA`. -/
inductive WitnessForm : Type
  | communalA
  | communalB
  | protoDomination
  deriving DecidableEq, Repr

/-- **ILLUSTRATION:** Explicit 3-state `ArrangementSystem` witness. -/
def witnessAnarchistSystem : ArrangementSystem where
  branch := SocialBranchSpace.witnessSpace true true true
  Form := WitnessForm
  step := fun f₁ f₂ =>
    match f₁, f₂ with
    | .protoDomination, .communalA => True
    | .communalA, .communalB => True
    | .communalB, .communalA => True
    | _, _ => False
  IsDomination := fun f => f = .protoDomination

/-- **ILLUSTRATION (Consistency of the three defined constraints):**
`witnessAnarchistSystem` simultaneously satisfies `MultipleNonDominationForms`,
`HasCounterpower`, and `RetainsFreedoms`. -/
theorem anarchist_feasible_subspace_nonempty :
    ∃ A : ArrangementSystem, A.SatisfiesAnarchistConstraints := by
  refine ⟨witnessAnarchistSystem, ?_, ?_, ?_⟩
  · refine ⟨.communalA, .communalB, ?_, ?_, ?_⟩
    · intro h; cases h
    · intro h; cases h
    · intro h; cases h
  · intro d hd
    cases d with
    | protoDomination =>
      refine ⟨.communalA, ?_, trivial⟩
      intro h; cases h
    | communalA => cases hd
    | communalB => cases hd
  · refine ⟨?_, ?_, ?_⟩
    · exact (SocialBranchSpace.witnessSpace_hasExit_iff true true true).mpr rfl
    · exact (SocialBranchSpace.witnessSpace_hasRefusal_iff true true true).mpr rfl
    · exact (SocialBranchSpace.witnessSpace_hasRepartition_iff true true true).mpr rfl

/-! ## Section 2: Consensus Versus Strict Majority Rule -/

section ConsensusVsMajority

/-- **DEFINITION (Consensus / unanimity):** a proposal passes iff every participant votes
`true`. Ruling out dissenting override holds immediately by this definition and is therefore
not presented as a separate theorem. -/
def consensusPasses {n : ℕ} (vote : Fin n → Bool) : Prop :=
  ∀ i : Fin n, vote i = true

/-- **DEFINITION (Strict majority):** a proposal passes iff strictly more than half of the
`n` participants vote `true`. -/
def majorityPasses {n : ℕ} (vote : Fin n → Bool) : Prop :=
  n < 2 * (Finset.univ.filter fun i : Fin n => vote i = true).card

/-- **DEFINITION:** A voting profile overrides a dissenting minority when it passes while at
least one voter votes `false`. -/
def CoercesDissent {n : ℕ} (passes : (Fin n → Bool) → Prop) (vote : Fin n → Bool) : Prop :=
  passes vote ∧ ∃ i : Fin n, vote i = false

/-- **ILLUSTRATION (Finite counting witness for strict majority override):**
for any `k ≥ 1`, on `2k + 1` voters the profile with `k + 1` `true` votes and `k` `false`
votes passes `majorityPasses` while overriding a dissenting voter. -/
theorem majority_overrides_strict_minority (k : ℕ) (hk : 1 ≤ k) :
    ∃ vote : Fin (2 * k + 1) → Bool, CoercesDissent majorityPasses vote := by
  let vote : Fin (2 * k + 1) → Bool := fun i => decide (i.val ≤ k)
  refine ⟨vote, ?_, ?_⟩
  · unfold majorityPasses
    have hcard :
        (Finset.univ.filter fun i : Fin (2 * k + 1) => vote i = true).card = k + 1 := by
      have hset :
          (Finset.univ.filter fun i : Fin (2 * k + 1) => vote i = true) =
            (Finset.range (k + 1)).attach.image (fun x => ⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Subtype.exists, Finset.mem_range, vote, decide_eq_true_eq]
        constructor
        · intro hi
          exact ⟨i.val, Nat.lt_succ_of_le hi, rfl⟩
        · rintro ⟨m, hm, hmk⟩
          have : i.val = m := by simpa using congrArg Fin.val hmk.symm
          omega
      rw [hset, Finset.card_image_of_injective]
      · simp
      · intro a b hab
        apply Subtype.ext
        exact congrArg Fin.val hab
    rw [hcard]
    omega
  · refine ⟨⟨k + 1, by omega⟩, ?_⟩
    simp [vote]

end ConsensusVsMajority

/-! ## Epistemic Status Tag -/

/-- Identifying ethnographic cases cited in Graeber (2004) — such as Tiv, Piaroa, or rural
Malagasy communities — with points in `ArrangementSystem` is an empirical/ethnographic
identification (`ClaimStatus.conjecture`). -/
def anarchistAnthroEthnographicStatus : ClaimStatus := .conjecture

end

end FortyTwo.GraeberWengrow.AnarchistAnthropology
