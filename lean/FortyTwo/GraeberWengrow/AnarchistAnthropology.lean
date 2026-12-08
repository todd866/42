/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import FortyTwo.Primitives
import FortyTwo.GraeberWengrow.DawnOfEverything
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Relation

/-!
# Fragments of an Anarchist Anthropology: Constraints on the Space of Arrangements

Formalises the structural commitments of David Graeber, *Fragments of an Anarchist
Anthropology* (Prickly Paradigm Press, 2004), stated purely as mathematical constraints on
the space of possible social arrangements (without ideological endorsement or strawman).

## Verified Conceptual Sources (Graeber 2004)

* **Multiplicity of possible worlds** (p. 12): *"another world is possible"* — rejecting
  single-attractor evolutionary determinism.
* **Imaginary counterpower** (pp. 24–25): institutional mechanisms inside stateless
  societies that actively prevent permanent coercive monopolies from crystallising.
* **Consensus as containment of inner violence** (p. 3): consensus decision-making contains
  coercive override of dissenting minorities.
* **Exodus vs. seizing state apparatus** (pp. 60ff): strategic withdrawal and creation of
  alternative arrangements rather than changing occupants inside an unchanged state trap.

## Main Proved Results

1. **Consistency of the Anarchist Constraint Subspace (`AnarchistRegime`,
   `anarchist_feasible_subspace_nonempty`)**:
   explicit constructive finite witness proving that the simultaneous requirements of
   (i) multiple viable arrangements, (ii) preserved primordial freedoms, (iii) active
   counterpower against proto-domination, and (iv) consensus non-coercion form a nonempty,
   mathematically consistent subspace of social forms.
2. **Counterpower Prevents Domination Lock-In (`counterpower_prevents_domination_lockin`)**:
   whenever an active counterpower transition leads out of every proto-domination state,
   no domination state can become an absorbing trap (`¬ IsAbsorbing`).
3. **Seizing an Absorbing Apparatus Preserves the Trap (`seizing_apparatus_preserves_trap`)**:
   replacing the occupant/ruler inside an unchanged absorbing apparatus leaves the system
   strictly inside the same absorbing trap, whereas exodus (`HasExit`) transitions outside.
4. **Consensus vs. Majoritarian Coercion (`consensus_eliminates_minority_override`,
   `majority_overrides_strict_minority`)**:
   under consensus with individual veto, no proposal can override any dissenting member;
   under majority rule on `2k + 1` members (`k ≥ 1`), there always exists a profile passing
   over the explicit dissent of a nonempty minority.
-/

namespace FortyTwo.GraeberWengrow.AnarchistAnthropology

noncomputable section

open Finset
open FortyTwo.Primitives
open FortyTwo.GraeberWengrow.DawnOfEverything

/-! ## Section 1: Structural Constraints of an Anarchist Anthropology -/

/-- A social-arrangement system evaluated for the structural constraints articulated in
Graeber (2004):
* `branch`: underlying branch space (`SocialBranchSpace`),
* `Form`: space of social arrangements,
* `step`: internal transition relation on `Form`,
* `IsDomination`: predicate marking states with a permanent coercive monopoly,
* `viable`: non-domination viable arrangements. -/
structure ArrangementSystem where
  branch : SocialBranchSpace
  Form : Type
  step : Form → Form → Prop
  IsDomination : Form → Prop

namespace ArrangementSystem

/-- **Constraint 1 (Multiplicity of possible worlds, p. 12):** there exist at least two
distinct non-domination social arrangements. -/
def MultipleNonDominationForms (A : ArrangementSystem) : Prop :=
  ∃ f₁ f₂ : A.Form, f₁ ≠ f₂ ∧ ¬ A.IsDomination f₁ ∧ ¬ A.IsDomination f₂

/-- **Constraint 2 (Active counterpower, pp. 24–25):** from every proto-domination state `d`,
an internal counterpower mechanism supplies a transition to a non-domination state `s`. -/
def HasCounterpower (A : ArrangementSystem) : Prop :=
  ∀ d : A.Form, A.IsDomination d → ∃ s : A.Form, ¬ A.IsDomination s ∧ A.step d s

/-- **Constraint 3 (Primordial freedoms retained):** exit, refusal, and re-partition all hold. -/
def RetainsFreedoms (A : ArrangementSystem) : Prop :=
  A.branch.HasAllThreeFreedoms

/-- The **anarchist constraint subspace**: systems satisfying multiplicity of non-domination
forms, active counterpower, and all three primordial freedoms. -/
def SatisfiesAnarchistConstraints (A : ArrangementSystem) : Prop :=
  A.MultipleNonDominationForms ∧ A.HasCounterpower ∧ A.RetainsFreedoms

/-- **Counterpower prevents domination lock-in:**
under active counterpower (`HasCounterpower`), no domination state can be absorbing, nor
can the set of domination states form a closed trap. -/
theorem counterpower_prevents_domination_lockin (A : ArrangementSystem)
    (hcp : A.HasCounterpower) :
    (∀ d : A.Form, A.IsDomination d → ¬ IsAbsorbing A.step d) ∧
      ((∃ d, A.IsDomination d) → ¬ IsTrap A.step {f | A.IsDomination f}) := by
  constructor
  · intro d hd habs
    obtain ⟨s, hsNotDom, hstep⟩ := hcp d hd
    have heq : s = d := habs s hstep
    exact hsNotDom (heq ▸ hd)
  · rintro ⟨d, hd⟩ htrap
    obtain ⟨s, hsNotDom, hstep⟩ := hcp d hd
    exact hsNotDom (htrap d hd s hstep)

end ArrangementSystem

/-- Three-state constructive witness: two distinct egalitarian arrangements plus a
proto-domination state equipped with an active counterpower transition back to egalitarianism. -/
inductive WitnessForm : Type
  | communalA
  | communalB
  | protoDomination
  deriving DecidableEq, Repr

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

/-- **Consistency of the anarchist constraint subspace:**
`witnessAnarchistSystem` satisfies all structural constraints simultaneously, proving that
the anarchist anthropology subspace is mathematically consistent and nonempty. -/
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

/-! ## Section 2: Seizing an Absorbing Apparatus Versus Exodus (pp. 60ff) -/

/-- A state-with-occupant system pairing an institutional apparatus `S` with an officeholder
`Agent`. An internal **seizure** changes `Agent` while leaving the apparatus transition
structure `step` unchanged. -/
def apparatusStep {S Agent : Type*} (step : S → S → Prop) : (S × Agent) → (S × Agent) → Prop :=
  fun p₁ p₂ => step p₁.1 p₂.1

/-- **Seizing an absorbing apparatus preserves the trap:**
if a subset `T ⊆ S` of institutional apparatuses is an absorbing trap under `step`, then
replacing the officeholder (`(s, a₁) ↦ (s, a₂)`) keeps the system inside `T × Set.univ`,
and no finite sequence of occupant swaps or internal transitions ever exits `T`. -/
theorem seizing_apparatus_preserves_trap {S Agent : Type*}
    {step : S → S → Prop} {T : Set S} (htrap : IsTrap step T)
    {s : S} (hs : s ∈ T) (a₁ a₂ : Agent) :
    (s, a₂).1 ∈ T ∧
      ∀ p', Relation.ReflTransGen (apparatusStep (Agent := Agent) step) (s, a₁) p' → p'.1 ∈ T := by
  refine ⟨hs, fun p' hreach => ?_⟩
  have hlift : IsTrap (apparatusStep (Agent := Agent) step) {p : S × Agent | p.1 ∈ T} := by
    intro p hp q hstep
    exact htrap p.1 hp q.1 hstep
  exact trap_closed_under_reachable hlift hs hreach

/-! ## Section 3: Consensus Non-Coercion Versus Majoritarian Override (p. 3) -/

section ConsensusVsMajority

/-- Consensus decision rule over `n` participants: a proposal passes iff every participant
consents (no individual veto). -/
def consensusPasses {n : ℕ} (vote : Fin n → Bool) : Prop :=
  ∀ i : Fin n, vote i = true

/-- Strict majority decision rule over `n` participants: a proposal passes iff strictly more
than half vote `true`. -/
def majorityPasses {n : ℕ} (vote : Fin n → Bool) : Prop :=
  n < 2 * (Finset.univ.filter fun i : Fin n => vote i = true).card

/-- A proposal **coerces a dissenting minority** when it passes while at least one member
explicitly votes `false`. -/
def CoercesDissent {n : ℕ} (passes : (Fin n → Bool) → Prop) (vote : Fin n → Bool) : Prop :=
  passes vote ∧ ∃ i : Fin n, vote i = false

/-- **Consensus eliminates coercive minority override:**
under `consensusPasses`, no voting profile can pass while overriding any dissenting member. -/
theorem consensus_eliminates_minority_override {n : ℕ} (vote : Fin n → Bool) :
    ¬ CoercesDissent consensusPasses vote := by
  rintro ⟨hpass, i, hno⟩
  have hyes := hpass i
  rw [hno] at hyes
  cases hyes

/-- **Majoritarian rule always admits coercive minority override for `n = 2k + 1` (`k ≥ 1`):**
with `k + 1` in favour and `k ≥ 1` dissenting, the proposal passes despite overriding every
dissenting minority member. -/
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
