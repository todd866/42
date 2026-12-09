/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import FortyTwo.Primitives
import FortyTwo.Economics.Matching
import Anthro.Demography.MarriagePayments

/-!
# Jane Austen, *Pride and Prejudice*: a Marriage Market with Men Proposing

**CONJECTURE (`prideAndPrejudiceConjecture`):** Reading the Meryton and Longbourn marriage
market through two landed modules. Courtship in the novel runs one way: men propose, women
accept or refuse, and a refused proposal can be renewed or redirected (Mr. Collins proposes to
Elizabeth, then to Charlotte Lucas within three days; Darcy proposes twice). That is the
deferred-acceptance procedure of `FortyTwo.Economics.Matching`, with men as proposers. And the
neighbourhood has more daughters of small fortune than eligible men (*"It is a truth
universally acknowledged..."*), the scarce-positions case of
`Anthro.Demography.MarriagePayments`, in which the bride's side pays.

## What the formal model proves

1. **A stable set of marriages exists (`a_stable_set_of_marriages_exists`).** With equal
   numbers on each side and strict preferences, the deferred-acceptance outcome is stable: no
   man and woman both prefer each other to their partners.
2. **Proposing pays (`proposers_get_their_best_stable_partner`,
   `receivers_get_their_worst_stable_partner`).** When men propose, every man gets his best
   partner among all stable matchings and every woman her worst. Elizabeth's two refusals are
   the receiver's only defence in this procedure: refusing an acceptable offer to keep a better
   one possible.
3. **Scarce husbands mean the bride's side pays (`scarce_husbands_dowry`,
   `wickham_takes_the_whole_surplus`).** If women seeking marriage outnumber positions, every
   stable payment is a dowry, and the stable payment is exactly the bride's side's whole
   surplus. Mr. Bennet's *"Wickham's a fool if he takes her with a farthing less than ten
   thousand pounds"* (Ch. XLIX) is that payment, made in secret by Darcy.

## Where the formal reading stops

Gale–Shapley assumes complete, fixed, strict rankings known to each person; the novel is about
rankings that change as Elizabeth and Darcy learn what they mistook (*pride* and *prejudice*).
The marriage-payment model treats partners as interchangeable; Wickham is not. Two of the
task's pairings rest on modules not used here and are stated as NAMED PREMISES in prose:
Charlotte Lucas's acceptance of Mr. Collins as an optimal-stopping decision (at twenty-seven,
with a short remaining horizon, accepting a secure offer beats waiting; Ch. XXII), and
Lady Catherine's objection (*"Are the shades of Pemberley to be thus polluted?"*) as a claim
about assortative matching on rank, which Elizabeth answers by naming a different rank
coordinate (*"He is a gentleman; I am a gentleman's daughter; so far we are equal"*, Ch. LVI).
Austen's irony, the comedy of Mr. Collins and Mrs. Bennet, and the free indirect style are
outside both models.
-/

namespace FortyTwo.Literature.PrideAndPrejudice

noncomputable section

open FortyTwo.Primitives
open FortyTwo.Economics.Matching
open Anthro.Demography.MarriagePayments

/-- Epistemic tag: identifying the novel's courtship with men-proposing deferred acceptance
and a scarce-positions marriage-payment market is a conjecture. -/
def prideAndPrejudiceConjecture : ClaimStatus := .conjecture

section Matching

variable {Men Women : Type*} [Fintype Men] [Fintype Women] [DecidableEq Men]
  [DecidableEq Women] (P : Market Men Women)

/-- **A stable set of marriages exists:** the men-proposing deferred-acceptance matching is
stable (`daMatching_stable`, `exists_stable_matching`). -/
theorem a_stable_set_of_marriages_exists : P.Stable P.daMatching ∧ ∃ μ, P.Stable μ :=
  ⟨P.daMatching_stable, P.exists_stable_matching⟩

/-- **Proposing pays:** in every stable matching `ν`, each man's partner is ranked by him no
higher than his men-proposing deferred-acceptance partner (`daMatching_proposer_optimal`). -/
theorem proposers_get_their_best_stable_partner (ν : Men ≃ Women) (hν : P.Stable ν) (m : Men) :
    P.rankM m (P.daMatching m) ≤ P.rankM m (ν m) :=
  P.daMatching_proposer_optimal ν hν m

/-- **Receiving costs:** in every stable matching `ν`, each woman ranks her `ν`-partner at least
as high as her men-proposing deferred-acceptance partner (`daMatching_receiver_pessimal`). -/
theorem receivers_get_their_worst_stable_partner (ν : Men ≃ Women) (hν : P.Stable ν)
    (w : Women) : P.rankW w (ν.symm w) ≤ P.rankW w (P.daMatching.symm w) :=
  P.daMatching_receiver_pessimal ν hν w

end Matching

/-- **Scarce husbands mean the bride's side pays:** with positive surpluses, every stable
payment is a dowry (and one exists) iff positions are fewer than women seeking marriage
(`dowry_iff`). -/
theorem scarce_husbands_dowry (M : Anthro.Demography.MarriagePayments.Market) (hm : 0 < M.Sm)
    (hf : 0 < M.Sf) :
    ((∃ t, Stable M t) ∧ ∀ t, Stable M t → t < 0) ↔ M.D < M.S :=
  dowry_iff M hm hf

/-- **Wickham takes the whole surplus:** when positions are scarce, the stable payment is
exactly `-S_f`: the bride's side pays all it gains from the marriage
(`stable_of_scarce_positions`). -/
theorem wickham_takes_the_whole_surplus (M : Anthro.Demography.MarriagePayments.Market)
    (h : M.D < M.S) (hm : 0 < M.Sm) (hf : 0 < M.Sf) (t : ℝ) :
    Stable M t ↔ t = -M.Sf :=
  stable_of_scarce_positions M h hm hf t

end

end FortyTwo.Literature.PrideAndPrejudice
