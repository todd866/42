/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import FortyTwo.Primitives
import FortyTwo.Economics.Matching
import Anthro.Demography.MarriagePayments
import Anthro.Mating.Secretary

/-!
# Jane Austen, *Pride and Prejudice*: a Marriage Market with Men Proposing

**THESIS (`prideAndPrejudiceConjecture`, tagged `ClaimStatus.conjecture`):** the reading below is a thesis; each cited theorem is PROVED or BRIDGE only in the model it states, as labelled. Reading the Meryton and Longbourn marriage
market through two landed modules that model two different markets. Courtship in the novel
runs one way: men propose, women accept or refuse, and a refused proposal can be renewed or
redirected (Mr. Collins proposes to Elizabeth, then to Charlotte Lucas within three days; Darcy
proposes twice). That is the deferred-acceptance procedure of `FortyTwo.Economics.Matching`,
with men as proposers, which needs equally many men and women. Separately, the neighbourhood has
more daughters of small fortune than eligible men (*"It is a truth universally
acknowledged..."*), the scarce-positions case of `Anthro.Demography.MarriagePayments`, in which
the bride's side pays. The matching model has no scarcity, and the payment model has no
deferred acceptance; they are not one market.

## What the formal model proves

1. **A stable set of marriages exists (`a_stable_set_of_marriages_exists`).** BRIDGE (Gale and
   Shapley 1962), with equally many men and women and strict preferences: the
   deferred-acceptance outcome is stable, so no man and woman both prefer each other to their
   partners.
2. **Proposing pays (`proposers_get_their_best_stable_partner`,
   `receivers_get_their_worst_stable_partner`).** BRIDGE (Gale and Shapley 1962; McVitie and
   Wilson 1971 [verify]), same market: when men propose, every man gets his best partner among
   all stable matchings and every woman her worst. That Elizabeth's two refusals are the
   receiver's only defence is THESIS; nothing here proves it.
3. **Scarce husbands mean the bride's side pays (`scarce_husbands_dowry`,
   `wickham_takes_the_whole_surplus`).** PROVED (cf. `dowry_iff`,
   `stable_of_scarce_positions`), in the separate payment market: with positive surpluses, a
   stable payment exists and every stable payment is a dowry iff positions are fewer than women
   seeking marriage (`M.D < M.S`), and then the stable payment is exactly `-S_f`, the bride's
   side's whole surplus. Reading Mr. Bennet's *"Wickham's a fool if he takes her with a farthing
   less than ten thousand pounds"* (Ch. XLIX) as that payment is THESIS.

## Where the formal reading stops

Gale–Shapley assumes complete, fixed, strict rankings known to each person; the novel is about
rankings that change as Elizabeth and Darcy learn what they mistook (*pride* and *prejudice*).
The marriage-payment model treats partners as interchangeable; Wickham is not. Charlotte
Lucas's acceptance of Mr. Collins (Ch. XXII) is read through the secretary problem of
`Anthro.Mating.Secretary` (`the_best_cutoff_rule`, BRIDGE, Lindley 1961 [verify], given the
NAMED PREMISE that `P n m` is the success probability of the rule, whose derivation is not
formalised): among rules that pass over the first `m` suitors and then accept the first who
beats them all, the cutoff `m*` is optimal. That at twenty-seven Charlotte reads her
observation period as spent is THESIS. The model assumes she can rank
suitors only against each other and values nothing but the best; her *"comfortable home"* is
a different objective, so the reading is loose. One pairing is stated as a NAMED PREMISE in
prose, because the landed `Anthro.Mating.Assortative` module models the inflation of heritable
variance and not matching on rank: Lady Catherine's objection (*"Are the shades of Pemberley to be thus polluted?"*) as a claim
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

/-- BRIDGE (Gale and Shapley 1962). **A stable set of marriages exists:** with equally many men
and women (`Men ≃ Women`), the men-proposing deferred-acceptance matching is stable
(`daMatching_stable`, `exists_stable_matching`). -/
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

/-- PROVED (cf. `dowry_iff`). **Scarce husbands mean the bride's side pays:** with positive surpluses, every stable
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

/-- BRIDGE (Lindley 1961 [verify]), given the NAMED PREMISE that `P` is the success probability
of the cutoff rule. **The best cutoff rule:** with `n ≥ 2` suitors in sequence, passing over the first
`mstar n` and then taking the first who beats them all succeeds at least as often as any other
cutoff `m ≤ n - 1` (`Anthro.Mating.Secretary.mstar_isMax`). -/
theorem the_best_cutoff_rule {n : ℕ} (hn : 2 ≤ n) {m : ℕ} (hm : m ≤ n - 1) :
    Anthro.Mating.Secretary.P n m ≤ Anthro.Mating.Secretary.P n (Anthro.Mating.Secretary.mstar n) :=
  Anthro.Mating.Secretary.mstar_isMax hn hm

end

end FortyTwo.Literature.PrideAndPrejudice
