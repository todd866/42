/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import FortyTwo.GraeberWengrow.Debt

/-!
# Charles Dickens, *Great Expectations*: the Gift that Cannot be Returned

**THESIS (`greatExpectationsConjecture`, tagged `ClaimStatus.conjecture`):** the reading below is a thesis; each cited theorem is PROVED or BRIDGE only in the model it states, as labelled. Reading Magwitch's hidden gift to Pip through
the record logics of `FortyTwo.GraeberWengrow.Debt`. A gift met with a counter-gift closes the
account, and both parties are free to walk away (exchange); a gift that builds precedent and
cannot be cancelled binds the recipient (hierarchy). Jaggers's condition (*"the name of the
person who is your liberal benefactor remains a profound secret"*, Ch. XVIII) keeps Pip from
making any return, and when Magwitch reveals himself (*"I've made a gentleman on you! It's me wot
has done it!"*, Ch. XXXIX) he burns the two one-pound notes Pip offers in repayment.

## What the formal model proves

1. **An exchange can always be closed (`an_exchange_can_be_closed`).** In an exchange ledger,
   for any open balance between two people there is a counter-transfer that brings it to zero.
   That is what Pip attempts with the notes.
2. **A record that only grows cannot be closed
   (`an_obligation_that_only_grows_cannot_be_closed`).** PROVED (cf.
   `right_reducibility_to_zero_incompatible_with_monotone_weight`): in a record algebra whose
   zero has weight `0` and in which no operation lowers weight, if some record has positive
   weight then not every record can be reduced to zero. That the obligation Magwitch's gift
   creates in his own account of it (*"I lived rough, that you should live smooth"*) is of this
   kind is THESIS.
3. **Each act of giving adds to the record (`each_gift_adds_precedent`).** In a hierarchy
   ledger, recording another gift from giver to recipient never lowers any entry.
4. **Money cannot name what is owed (`money_cannot_name_the_debt`).** Pricing an obligation of
   two or more dimensions by one number always merges distinct obligations: there are two
   different debts with the same cash value. Two pounds repay a sum; they do not repay years of
   a transported man's labour, given in return for a file and some food on the marshes.

## Where the formal reading stops

The ledgers are static; the novel is about Pip learning that his debts to Joe and Biddy, which
keep no account, mattered more than his expectations. The model does not capture shame at
Magwitch's coarseness, the Miss Havisham plot that Pip mistook for his benefactor, or the
change in Pip as he cares for Magwitch in his last weeks. Mauss's gift exchange (a return that is unequal keeps the relationship open, and a gift that
cannot be returned subordinates the recipient), is stated here as a NAMED PREMISE in prose
until the gift-exchange module is available.
-/

namespace FortyTwo.Literature.GreatExpectations

noncomputable section

open FortyTwo.Primitives
open FortyTwo.GraeberWengrow.Debt

/-- Epistemic tag: identifying Magwitch's gift with a hierarchy-type record is a
conjecture. -/
def greatExpectationsConjecture : ClaimStatus := .conjecture

/-- **An exchange can always be closed:** for any open balance between two different people
there is a counter-transfer that brings both entries to zero (`exchange_closure_exists`). -/
theorem an_exchange_can_be_closed {α : Type*} [DecidableEq α] (L : ExchangeLedger α) {pip magwitch : α}
    (h : pip ≠ magwitch) :
    ∃ δ : ℤ, (L.transfer pip magwitch δ).bal pip magwitch = 0 ∧
      (L.transfer pip magwitch δ).bal magwitch pip = 0 :=
  L.exchange_closure_exists h

/-- PROVED. **An obligation that only grows cannot be closed:** in a record algebra with
`weight zero = 0` in which no operation lowers the weight, if some record has positive weight
then it is not the case that every record can be reduced to zero
(`right_reducibility_to_zero_incompatible_with_monotone_weight`). -/
theorem an_obligation_that_only_grows_cannot_be_closed {R : Type*} (op : R → R → R) (zero : R)
    (weight : R → ℕ) (hzero : weight zero = 0) (hmono : ∀ r δ : R, weight r ≤ weight (op r δ))
    {r : R} (hr : 0 < weight r) : ¬ ∀ r : R, ∃ δ : R, op r δ = zero := fun hred =>
  right_reducibility_to_zero_incompatible_with_monotone_weight op zero weight hzero hred hmono
    ⟨r, hr⟩

/-- **Each gift adds to the record:** recording another act from giver to recipient never
lowers any entry of a hierarchy ledger (`hierarchy_precedent_monotone`). -/
theorem each_gift_adds_precedent {α : Type*} [DecidableEq α] (H : HierarchyLedger α)
    (giver recipient x y : α) :
    H.precedents x y ≤ (H.addPrecedent giver recipient).precedents x y :=
  H.hierarchy_precedent_monotone giver recipient x y

/-- **Money cannot name the debt:** for an obligation with `d ≥ 2` dimensions and any pricing,
two different obligations carry the same cash value
(`quantification_merges_distinct_obligations`). -/
theorem money_cannot_name_the_debt {d : ℕ} (hd : 2 ≤ d) (price : Fin d → ℝ) :
    ∃ x y : OpenObligation d, x ≠ y ∧ quantifyDebt price x = quantifyDebt price y :=
  quantification_merges_distinct_obligations hd price

end

end FortyTwo.Literature.GreatExpectations
