/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import FortyTwo.Primitives
import Signalling.Games.GrimTrigger
import Anthro.Honour.HostMeal
import Anthro.Honour.Compensation

/-!
# Homer, *Odyssey*: Xenia and the Suitors' Missing Continuation Stake

**THESIS (`odysseyConjecture`, tagged `ClaimStatus.conjecture`):** the reading below is a thesis; each cited theorem is PROVED or BRIDGE only in the model it states, as labelled. Reading *xenia*, the host–guest code, as a repeated
exchange kept honest by the prospect of future dealings, and the suitors in Ithaca as guests
who break it because they believe the host will never return (*"Ye dogs, ye said in your
hearts that I should never more come home"*, Book XXII). The repeated exchange is the
prisoner's dilemma of `Signalling.Games.GrimTrigger`; the suitors' discount factor `δ` is read
as the weight they put on a future in which Odysseus is home to settle accounts.

## What the formal model proves

1. **No expected return, no code (`suitors_without_stake_break_the_code`).** If the suitors'
   weight on the future is below `(T - R)/(T - P)`, grim trigger is not a subgame-perfect
   equilibrium: keeping the code is not a best reply, and the suitors devour *"the livelihood of
   another without atonement"* (Book I).
2. **A believed-dead host gives no stake at all (`believed_dead_host_code_fails`).** At `δ = 0`
   the code fails for every prisoner's-dilemma payoff ordering.
3. **The same guests keep the code when they expect him home (`expected_return_sustains_code`).**
   At `δ ≥ (T - R)/(T - P)` grim trigger is subgame perfect. Telemachus's line in Book I, that
   the suitors would pray for swifter feet if they saw him return, says the same thing.
4. **Raising the weight on the future preserves the code (`code_threshold_monotone`).** PROVED:
   any weight on the future above one that sustains the code also sustains it.
5. **A guest with no stake in the host's good opinion takes the most (`stakeless_guest_takes_the_most`).**
   In the host-meal model of `Anthro.Honour.HostMeal`, a guest who gains nothing from being
   thought considerate (`V = 0`) does best by ordering the most the table offers, whatever
   threshold the host uses.
6. **A payment below the value of retaliation never settles
   (`payment_below_retaliation_value_never_settles`).** PROVED (cf. `settles_iff`, in
   `Anthro.Honour.Compensation`): a payment settles a killing only if it is at least what
   retaliation is worth to the victim's side. That Eurymachus's offer of twenty oxen is below
   that value is a NAMED PREMISE (the poem gives no value for it).

## Where the formal reading stops

Grim trigger is a symmetric two-player game with equal stakes; *xenia* is asymmetric (host and
guest), enforced by Zeus Xenios as a third party (Book IX, Book XIV) and by gods who walk the
earth as strangers (Book XVII). The model's punishment is the end of cooperation; the
*Odyssey*'s is the slaughter of Book XXII, which Eurymachus tries to buy off with *"atonement of
twenty oxen worth"* and Odysseus refuses. The reading takes no view on Athene's role, Penelope's
web, or the poem's own tension between hospitality and revenge. The host-meal model
measures a guest's restraint at one meal; the suitors' years of feasting are read as its
limiting case.
-/

namespace FortyTwo.Literature.Odyssey

noncomputable section

open FortyTwo.Primitives
open Unification.Signalling.GameTheory.GrimTrigger

/-- Epistemic tag: identifying *xenia* with a grim-trigger repeated game is a conjecture. -/
def odysseyConjecture : ClaimStatus := .conjecture

/-- **The suitors break the code when they expect no return:** with `S < P < R < T` and a weight
on the future `δ < (T - R)/(T - P)`, grim trigger against grim trigger is not subgame perfect
(`grim_isSPE_iff`). -/
theorem suitors_without_stake_break_the_code {δ T R P S : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hSP : S < P) (hPR : P < R) (hRT : R < T) (hlow : δ < (T - R) / (T - P)) :
    ¬ IsSPE T R P S δ grim grim := by
  rw [grim_isSPE_iff hδ0 hδ1 hSP hPR hRT, not_le]
  exact hlow

/-- **A host believed dead gives no stake:** at `δ = 0` the code fails for every
prisoner's-dilemma ordering, because `(T - R)/(T - P) > 0`. -/
theorem believed_dead_host_code_fails {T R P S : ℝ} (hSP : S < P) (hPR : P < R) (hRT : R < T) :
    ¬ IsSPE T R P S 0 grim grim := by
  apply suitors_without_stake_break_the_code le_rfl one_pos hSP hPR hRT
  apply div_pos <;> linarith

/-- **Guests who expect the host home keep the code:** at `δ ≥ (T - R)/(T - P)` grim trigger is
subgame perfect (`grim_isSPE_iff`). -/
theorem expected_return_sustains_code {δ T R P S : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hSP : S < P) (hPR : P < R) (hRT : R < T) (hhigh : (T - R) / (T - P) ≤ δ) :
    IsSPE T R P S δ grim grim :=
  (grim_isSPE_iff hδ0 hδ1 hSP hPR hRT).mpr hhigh

/-- PROVED. **Raising the weight on the future never breaks the code:** if the code holds at `δ`
it holds at every `δ' ∈ [δ, 1)`. -/
theorem code_threshold_monotone {δ δ' T R P S : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hδδ' : δ ≤ δ') (hδ'1 : δ' < 1) (hSP : S < P) (hPR : P < R) (hRT : R < T)
    (h : IsSPE T R P S δ grim grim) : IsSPE T R P S δ' grim grim := by
  rw [grim_isSPE_iff hδ0 hδ1 hSP hPR hRT] at h
  exact expected_return_sustains_code (hδ0.trans hδδ') hδ'1 hSP hPR hRT (h.trans hδδ')

/-- **Book I and Book XXII in one statement:** the same payoffs give a broken code when the
suitors believe Odysseus dead (`δ = 0`) and a kept code when they put weight
`δ ≥ (T - R)/(T - P)` on his return. -/
theorem suitors_code_turns_on_belief {δ T R P S : ℝ} (hδ1 : δ < 1) (hSP : S < P) (hPR : P < R)
    (hRT : R < T) (hhigh : (T - R) / (T - P) ≤ δ) :
    ¬ IsSPE T R P S 0 grim grim ∧ IsSPE T R P S δ grim grim := by
  have hpos : 0 ≤ (T - R) / (T - P) := by apply div_nonneg <;> linarith
  exact ⟨believed_dead_host_code_fails hSP hPR hRT,
    expected_return_sustains_code (hpos.trans hhigh) hδ1 hSP hPR hRT hhigh⟩

/-- **A guest with no stake takes the most:** in the host-meal model with no value placed on
being thought considerate (`V = 0`), an order of `X` is at least as good as any order in
`[0, X]`, whatever threshold `x̄` the host uses (`Anthro.Honour.HostMeal.payoff`). -/
theorem stakeless_guest_takes_the_most {vE X xbar x : ℝ} (hE : 0 ≤ vE) (hx : x ≤ X) :
    Unification.Anthro.Honour.HostMeal.payoff vE 0 xbar x ≤
      Unification.Anthro.Honour.HostMeal.payoff vE 0 xbar X := by
  unfold Unification.Anthro.Honour.HostMeal.payoff
  simp only [ite_self, add_zero]
  exact mul_le_mul_of_nonneg_left hx hE

/-- PROVED (cf. `Anthro.Honour.Compensation.settles_iff`). A payment `t` below the value `R` of
retaliation to the victim's side is never a settlement, whatever the feud would cost the
offender's side. No oxen appear in the statement; the offer's size is a NAMED PREMISE. -/
theorem payment_below_retaliation_value_never_settles {R F t : ℝ} (ht : t < R) :
    ¬ Unification.Anthro.Honour.Compensation.Settles R F t := by
  rw [Unification.Anthro.Honour.Compensation.settles_iff]
  exact fun h => absurd h.1 (not_le.2 ht)

end

end FortyTwo.Literature.Odyssey
