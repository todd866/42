/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import FortyTwo.Primitives
import Signalling.Games.GrimTrigger

/-!
# Homer, *Odyssey*: Xenia and the Suitors' Missing Continuation Stake

**CONJECTURE (`odysseyConjecture`):** Reading *xenia*, the host–guest code, as a repeated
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
4. **Raising the stake restores the code (`code_threshold_monotone`).** Any weight on the
   future above one that sustains the code also sustains it.

## Where the formal reading stops

Grim trigger is a symmetric two-player game with equal stakes; *xenia* is asymmetric (host and
guest), enforced by Zeus Xenios as a third party (Book IX, Book XIV) and by gods who walk the
earth as strangers (Book XVII). The model's punishment is the end of cooperation; the
*Odyssey*'s is the slaughter of Book XXII, which Eurymachus tries to buy off with *"atonement of
twenty oxen worth"* and Odysseus refuses. The reading takes no view on Athene's role, Penelope's
web, or the poem's own tension between hospitality and revenge. The task's preferred pairing,
the host-meal status code (a guest with no continuation stake has no reason to restrain his
order), is stated here only as a named premise until that module is available.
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

/-- **Raising the stake never breaks the code:** if the code holds at `δ` it holds at every
`δ' ∈ [δ, 1)`. -/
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

end

end FortyTwo.Literature.Odyssey
