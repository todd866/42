/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Basic.Real.Basic

/-!
# Submission after defeat as an evolutionarily stable strategy, stylised

Price, Sloman, Gardner, Gilbert & Rohde (1994, *The social competition hypothesis of
depression*, British Journal of Psychiatry 164, 309–315 [verify]); Gilbert & Allan (1998,
*The role of defeat and entrapment (arrested flight) in depression: an exploration of an
evolutionary view*, Psychological Medicine 28, 585–598 [verify]); Maynard Smith & Price (1973,
*The logic of … conflict* [title abridged], Nature 246, 15–18 [verify]) for the stability
criterion. Contests are between people.

## Model (DEFINITION)

Two people contest a resource worth `V`. A first round picks a provisional winner, each side
with probability `1/2`. Then:

* the provisional **loser** either **displays** submission or **persists**. Persisting means
  escalation: both pay `C` and each then wins the resource with probability `1/2`, whatever
  the winner intended;
* after a display, the provisional **winner** either **respects** it (takes `V`; the loser pays
  the display cost `c`) or **attacks** anyway (takes `V`, gains a further `g` from damaging a
  rival, pays `a` for the attack; the loser pays `c` plus an injury `H`).

A strategy says what a person does in each role: a pair (move as loser, move as winner). The
payoff of `s` against `s'` is the average of `s` as winner against `s'` as loser and `s` as
loser against `s'` as winner. Only pure mutant strategies are tested.

## Main results

* `strictNash_DR_iff` (PROVED): display-and-respect is a strict Nash equilibrium iff `g < a`
  (attacking a displayer does not pay) and `V < 2 (C − c)` (escalating costs the loser more
  than half the prize, net of the display cost).
* `DR_isESS` (PROVED): under those two conditions it is evolutionarily stable.
* `DR_not_ESS_of_attack_pays`, `DR_not_ESS_of_cheap_fight` (PROVED): if either strict
  inequality is reversed, it is not.
* `strictNash_DA_iff` (PROVED): where displays are attacked, display-and-attack is a strict
  Nash equilibrium iff `a < g` and `V < 2 (C − c − H)`: the display survives only if the injury
  it invites is small.
* `persist_not_ESS` (PROVED): no strategy that persists after a loss is evolutionarily stable
  in this model, because against persisters the winner's move never matters.
-/

namespace Anthro.Mind.SocialRank

/-- DEFINITION. The provisional loser's move. -/
inductive LoserMove
  | display
  | persist
  deriving DecidableEq

/-- DEFINITION. The provisional winner's move after a display. -/
inductive WinnerMove
  | respect
  | attack
  deriving DecidableEq

open LoserMove WinnerMove

/-- DEFINITION. A strategy: the move as loser and the move as winner. -/
abbrev Strat := LoserMove × WinnerMove

/-- DEFINITION. Cost and benefit parameters. -/
structure Params where
  /-- Value of the resource. -/
  V : ℝ
  /-- Escalation cost to each side. -/
  C : ℝ
  /-- Cost of a submission display to the loser. -/
  c : ℝ
  /-- Extra gain to a winner who attacks a displayer. -/
  g : ℝ
  /-- Cost to the winner of that attack. -/
  a : ℝ
  /-- Injury to a displayer who is attacked. -/
  H : ℝ

variable (P : Params)

/-- DEFINITION. Payoff as provisional winner, given own winner move and the opponent's loser
move. -/
noncomputable def win : WinnerMove → LoserMove → ℝ
  | _, persist => P.V / 2 - P.C
  | respect, display => P.V
  | attack, display => P.V + P.g - P.a

/-- DEFINITION. Payoff as provisional loser, given own loser move and the opponent's winner
move. -/
noncomputable def lose : LoserMove → WinnerMove → ℝ
  | persist, _ => P.V / 2 - P.C
  | display, respect => -P.c
  | display, attack => -P.c - P.H

/-- DEFINITION. Expected payoff of strategy `s` against `s'`. -/
noncomputable def E (s s' : Strat) : ℝ := (win P s.2 s'.1 + lose P s.1 s'.2) / 2

/-- DEFINITION. Strict Nash: every other pure strategy does strictly worse against `s`. -/
def StrictNash (s : Strat) : Prop := ∀ t, t ≠ s → E P t s < E P s s

/-- DEFINITION. Evolutionary stability against pure mutants (Maynard Smith & Price). -/
def IsESS (s : Strat) : Prop :=
  ∀ t, t ≠ s → E P t s < E P s s ∨ (E P t s = E P s s ∧ E P t t < E P s t)

/-- PROVED (helper). A strict Nash strategy is evolutionarily stable. -/
theorem StrictNash.isESS {s : Strat} (h : StrictNash P s) : IsESS P s :=
  fun t ht => Or.inl (h t ht)

/-- PROVED. Display-and-respect is strict Nash iff `g < a` and `V < 2 (C − c)`. -/
theorem strictNash_DR_iff :
    StrictNash P (display, respect) ↔ P.g < P.a ∧ P.V < 2 * (P.C - P.c) := by
  constructor
  · intro h
    have h1 := h (display, attack) (by decide)
    have h2 := h (persist, respect) (by decide)
    simp only [E, win, lose] at h1 h2
    constructor <;> linarith
  · rintro ⟨hg, hV⟩ ⟨l, w⟩ ht
    cases l <;> cases w <;> simp only [E, win, lose] <;>
      first | (exfalso; exact ht rfl) | linarith

/-- PROVED. Under `g < a` and `V < 2 (C − c)`, display-and-respect is evolutionarily stable. -/
theorem DR_isESS (hg : P.g < P.a) (hV : P.V < 2 * (P.C - P.c)) :
    IsESS P (display, respect) :=
  ((strictNash_DR_iff P).mpr ⟨hg, hV⟩).isESS

/-- PROVED. If attacking a displayer pays (`a < g`), display-and-respect is not stable. -/
theorem DR_not_ESS_of_attack_pays (hg : P.a < P.g) : ¬ IsESS P (display, respect) := by
  intro h
  rcases h (display, attack) (by decide) with h1 | ⟨h1, _⟩ <;>
    simp only [E, win, lose] at h1 <;> linarith

/-- PROVED. If escalation is cheap (`2 (C − c) < V`), display-and-respect is not stable. -/
theorem DR_not_ESS_of_cheap_fight (hV : 2 * (P.C - P.c) < P.V) :
    ¬ IsESS P (display, respect) := by
  intro h
  rcases h (persist, respect) (by decide) with h1 | ⟨h1, _⟩ <;>
    simp only [E, win, lose] at h1 <;> linarith

/-- PROVED. Display-and-attack is strict Nash iff `a < g` and `V < 2 (C − c − H)`. -/
theorem strictNash_DA_iff :
    StrictNash P (display, attack) ↔ P.a < P.g ∧ P.V < 2 * (P.C - P.c - P.H) := by
  constructor
  · intro h
    have h1 := h (display, respect) (by decide)
    have h2 := h (persist, attack) (by decide)
    simp only [E, win, lose] at h1 h2
    constructor <;> linarith
  · rintro ⟨hg, hV⟩ ⟨l, w⟩ ht
    cases l <;> cases w <;> simp only [E, win, lose] <;>
      first | (exfalso; exact ht rfl) | linarith

/-- PROVED. No strategy that persists after a loss is evolutionarily stable: the mutant that
differs only in its winner move earns exactly the same against everyone here. -/
theorem persist_not_ESS (w : WinnerMove) : ¬ IsESS P (persist, w) := by
  intro h
  cases w
  · rcases h (persist, attack) (by decide) with h1 | ⟨_, h1⟩ <;>
      simp only [E, win, lose] at h1 <;> linarith
  · rcases h (persist, respect) (by decide) with h1 | ⟨_, h1⟩ <;>
      simp only [E, win, lose] at h1 <;> linarith

end Anthro.Mind.SocialRank
