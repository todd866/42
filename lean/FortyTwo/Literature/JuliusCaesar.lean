/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import FortyTwo.Primitives
import Anthro.Power.ReverseDominance

/-!
# *Julius Caesar*: the Conspiracy as a Minimal Winning Coalition

**THESIS (`juliusCaesarConjecture`, tagged `ClaimStatus.conjecture`):** the reading below is a thesis; each cited theorem is PROVED or BRIDGE only in the model it states, as labelled. Reading the conspiracy of Acts I–III as the
reverse-dominance coalition of `Anthro.Power.ReverseDominance`: a would-be dominant (Caesar,
who *"doth bestride the narrow world / Like a Colossus"*) is checked only if enough of his
peers join a coalition whose summed strength exceeds his. The players are persons: Cassius,
Brutus, Casca, Cinna and the rest, not "the Senate".

## What the formal model proves

1. **Every member of a minimal coalition is pivotal (`cassius_needs_brutus`).** A coalition
   of exactly `kmin` members wins and loses if any one member leaves (PROVED, cf.
   `kmin_pivotal`). Reading this as Cassius needing Brutus (THESIS) is why *"Et tu, Brute?"*
   can name the member whose defection decided the outcome.
2. **A stable conspiracy is no larger than it must be (`stable_conspiracy_is_minimal`).**
   Any stable winning coalition has exactly `kmin` members: a member who is not pivotal would
   do better to stay out (PROVED, cf. `stable_winning_eq_kmin`). Brutus's refusal to recruit
   Cicero fits this (THESIS).
3. **Doing nothing is also stable (`doing_nothing_is_also_stable`).** When at least two
   members are needed, the empty coalition is an equilibrium of the participation game: no one
   starts alone (PROVED, cf. `empty_coalition_stable`; `two_equilibria` states that both a
   minimal winning coalition and the empty coalition are stable). That Cassius's recruiting,
   including the forged letters, moves the senators from one equilibrium to the other is THESIS:
   no theorem here has recruitment or letters in it.
4. **When a conspiracy can exist (`conspiracy_exists_iff`).** A stable winning coalition exists
   iff `kmin ≤ n` and the cost of joining is at most the loss from being dominated (PROVED,
   cf. `stable_winning_iff`).

## Where the formal reading stops

The coalition model ends at the assassination; the play turns on what follows. Antony's
funeral speech and Caesar's will (*"To every Roman citizen he gives, / To every several man,
seventy-five drachmas"*) move the crowd, enlarging the set of people whose support decides who
rules. That is selectorate theory (a ruler secure in a small winning coalition becomes
vulnerable when the selectorate that matters grows and a challenger can pay it), which this
module states as a NAMED PREMISE in prose and does not prove. The model also leaves out
Brutus's inner division, the portents, Portia, and the ghost at Philippi.
-/

namespace FortyTwo.Literature.JuliusCaesar

noncomputable section

open FortyTwo.Primitives
open Unification.Anthro.Power.ReverseDominance

/-- Epistemic tag: identifying the conspiracy with a reverse-dominance coalition is a
conjecture. -/
def juliusCaesarConjecture : ClaimStatus := .conjecture

/-- **Cassius needs Brutus:** a coalition of exactly `kmin E e` members of strength `e` beats a
dominant of strength `E`, and one member fewer does not (`kmin_pivotal`). -/
theorem cassius_needs_brutus {E e : ℝ} (hE : 0 ≤ E) (he : 0 < e) :
    Winning E e (kmin E e) ∧ ¬ Winning E e (kmin E e - 1) :=
  kmin_pivotal hE he

/-- **A stable conspiracy is minimal:** with positive joining cost, every stable winning
coalition has exactly `kmin` members (`stable_winning_eq_kmin`). -/
theorem stable_conspiracy_is_minimal (p : Params) (hE : 0 ≤ p.E) (he : 0 < p.e) (hc : 0 < p.c)
    {k : ℕ} (hw : Winning p.E p.e k) (hs : Stable p k) : k = kmin p.E p.e :=
  stable_winning_eq_kmin p hE he hc hw hs

/-- **Doing nothing is also stable:** if at least two conspirators are needed, the empty
coalition is stable (`empty_coalition_stable`). -/
theorem doing_nothing_is_also_stable (p : Params) (hE : 0 ≤ p.E) (he : 0 < p.e) (hc : 0 ≤ p.c)
    (h2 : 2 ≤ kmin p.E p.e) : Stable p 0 :=
  empty_coalition_stable p hE he hc h2

/-- **When a conspiracy can exist:** a stable winning coalition exists iff `kmin ≤ n` and
`c ≤ g` (`stable_winning_iff`). -/
theorem conspiracy_exists_iff (p : Params) (hE : 0 ≤ p.E) (he : 0 < p.e) (hc : 0 < p.c) :
    (∃ k, Winning p.E p.e k ∧ Stable p k) ↔ kmin p.E p.e ≤ p.n ∧ p.c ≤ p.g :=
  stable_winning_iff p hE he hc

/-- **Two equilibria, one decided by recruiting:** when a conspiracy can exist and needs at
least two members, both the empty coalition and a minimal winning coalition are stable, and
the winning one has exactly `kmin` members. -/
theorem two_equilibria (p : Params) (hE : 0 ≤ p.E) (he : 0 < p.e) (hc : 0 < p.c)
    (h2 : 2 ≤ kmin p.E p.e) (hn : kmin p.E p.e ≤ p.n) (hcg : p.c ≤ p.g) :
    Stable p 0 ∧ ∃ k, Winning p.E p.e k ∧ Stable p k ∧ k = kmin p.E p.e := by
  refine ⟨doing_nothing_is_also_stable p hE he hc.le h2, ?_⟩
  obtain ⟨k, hw, hs⟩ := (conspiracy_exists_iff p hE he hc).mpr ⟨hn, hcg⟩
  exact ⟨k, hw, hs, stable_conspiracy_is_minimal p hE he hc hw hs⟩

end

end FortyTwo.Literature.JuliusCaesar
