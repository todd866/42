/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option linter.unusedSectionVars false

/-!
# Indirect reciprocity: image scoring, standing, and justified refusal

A donor meets a recipient whose reputation is good or bad, and helps (`C`, cost `c` to the
donor, benefit `b` to the recipient) or refuses (`D`). Observers then assign the donor a new
reputation by an assessment norm. A second-order norm uses the action and the recipient's
reputation only.

* Image scoring (Nowak & Sigmund 1998): good iff the donor helped.
* Standing (Sugden 1986; Leimar & Hammerstein 2001): bad only for refusing a good recipient.
* Stern judging (Kandori 1992; Pacheco, Santos & Chalub 2006): good iff the donor helped
  exactly the good recipients.

A discriminator helps a recipient iff its reputation is good.

* `imageScoring_punishes_justified_refusal`, `standing_rewards_justified_refusal`: a
  discriminator who refuses a bad recipient becomes bad under image scoring and stays good under
  standing.
* `secondOrder_key_properties_iff`: among all sixteen second-order norms, exactly standing and
  stern judging have the three assessment properties that Ohtsuki & Iwasa (2004) found common to
  all of their "leading eight" stable norms: helping a good recipient is good, refusing a good
  recipient is bad, refusing a bad recipient is good. This is a small faithful piece; the
  leading-eight theorem itself (a classification of third-order norms with action rules under
  their reputation dynamics) is not formalised.
* Two-round comparison (the Leimar–Hammerstein argument). A focal individual first acts as
  donor to a bad recipient, then is a recipient of a discriminating donor who sees its new
  reputation. `imageScoring_allc_beats_disc`: under image scoring, an unconditional helper earns
  `b − c` and a discriminator `0`, so discrimination does not pay when `b > c`.
  `standing_disc_beats_allc`: under standing, the discriminator earns `b` and the unconditional
  helper `b − c`. `good_recipient_tie`: facing a good recipient the two act and score alike.

## References
* M. A. Nowak & K. Sigmund, *Evolution of indirect reciprocity by image scoring*, Nature 393
  (1998), 573–577.
* O. Leimar & P. Hammerstein, *Evolution of cooperation through indirect reciprocity*,
  Proc. R. Soc. Lond. B 268 (2001), 745–753.
* R. Sugden, *The Economics of Rights, Co-operation and Welfare*, Blackwell (1986).
* H. Ohtsuki & Y. Iwasa, *How should we define goodness? Reputation dynamics in indirect
  reciprocity*, J. Theor. Biol. 231 (2004), 107–120.
* J. M. Pacheco, F. C. Santos & F. A. C. C. Chalub, *Stern-judging: a simple, successful norm
  which promotes cooperation under indirect reciprocity*, PLoS Comput. Biol. 2 (2006), e178.
* M. Kandori, *Social norms and community enforcement*, Rev. Econ. Stud. 59 (1992), 63–80.
  [verify: stern-judging attribution]
-/

namespace Unification.Signalling.GameTheory.IndirectReciprocity

/-- Help or refuse. -/
inductive Act
  | C
  | D
  deriving DecidableEq

/-- DEFINITION. A second-order assessment norm: the donor's new reputation (`true` = good)
from its action and the recipient's reputation. -/
abbrev Norm := Act → Bool → Bool

/-- DEFINITION. The three norms. -/
def imageScoring : Norm := fun a _ => a == .C
def standing : Norm := fun a g => a == .C || !g
def sternJudging : Norm := fun a g => (a == .C) == g

/-- DEFINITION. Action rules: discriminator and unconditional helper. -/
def disc (g : Bool) : Act := if g then .C else .D
def allc (_ : Bool) : Act := .C

/-- BRIDGE. Under image scoring, a discriminator who refuses a bad recipient becomes bad. -/
theorem imageScoring_punishes_justified_refusal : imageScoring (disc false) false = false := rfl

/-- BRIDGE. Under standing, a discriminator who refuses a bad recipient stays good. -/
theorem standing_rewards_justified_refusal : standing (disc false) false = true := rfl

/-- DEFINITION. The three assessment properties common to the leading eight. -/
def KeyProperties (N : Norm) : Prop :=
  N .C true = true ∧ N .D true = false ∧ N .D false = true

/-- PROVED. A second-order norm has the three key properties iff it is standing or stern
judging. -/
theorem secondOrder_key_properties_iff (N : Norm) :
    KeyProperties N ↔ N = standing ∨ N = sternJudging := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    cases h4 : N .C false
    · right
      funext a g
      cases a <;> cases g <;> simp [sternJudging, h1, h2, h3, h4]
    · left
      funext a g
      cases a <;> cases g <;> simp [standing, h1, h2, h3, h4]
  · rintro (rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩

/-- DEFINITION. Two-round payoff of a focal individual with action rule `act` under norm `N`:
it acts as donor to a recipient of reputation `g`, then receives `b` from a discriminating
donor iff its new reputation is good. -/
def twoRound (N : Norm) (b c : ℝ) (act : Bool → Act) (g : Bool) : ℝ :=
  (if act g = .C then -c else 0) + (if N (act g) g then b else 0)

/-- BRIDGE (Leimar–Hammerstein). Under image scoring, after meeting a bad recipient the
unconditional helper earns `b − c` and the discriminator `0`; so if `c < b` the unconditional
helper does strictly better. -/
theorem imageScoring_allc_beats_disc {b c : ℝ} (hcb : c < b) :
    twoRound imageScoring b c allc false = b - c ∧ twoRound imageScoring b c disc false = 0 ∧
      twoRound imageScoring b c disc false < twoRound imageScoring b c allc false := by
  have h1 : twoRound imageScoring b c allc false = b - c := by
    simp [twoRound, imageScoring, allc]; ring
  have h2 : twoRound imageScoring b c disc false = 0 := by
    simp [twoRound, imageScoring, disc]
  exact ⟨h1, h2, by rw [h1, h2]; linarith⟩

/-- BRIDGE (Leimar–Hammerstein). Under standing, after meeting a bad recipient the
discriminator earns `b` and the unconditional helper `b − c`; so if `c > 0` the discriminator
does strictly better. -/
theorem standing_disc_beats_allc {b c : ℝ} (hc : 0 < c) :
    twoRound standing b c disc false = b ∧ twoRound standing b c allc false = b - c ∧
      twoRound standing b c allc false < twoRound standing b c disc false := by
  have h1 : twoRound standing b c disc false = b := by simp [twoRound, standing, disc]
  have h2 : twoRound standing b c allc false = b - c := by
    simp [twoRound, standing, allc]; ring
  exact ⟨h1, h2, by rw [h1, h2]; linarith⟩

/-- PROVED. For any norm that assesses refusing a bad recipient as good (in particular
standing and stern judging), the discriminator does at least as well as the unconditional
helper against every recipient, and strictly better against a bad one, when `b ≥ 0` and
`c > 0`. -/
theorem justified_refusal_disc_ge {N : Norm} (hN : N .D false = true) {b c : ℝ} (hb : 0 ≤ b)
    (hc : 0 < c) :
    (∀ g, twoRound N b c allc g ≤ twoRound N b c disc g) ∧
      twoRound N b c allc false < twoRound N b c disc false := by
  have hfalse : twoRound N b c disc false = b := by
    simp [twoRound, disc, hN]
  have hallc : twoRound N b c allc false ≤ b - c := by
    unfold twoRound allc
    simp only [↓reduceIte]
    split_ifs <;> linarith
  refine ⟨fun g => ?_, by rw [hfalse]; linarith⟩
  cases g
  · rw [hfalse]; linarith
  · exact le_of_eq rfl

/-- PROVED. Facing a good recipient, the discriminator and the unconditional helper earn the
same under every norm. -/
theorem good_recipient_tie (N : Norm) (b c : ℝ) :
    twoRound N b c disc true = twoRound N b c allc true := rfl

end Unification.Signalling.GameTheory.IndirectReciprocity

#print axioms Unification.Signalling.GameTheory.IndirectReciprocity.secondOrder_key_properties_iff
#print axioms Unification.Signalling.GameTheory.IndirectReciprocity.imageScoring_allc_beats_disc
#print axioms Unification.Signalling.GameTheory.IndirectReciprocity.standing_disc_beats_allc
#print axioms Unification.Signalling.GameTheory.IndirectReciprocity.good_recipient_tie
#print axioms Unification.Signalling.GameTheory.IndirectReciprocity.justified_refusal_disc_ge
