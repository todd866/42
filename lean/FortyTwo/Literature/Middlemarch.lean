/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import FortyTwo.Primitives
import Signalling.Games.IndirectReciprocity

/-!
# George Eliot, *Middlemarch*: Bulstrode's Buried Record and his Neighbours' Assessment Norm

**THESIS (`middlemarchConjecture`, tagged `ClaimStatus.conjecture`):** the reading below is a thesis; each cited theorem is PROVED or BRIDGE only in the model it states, as labelled. Reading the fall of Nicholas Bulstrode (Books VI–VIII)
through indirect reciprocity (`Signalling.Games.IndirectReciprocity`). The townspeople of
Middlemarch help or refuse one another according to reputation, and assess the helpers in turn. Bulstrode's
standing rested on a record that began only when he arrived (*"five-and-twenty years ago nobody
had ever heard of a Bulstrode in Middlemarch"*, Ch. XIII). Once Raffles makes the earlier record
public, Bulstrode's reputation turns bad, and the question becomes how his neighbours judge those who
still help him: Lydgate, who took his loan, and Harriet Bulstrode, who stands by him (*"Look up,
Nicholas"*, Ch. LXXIV).

## What the formal model proves

1. **Shunning the disgraced is safe under standing (`shunning_bulstrode_keeps_standing`,
   `shunning_pays_under_standing`).** Under the standing norm, refusing a person of bad
   reputation keeps the refuser's good name, and a discriminator who refuses him does strictly
   better than someone who helps everyone.
2. **The two leading norms differ only on helping the disgraced
   (`neighbours_norm_is_standing_or_stern`, `the_norms_part_on_loyalty`).**
   `neighbours_norm_is_standing_or_stern` is PROVED (cf. `secondOrder_key_properties_iff`):
   among all sixteen second-order norms, exactly standing and stern judging have the three key
   properties. `the_norms_part_on_loyalty` is an ILLUSTRATION (`decide` on four cells of the
   two norms' tables): they disagree on helping a person of bad reputation, which standing calls
   good and stern judging calls bad, and agree on the other three cases.
3. **Loyalty is costly only under stern judging (`harriet_keeps_standing_only_under_standing`).**
   ILLUSTRATION (`decide` on two cells): Harriet's loyalty leaves her good under standing and
   bad under stern judging. In the novel
   she shares her husband's disgrace and Lydgate is tarred by his loan, which is what stern
   judging predicts; the reading takes this as evidence that his neighbours judge loyalty to the
   disgraced sternly, and is not certain of it.

## Where the formal reading stops

The second-order norm sees only an action and a reputation; Eliot's subject is the inner life
of a man whose *"most inward life is made up of the thoughts he believes other men to have about
him"* (Ch. LXVIII) and of a wife who chooses him knowing the whole record. Reputation repair time (how long a revealed record keeps a person below the threshold
at which others will deal with him, as in the chain-store and record-length models), is stated
here as a NAMED PREMISE in prose and not proved: Bulstrode's restitution to Ladislaw (Ch. LXI)
comes before exposure and buys nothing once the record is public. Dorothea, Lydgate's marriage,
and the reform politics of 1832 are outside the model.
-/

namespace FortyTwo.Literature.Middlemarch

open FortyTwo.Primitives
open Unification.Signalling.GameTheory.IndirectReciprocity

/-- Epistemic tag: identifying Middlemarch's judgement of Bulstrode with a second-order
assessment norm is a conjecture. -/
def middlemarchConjecture : ClaimStatus := .conjecture

/-- **Shunning Bulstrode keeps one's standing:** under standing, a discriminator who refuses a
person of bad reputation stays good (`standing_rewards_justified_refusal`). -/
theorem shunning_bulstrode_keeps_standing : standing (disc false) false = true :=
  standing_rewards_justified_refusal

/-- **Shunning pays under standing:** facing a person of bad reputation, the discriminator earns
`b` and the unconditional helper `b - c`, so with `c > 0` shunning does strictly better
(`standing_disc_beats_allc`). -/
theorem shunning_pays_under_standing {b c : ℝ} (hc : 0 < c) :
    twoRound standing b c allc false < twoRound standing b c disc false :=
  (standing_disc_beats_allc hc).2.2

/-- PROVED (cf. `secondOrder_key_properties_iff`). **The neighbours' norm is standing or stern judging:** a second-order norm has the three key
properties iff it is one of the two (`secondOrder_key_properties_iff`). -/
theorem neighbours_norm_is_standing_or_stern (N : Norm) :
    KeyProperties N ↔ N = standing ∨ N = sternJudging :=
  secondOrder_key_properties_iff N

/-- ILLUSTRATION (`decide` on four cells of the two norms' tables). **The norms part on loyalty:** standing and stern judging assign different reputations to
helping a person of bad reputation, and agree on the other three cases. -/
theorem the_norms_part_on_loyalty :
    standing .C false ≠ sternJudging .C false ∧
      standing .C true = sternJudging .C true ∧
      standing .D true = sternJudging .D true ∧
      standing .D false = sternJudging .D false := by
  decide

/-- ILLUSTRATION (`decide` on two cells). **Harriet keeps her standing only under standing:** helping a person of bad reputation is
assessed good by standing and bad by stern judging. -/
theorem harriet_keeps_standing_only_under_standing :
    standing .C false = true ∧ sternJudging .C false = false := by
  decide

end FortyTwo.Literature.Middlemarch
