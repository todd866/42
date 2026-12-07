/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import FortyTwo.PoliticalEconomy

/-!
# Homer, *Iliad*: Achilles' *Timē* as History Predicate and Book 24 as Override

**CONJECTURE (`iliadConjecture`):** Reading the *Iliad* as a two-part game:
1. **Book 1 & Book 9 (Quarrel over Briseis and Embassy):** Achilles' honour (*timē*) is a
   predicate over public interaction histories (`IsHonourable B h`), not a scalar sum of
   material gifts. Because the seizure of Briseis is publicly observed by the Achaean host
   (`observed = true`, `visibility ≈ 1`) and no overarching sovereign enforces justice over
   Agamemnon (`stateReliability = 0`), yielding publicly collapses common knowledge of
   Achilles' honour at every belief level (`observed_yield_breaks_honour`).
2. **Book 24 (Priam and Achilles):** Priam enters Achilles' hut at night (`observed = false`)
   and appeals to shared grief and mortality (Peleus and Hector). Overriding the honour
   retaliation code preserves the canonical public record while strictly lifting welfare
   above unending vengeance.
-/

namespace FortyTwo.Literature.Iliad

noncomputable section

open FortyTwo.Primitives
open FortyTwo.PoliticalEconomy

/-- Epistemic tag: formalizing Achilles' *timē* and Book 24 as an honour game + override is a conjecture. -/
def iliadConjecture : ClaimStatus := .conjecture

/-- Open-ended heroic affront situations in the Trojan campaign. -/
inductive HeroicSituation : Type
  | seizureOfBriseis
  | embassyOffer
  | slayingOfPatroclus
  | priamRansomSupplication
  | otherAffront (n : ℕ)
  deriving DecidableEq, Repr

instance : Nonempty HeroicSituation := ⟨.seizureOfBriseis⟩

/-- **Book 1: Yielding publicly over Briseis destroys *timē* at every belief level.**
For ANY third-party belief hierarchy `B` and ANY prior glorious history `h`, an observed
yield to Agamemnon's seizure of Briseis breaks `IsHonourable B` and collapses every level
`n : ℕ` of the canonical Achaean belief hierarchy. -/
theorem achilles_public_yield_destroys_time (B : BeliefHierarchy HeroicSituation)
    (h : History HeroicSituation) (n : ℕ) :
    ¬ IsHonourable B (⟨.seizureOfBriseis, .yield, true⟩ :: h) ∧
      ¬ (canonicalBeliefs HeroicSituation).level n (⟨.seizureOfBriseis, .yield, true⟩ :: h) :=
  ⟨observed_yield_breaks_honour B h .seizureOfBriseis,
   observed_yield_collapses_canonical_hierarchy h .seizureOfBriseis n⟩

/-- **Book 1 / Book 9: Subgame-perfect heroic honour equilibrium.**
In a stateless coalition camp (`stateReliability = 0`) where immediate conflict is costly
(`deterrence * stakes ≤ conflictCost`) yet public assembly visibility times *timē* value
covers that gap (`conflictCost ≤ deterrence * stakes + visibility * repValue`),
`predicateHonourDisposition` is a subgame-perfect honour equilibrium over all histories and
affronts. -/
theorem achilles_honour_equilibrium_in_assembly
    (p : RepeatedHonourParams)
    (hstateless : p.stateReliability = 0)
    (hNoImm : p.deterrence * p.stakes ≤ p.conflictCost)
    (hRepCovers : p.conflictCost ≤ p.deterrence * p.stakes + p.visibility * p.repValue) :
    ∃ π : Disposition HeroicSituation,
      IsHonourEquilibrium p (canonicalBeliefs HeroicSituation) π := by
  have hHon : ∃ h₀ : History HeroicSituation, IsHonourable (canonicalBeliefs HeroicSituation) h₀ := by
    refine ⟨[], ?_, ?_⟩
    · intro e he; cases he
    · intro _ e he; cases he
  have hNoImm' : p.deterrence * p.stakes ≤
      p.stateReliability * (p.stateLegitimacy * p.stakes + p.stateSanction) + p.conflictCost := by
    rw [hstateless, zero_mul, zero_add]; exact hNoImm
  have hCond : p.stateReliability * (p.stateLegitimacy * p.stakes + p.stateSanction) + p.conflictCost ≤
      p.deterrence * p.stakes + p.visibility * p.repValue := by
    rw [hstateless, zero_mul, zero_add]; exact hRepCovers
  exact (honour_equilibrium_exists_iff p (canonicalBeliefs HeroicSituation) hHon hNoImm').mpr hCond

/-- **Book 24 (Private Meeting): Unobserved mercy does not collapse the canonical public honour record.**
When Priam enters Achilles' hut unobserved by the Achaean host (`observed = false`),
Achilles' decision to yield Hector's body leaves canonical public honour intact. -/
theorem book24_private_supplication_preserves_canonical_honour
    (h : History HeroicSituation) :
    IsHonourable (canonicalBeliefs HeroicSituation)
        (⟨.priamRansomSupplication, .yield, false⟩ :: h) ↔
      IsHonourable (canonicalBeliefs HeroicSituation) h :=
  unobserved_event_preserves_canonical_honour h .priamRansomSupplication .yield

/-- Joint welfare model for Book 24: continuing endless honour-code desecration of Hector's
body versus overriding the honour code through shared grief and ransom/burial. -/
structure Book24Override where
  /-- Ongoing futility/grief cost of continuing corpse desecration (`cGrief > 0`). -/
  griefCost : ℝ
  griefCost_pos : 0 < griefCost
  /-- High-dimensional relational value of mutual recognition / burial (`vCompassion > 0`). -/
  compassionValue : ℝ
  compassionValue_pos : 0 < compassionValue
  /-- Material ransom / burial restoration (`vBurial ≥ 0`). -/
  burialValue : ℝ
  burialValue_nonneg : 0 ≤ burialValue
  /-- Any residual public visibility cost to Achilles (`cVis ≥ 0`; zero in the night meeting). -/
  visibilityCost : ℝ
  visibilityCost_nonneg : 0 ≤ visibilityCost

/-- Payoff of remaining locked inside endless honour retaliation. -/
def retaliationTrapPayoff (B24 : Book24Override) : ℝ :=
  -B24.griefCost

/-- Payoff of overriding the honour code in Book 24 (releasing Hector's body for burial). -/
def book24OverridePayoff (B24 : Book24Override) : ℝ :=
  B24.compassionValue + B24.burialValue - B24.visibilityCost

/-- **Book 24 Override Theorem:**
Whenever the night supplication keeps visibility cost below the sum of compassion, burial
value, and avoided grief (`cVis < vCompassion + vBurial + cGrief`), overriding the honour
code strictly dominates remaining in the retaliation trap (and at `cVis = 0`, it dominates
unconditionally). -/
theorem book24_override_beats_honour_trap (B24 : Book24Override)
    (hvis : B24.visibilityCost < B24.compassionValue + B24.burialValue + B24.griefCost) :
    retaliationTrapPayoff B24 < book24OverridePayoff B24 := by
  unfold retaliationTrapPayoff book24OverridePayoff
  linarith

theorem book24_private_override_unconditionally_dominates (B24 : Book24Override)
    (hprivate : B24.visibilityCost = 0) :
    retaliationTrapPayoff B24 < book24OverridePayoff B24 := by
  apply book24_override_beats_honour_trap
  have h1 := B24.griefCost_pos
  have h2 := B24.compassionValue_pos
  have h3 := B24.burialValue_nonneg
  linarith

end

end FortyTwo.Literature.Iliad
