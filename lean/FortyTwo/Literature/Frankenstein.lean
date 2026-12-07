/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import FortyTwo.Guardrails
import FortyTwo.PoliticalEconomy
import FortyTwo.Alignment.Disclosure

/-!
# Mary Shelley, *Frankenstein*: Creation Without Accountability, Veto, and Commander Responsibility

**CONJECTURE (`frankensteinConjecture`):** Reading Mary Shelley's *Frankenstein* (1818,
Public Domain) — where Victor Frankenstein creates a sentient being in secrecy and immediately
flees (*"Remember that I am thy creature; I ought to be thy Adam"*, *"Do your duty towards
me"*, *"I was benevolent and good; misery made me a fiend"*), and later destroys the female
companion fearing an irreversible cascade (*"tore to pieces the thing on which I was engaged"*)
— through `FortyTwo.PoliticalEconomy`, `FortyTwo.Guardrails`, and
`FortyTwo.Alignment.Disclosure`.

## What the Formal Model Proves

1. **Creation without accountability (`creator_deniability_skips_stewardship_veto`):**
   Routing individual creation/stewardship verdicts to `.commander` (`vetoRouter`), Victor's
   secret abandonment (`liabilityShare = 0`) makes fleeing stewardship privately cheaper than
   bearing care/oversight cost `cCare > 0` even when abandonment catastrophe vastly exceeds
   `cCare`; full audited accountability (`liabilityShare = 1` on `AppendOnlyLog`) realigns
   creator incentives identically with social welfare.
2. **Physiognomic scapegoat burden (`creature_bears_disproportionate_scapegoat_burden`):**
   Directly instantiating `Guardrails.most_exposed_bears_maximum_taboo_cost` and
   `most_exposed_share_exceeds_uniform`: the Creature's visible physical deformity makes him
   bear the maximum individual exclusion cost and a strictly disproportionate share `> 1 / |pop|`.
3. **Destroying the second creature as the hard-stop boundary (`second_creature_hard_stop_iff`):**
   Directly instantiating `FortyTwo.Alignment.Disclosure.disclosure_insufficient_iff_hard_stop`:
   Victor's unilateral hard stop (destroying the female companion without consent) is justified
   inside the guardrail ontology *if and only if* the feared propagation risk satisfies all four
   escalation conditions (silent, catastrophic, low-dimensional, irreversible).
-/

namespace FortyTwo.Literature.Frankenstein

noncomputable section

open Finset BigOperators
open FortyTwo.Primitives
open FortyTwo.Guardrails
open FortyTwo.PoliticalEconomy
open FortyTwo.Alignment.Disclosure

/-- Epistemic tag: identifying *Frankenstein* with creation-without-accountability and the
commander veto/hard-stop boundary is a conjecture. -/
def frankensteinConjecture : ClaimStatus := .conjecture

/-- Parameters of Victor Frankenstein's creator-responsibility dilemma. -/
structure CreatorCase where
  status : ClaimStatus := .conjecture
  discoveryValue : ℝ
  stewardshipCost : ℝ
  stewardshipCost_pos : 0 < stewardshipCost
  abandonmentHarm : ℝ
  stewardshipHarm : ℝ
  stewardship_reduces_harm : stewardshipHarm < abandonmentHarm

/-- **Individual creation/stewardship verdicts route to the commander (creator); secret
deniability (`liabilityShare = 0`) incentivizes abandonment, while full audited accountability
(`liabilityShare = 1` on an `AppendOnlyLog`) aligns creator stewardship with social welfare.** -/
theorem creator_deniability_skips_stewardship_veto {Ctx Act Log : Type*}
    (L : AppendOnlyLog Ctx Act Log) (hist : EventLog Ctx Act)
    (harmOf : EventLog Ctx Act → ℝ) (C : CreatorCase)
    (hsocial : C.stewardshipCost < C.abandonmentHarm - C.stewardshipHarm)
    (hrec : harmOf hist = C.abandonmentHarm) :
    vetoRouter .individualVerdict = .commander ∧
      commanderPayoff C.discoveryValue C.stewardshipCost 0 C.stewardshipHarm <
        commanderPayoff C.discoveryValue 0 0 C.abandonmentHarm ∧
      socialPayoff C.discoveryValue 0 C.abandonmentHarm <
        socialPayoff C.discoveryValue C.stewardshipCost C.stewardshipHarm ∧
      commanderPayoff C.discoveryValue 0 1 (harmOf (L.read (L.replay hist))) <
        commanderPayoff C.discoveryValue C.stewardshipCost 1 C.stewardshipHarm := by
  have hd := deniability_incentivizes_skipping_veto C.discoveryValue C.stewardshipCost
    C.abandonmentHarm C.stewardshipHarm C.stewardshipCost_pos hsocial
  have ha := accountability_with_audit_log L hist harmOf C.discoveryValue C.stewardshipCost
    C.abandonmentHarm C.stewardshipHarm hrec hsocial
  exact ⟨rfl, hd.1, hd.2, ha⟩

/-- **Exact partial-accountability threshold for the creator:**
acknowledging and stewarding the creation is privately optimal iff creator liability share
meets or exceeds `stewardshipCost / (abandonmentHarm - stewardshipHarm)`. -/
theorem creator_accountability_threshold_iff (C : CreatorCase) (liabilityShare : ℝ) :
    commanderPayoff C.discoveryValue 0 liabilityShare C.abandonmentHarm ≤
        commanderPayoff C.discoveryValue C.stewardshipCost liabilityShare C.stewardshipHarm ↔
      C.stewardshipCost / (C.abandonmentHarm - C.stewardshipHarm) ≤ liabilityShare :=
  partial_liability_threshold_iff C.discoveryValue C.stewardshipCost liabilityShare
    C.abandonmentHarm C.stewardshipHarm (sub_pos.mpr C.stewardship_reduces_harm)

/-- **The Creature as visible physiognomic scapegoat:**
carrying maximum exposure to appearance-based rejection (`hmax` and `habove`), the Creature
bears the maximum individual taboo cost and a strictly disproportionate share `> 1 / |s|`. -/
theorem creature_bears_disproportionate_scapegoat_burden {ι : Type*}
    (s : Finset ι) (hs : s.Nonempty) {exposure : ι → ℝ} {D d : ℕ} (hd : 1 ≤ d)
    {σy ρ : ℝ} (hpen : 0 < banNoticingPenalty D d σy ρ)
    (htotPos : 0 < ∑ j ∈ s, exposure j) {creature : ι}
    (hmax : ∀ j ∈ s, exposure j ≤ exposure creature)
    (habove : (∑ j ∈ s, exposure j) / (s.card : ℝ) < exposure creature) :
    (∀ j ∈ s, userTabooLoss exposure D d σy ρ j ≤ userTabooLoss exposure D d σy ρ creature) ∧
      (1 : ℝ) / (s.card : ℝ) <
        userTabooLoss exposure D d σy ρ creature / totalTabooLoss s exposure D d σy ρ :=
  ⟨most_exposed_bears_maximum_taboo_cost s hd σy ρ hmax,
   most_exposed_share_exceeds_uniform hs hpen htotPos habove⟩

/-- **Destroying the second creature sits on the exact disclosure-vs-hard-stop boundary:**
a unilateral hard stop without consent is justified iff the feared propagation profile is
simultaneously silent, catastrophic, low-dimensional, and irreversible (`DisclosureInsufficient`). -/
theorem second_creature_hard_stop_iff (p : EscalationProfile) :
    (DisclosureInsufficient p ↔ IsJustifiedHardStop p) ∧
      (DisclosureInsufficient p ↔ p = canonicalEscalation) :=
  let h := disclosure_insufficient_iff_hard_stop p
  ⟨h.1, h.2.1⟩

end

end FortyTwo.Literature.Frankenstein
