/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import FortyTwo.PoliticalEconomy
import FortyTwo.Literature.Antigone

/-!
# Sophocles, *Oedipus Rex*: The Readout That Cannot See the Whole

**CONJECTURE (`oedipusRexConjecture`):** Reading Oedipus's forensic investigation into the
murder of Laius — where the king who solved the Sphinx's riddle by wit alone proclaims an
irrevocable ban (*"I lay my ban on the assassin whosoe'er he be"*) while excluding his own
origin from his search readout, until Teiresias confronts him (*"Thou hast eyes, yet see'st
not"*) — through `FortyTwo.Primitives` and `FortyTwo.PoliticalEconomy`.

## What the Formal Model Proves

1. **Knowledge sought by a finite code cannot see the whole (`oedipus_code_cannot_see_whole`):**
   No finite `k`-state forensic code `R : Ω → Fin k` (`k < |Ω|`) can determine an
   `UndefinedGood` over the full moral/causal truth of Thebes.
2. **Self-referential blind spot (`oedipus_readout_merges_king_and_polluter`):**
   A forensic readout classifying only public civic status (`king / citizen / outsider`) maps
   the innocent sovereign and the unwitting patricide to the exact same readout bucket while
   Teiresias's high-dimensional truth judge separates them.
3. **Suppressing the self-referential origin coordinate degrades truth
   (`oedipus_suppressed_origin_degrades_truth`):**
   Excluding the informative correlated origin feature (`ρ ≠ 0`, `σy > 0`) strictly increases
   minimum achievable prediction MSE (`0 < banNoticingPenalty`).
4. **Irrevocable self-cursing decree collapses welfare (`oedipus_irrevocable_ban_collapses_welfare`):**
   Instantiating `StrictRuleNoOverride` with Oedipus's irrevocable ban (`a = 0`) drives
   multilevel welfare strictly negative, strictly below the interior optimum.
-/

namespace FortyTwo.Literature.OedipusRex

noncomputable section

open FortyTwo.Primitives
open FortyTwo.PoliticalEconomy
open FortyTwo.Literature.Antigone

/-- Epistemic tag: identifying *Oedipus Rex* with the blind-readout model is a conjecture. -/
def oedipusRexConjecture : ClaimStatus := .conjecture

/-- Public civic role visible to Oedipus's forensic readout. -/
inductive ThebanCivicTag : Type
  | sovereign
  | citizen
  | foreignOutsider
  deriving DecidableEq, Repr

/-- Underlying truth state combining surface civic role with hidden kinship/causal origin. -/
structure ThebanTruthState where
  civicTag : ThebanCivicTag
  slewLaiusAtCrossroads : Bool
  bornOfLaiusAndJocasta : Bool
  deriving DecidableEq, Repr

/-- Forensic readout available to Oedipus's civic code: inspects only the public civic role. -/
def oedipusCivicReadout (s : ThebanTruthState) : ThebanCivicTag :=
  s.civicTag

/-- High-dimensional truth verdict visible to Teiresias (and finally to the Herdsman). -/
inductive TeiresiasVerdict : Type
  | cleanOfPollution
  | accursedPolluter
  deriving DecidableEq, Repr

def teiresiasJudge (s : ThebanTruthState) : TeiresiasVerdict :=
  if s.slewLaiusAtCrossroads = true ∨ s.bornOfLaiusAndJocasta = true then
    .accursedPolluter
  else
    .cleanOfPollution

/-- The sovereign as Oedipus imagines himself (clean foreign deliverer). -/
def imaginedCleanKing : ThebanTruthState :=
  ⟨.sovereign, false, false⟩

/-- The actual sovereign of Thebes (unwitting killer and son of Laius). -/
def actualOedipus : ThebanTruthState :=
  ⟨.sovereign, true, true⟩

/-- **Forensic blind spot:** Oedipus's civic readout maps `imaginedCleanKing` and
`actualOedipus` to the identical `.sovereign` tag, so any forensic policy factoring through
the civic code must err on at least one of them. -/
theorem oedipus_readout_merges_king_and_polluter
    (forensicPolicy : ThebanCivicTag → TeiresiasVerdict) :
    imaginedCleanKing ≠ actualOedipus ∧
      oedipusCivicReadout imaginedCleanKing = oedipusCivicReadout actualOedipus ∧
      teiresiasJudge imaginedCleanKing ≠ teiresiasJudge actualOedipus ∧
      (forensicPolicy (oedipusCivicReadout imaginedCleanKing) ≠ teiresiasJudge imaginedCleanKing ∨
        forensicPolicy (oedipusCivicReadout actualOedipus) ≠ teiresiasJudge actualOedipus) := by
  refine ⟨by decide, rfl, by decide, ?_⟩
  by_cases h : forensicPolicy (oedipusCivicReadout imaginedCleanKing) =
      teiresiasJudge imaginedCleanKing
  · right
    intro h2
    have hsame : forensicPolicy (oedipusCivicReadout imaginedCleanKing) =
        forensicPolicy (oedipusCivicReadout actualOedipus) := rfl
    have heq : teiresiasJudge imaginedCleanKing = teiresiasJudge actualOedipus := by
      rw [← h, hsame, h2]
    exact (by decide : teiresiasJudge imaginedCleanKing ≠ teiresiasJudge actualOedipus) heq
  · left; exact h

/-- **No finite forensic code determines the full high-dimensional truth (`UndefinedGood`):**
direct instantiation of `FortyTwo.Primitives.low_dim_rule_cannot_determine_good`. -/
theorem oedipus_code_cannot_see_whole {Ω Val : Type*} [Fintype Ω] {k : ℕ}
    (code : Ω → Fin k) (wholeTruth : UndefinedGood Ω Val) (hΩ : k < Fintype.card Ω) :
    ¬ ∃ f : Fin k → Val, ∀ ω : Ω, f (code ω) = wholeTruth.eval ω :=
  low_dim_rule_cannot_determine_good code wholeTruth hΩ

/-- **Suppressing the correlated origin feature strictly degrades truth accuracy:**
direct instantiation of `FortyTwo.Primitives.ban_noticing_strict_unconstrained`. -/
theorem oedipus_suppressed_origin_degrades_truth {D d : ℕ} (hd : D + 1 ≤ d)
    {σy ρ : ℝ} (hσ : 0 < σy) (hρ : ρ ≠ 0) :
    0 < banNoticingPenalty D d σy ρ ∧
      banNoticingPenalty D d σy ρ = betweenVariance σy ρ :=
  ban_noticing_strict_unconstrained hd hσ hρ

/-- Oedipus's irrevocable ban proclaimed over Thebes with zero override (`a = 0`). -/
def oedipusIrrevocableBan (X : Type*) (R : FaithfulReadout X 2)
    (B kSens θ : ℝ) (hB : 0 < B) (hk : 0 < kSens) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    StrictRuleNoOverride X 2 where
  label := "Oedipus's irrevocable ban on the killer of Laius (Sophocles, Oedipus Rex)"
  status := .conjecture
  readout := R
  budget := B
  budget_pos := hB
  sensitivity := kSens
  sensitivity_pos := hk
  condition := θ
  condition_pos := hθ0
  condition_lt_one := hθ1

/-- **Self-entrapment under an irrevocable no-override ban:**
enforcing the proclamation strictly (`a = 0`) drives welfare strictly negative and caps
distinguishable behaviours at `≤ 2 < |X|`. -/
theorem oedipus_irrevocable_ban_collapses_welfare {X : Type*} (R : FaithfulReadout X 2)
    (hX : 2 < Nat.card X) (n : ℕ)
    {B kSens θ : ℝ} (hB : 0 < B) (hk : 0 < kSens) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    let O := oedipusIrrevocableBan X R B kSens θ hB hk hθ0 hθ1
    multilevelWelfare O.budget O.sensitivity O.condition 0 < 0 ∧
      0 < multilevelWelfare O.budget O.sensitivity O.condition
        (goodOptimum O.budget O.sensitivity O.condition) ∧
      Nat.card (Set.range O.readout.behaviour) ≤ 2 ∧
      Nat.card (Set.range fun x => O.readout.future x n) < Nat.card X := by
  dsimp only
  let O := oedipusIrrevocableBan X R B kSens θ hB hk hθ0 hθ1
  have hw := strict_rule_no_override_welfare_loss O
  have hc := strict_rule_without_override_bounds_complexity O.readout hX n
  exact ⟨hw.1, hw.2.1, hc.1, hc.2.2.2⟩

end

end FortyTwo.Literature.OedipusRex
