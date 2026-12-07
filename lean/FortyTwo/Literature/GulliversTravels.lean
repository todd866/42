/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import FortyTwo.Guardrails
import FortyTwo.PoliticalEconomy
import FortyTwo.Literature.Antigone

/-!
# Jonathan Swift, *Gulliver's Travels* (Book I, Lilliput): Big-Endians and Rule Fights Over a Projection

**CONJECTURE (`gulliversTravelsConjecture`):** Reading the Lilliput–Blefuscu schism over which
end of a boiled egg to break (Big-Endians vs Little-Endians, costing 11,000 lives and six
rebellions, alongside the High-Heel / Low-Heel *Tramecksan* / *Slamecksan* factions), despite
the *Blundecral* ch. 54 saying *"all true believers break their eggs at the convenient end"*,
through `FortyTwo.Primitives`, `FortyTwo.Guardrails`, and `FortyTwo.PoliticalEconomy`.

## What the Formal Model Proves

1. **Binary egg-end projection cannot determine the good (`egg_end_projection_cannot_determine_good`):**
   No binary projection `Fin 2` (Big-End vs Little-End) determines an `UndefinedGood` on any
   civic/moral state space with more than 2 states.
2. **Fighting a war over an orthogonal projection strictly destroys welfare
   (`projection_war_destroys_welfare`):**
   Whenever two options yield identical true good (`goodVal bigEnd = goodVal littleEnd`),
   enforcing one end via conflict (`cWar > 0`) strictly reduces social welfare below the
   *Blundecral*'s *"convenient end"* override (`convenientEndWelfare`).
3. **Mandated egg-end orthodoxy externalizes cost while destroying separation
   (`lilliput_edict_externalizes_cost`):**
   Reusing `Guardrails.virtue_signal_externalizes_cost` proves that forcing uniform compliance
   with Little-Endianism destroys any signal of genuine belief while imposing deadweight cost
   (`11,000` lives) onto subjects.
4. **Rigid faction rule without override collapses welfare
   (`little_endian_edict_collapses_welfare`):**
   Instantiating `StrictRuleNoOverride` proves that removing the *"convenient end"* override
   (`a = 0`) drives civic welfare strictly negative.
-/

namespace FortyTwo.Literature.GulliversTravels

noncomputable section

open FortyTwo.Primitives
open FortyTwo.Guardrails
open FortyTwo.PoliticalEconomy
open FortyTwo.Literature.Antigone

/-- Epistemic tag: identifying *Gulliver's Travels* Book I with the projection-war model is a
conjecture. -/
def gulliversTravelsConjecture : ClaimStatus := .conjecture

/-- The binary egg-breaking projection separating Big-Endians from Little-Endians. -/
inductive EggEnd : Type
  | bigEnd
  | littleEnd
  deriving DecidableEq, Repr

/-- Welfare of allowing the *Blundecral*'s *"convenient end"* override when both ends yield
the same intrinsic nourishment value `vGood`. -/
def convenientEndWelfare (vGood : ℝ) : ℝ :=
  vGood

/-- Welfare of fighting a schismatic war of cost `cWar > 0` to enforce one arbitrary egg end. -/
def projectionWarWelfare (vGood cWar : ℝ) : ℝ :=
  vGood - cWar

/-- **A binary egg-end projection (`Fin 2`) cannot determine an `UndefinedGood` on any richer
polity (`2 < |Ω|`).** -/
theorem egg_end_projection_cannot_determine_good {Ω Val : Type*} [Fintype Ω]
    (eggCode : Ω → Fin 2) (G : UndefinedGood Ω Val) (hΩ : 2 < Fintype.card Ω) :
    ¬ ∃ f : Fin 2 → Val, ∀ ω : Ω, f (eggCode ω) = G.eval ω :=
  low_dim_rule_cannot_determine_good eggCode G hΩ

/-- **Fighting over an orthogonal projection strictly lowers welfare:**
when `goodVal .bigEnd = goodVal .littleEnd` (the projection is orthogonal to intrinsic good),
any positive enforcement/war cost `cWar > 0` makes the projection war strictly worse than the
*"convenient end"* override. -/
theorem projection_war_destroys_welfare (goodVal : EggEnd → ℝ) {cWar : ℝ}
    (horth : goodVal .bigEnd = goodVal .littleEnd) (hc : 0 < cWar) :
    projectionWarWelfare (goodVal .littleEnd) cWar < convenientEndWelfare (goodVal .bigEnd) ∧
      projectionWarWelfare (goodVal .bigEnd) cWar < convenientEndWelfare (goodVal .littleEnd) := by
  unfold projectionWarWelfare convenientEndWelfare
  rw [horth]
  exact ⟨by linarith, by linarith⟩

/-- **Lilliput's imperial egg-end mandate destroys separation and externalizes cost onto subjects.** -/
theorem lilliput_edict_externalizes_cost {Subject : Type*} (g : VirtueSignalGame) {s : ℝ}
    (hs : 0 < s) (hN : 0 < g.numUsers) (hcU : 0 < g.cUser) :
    0 < externalizedUserCost g s ∧
      virtueSocialWelfare g s < deployerVirtuePayoff g s ∧
      ∀ u v : Subject, (fun _ : Subject => s) u = (fun _ : Subject => s) v :=
  virtue_signal_externalizes_cost g hs hN hcU

/-- Lilliput's imperial decree forbidding Big-End egg-breaking with zero override (`a = 0`). -/
def lilliputLittleEndianEdict (X : Type*) (R : FaithfulReadout X 2)
    (B kSens θ : ℝ) (hB : 0 < B) (hk : 0 < kSens) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    StrictRuleNoOverride X 2 where
  label := "Lilliput's Little-Endian egg decree (Jonathan Swift, Gulliver's Travels Book I)"
  status := .conjecture
  readout := R
  budget := B
  budget_pos := hB
  sensitivity := kSens
  sensitivity_pos := hk
  condition := θ
  condition_pos := hθ0
  condition_lt_one := hθ1

/-- **Removing the *Blundecral*'s *"convenient end"* override collapses civic welfare below zero.** -/
theorem little_endian_edict_collapses_welfare {X : Type*} (R : FaithfulReadout X 2)
    (hX : 2 < Nat.card X) (n : ℕ)
    {B kSens θ : ℝ} (hB : 0 < B) (hk : 0 < kSens) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    let L := lilliputLittleEndianEdict X R B kSens θ hB hk hθ0 hθ1
    multilevelWelfare L.budget L.sensitivity L.condition 0 < 0 ∧
      0 < multilevelWelfare L.budget L.sensitivity L.condition
        (goodOptimum L.budget L.sensitivity L.condition) ∧
      Nat.card (Set.range L.readout.behaviour) ≤ 2 ∧
      Nat.card (Set.range fun x => L.readout.future x n) < Nat.card X := by
  dsimp only
  let L := lilliputLittleEndianEdict X R B kSens θ hB hk hθ0 hθ1
  have hw := strict_rule_no_override_welfare_loss L
  have hc := strict_rule_without_override_bounds_complexity L.readout hX n
  exact ⟨hw.1, hw.2.1, hc.1, hc.2.2.2⟩

end

end FortyTwo.Literature.GulliversTravels
