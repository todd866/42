/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import FortyTwo.Guardrails
import FortyTwo.PoliticalEconomy
import FortyTwo.Literature.Antigone

/-!
# Euripides, *The Bacchae*: Imposed Synchrony and Dionysian Phase-Lock

**CONJECTURE (`bacchaeConjecture`):** Reading Euripides' *The Bacchae* — where King Pentheus
tries to crush Dionysian worship by rigid civic decree (`a = 0`), and Dionysus retaliates by
forcing all the women of Thebes onto Mount Kithaeron in mandatory ecstatic phase-lock
(*"I have bound upon the necks of them the harness of my rites"*), blinding Agave so she reads
her own son as a mountain lion — through `FortyTwo.Primitives`, `FortyTwo.Guardrails`, and
`FortyTwo.PoliticalEconomy`.

## What the Formal Model Proves

1. **Imposed phase-lock destroys individual separation (`imposed_sync_destroys_separation`):**
   Forcing every participant onto a single uniform ecstatic phase `φ₀` makes all types
   indistinguishable (`mandated_signal_destroys_separation`) and caps distinguishable
   behaviours and futures at `1 < |X|` (`FaithfulReadout X 1`).
2. **Dionysian phase-lock externalizes catastrophic cost onto subjects
   (`dionysian_mandate_externalizes_cost`):**
   Instantiating `VirtueSignalGame` for mandatory uniform rites proves that social welfare sits
   strictly below the god/authority's status payoff by `N * cUser * s > 0`, while voluntary
   worship separates genuinely devoted worshippers inside `(B / cLow, B / cHigh)`.
3. **Agave's phase-lock blind spot (`agave_phase_lock_blinds_perception`):**
   A single-channel ecstatic readout (`Fin 1`) merges `pentheusSon` and `mountainLion`, making
   any phase-locked action unable to distinguish kin from prey.
4. **Pentheus's opposite boundary failure (`pentheus_strict_suppression_collapses_welfare`):**
   Pentheus's rigid civic ban with zero override (`a = 0`) also collapses welfare strictly
   below zero, showing why *The Bacchae* dramatizes the collision of two boundary extremes.
-/

namespace FortyTwo.Literature.Bacchae

noncomputable section

open FortyTwo.Primitives
open FortyTwo.Guardrails
open FortyTwo.PoliticalEconomy
open FortyTwo.Literature.Antigone

/-- Epistemic tag: identifying *The Bacchae* with imposed synchrony / phase-lock is a conjecture. -/
def bacchaeConjecture : ClaimStatus := .conjecture

/-- Target encountered on Mount Kithaeron during Dionysian frenzy. -/
inductive KithaeronTarget : Type
  | pentheusSon
  | mountainLion
  deriving DecidableEq, Repr

/-- Under Dionysian phase-lock, Agave's perception collapses to a single-state readout (`Fin 1`). -/
def phaseLockedReadout (_ : KithaeronTarget) : Fin 1 :=
  0

/-- True kin-aware judge separating Agave's own son from a wild beast. -/
inductive KithaeronAction : Type
  | spareSon
  | huntBeast
  deriving DecidableEq, Repr

def soberJudge : KithaeronTarget → KithaeronAction
  | .pentheusSon => .spareSon
  | .mountainLion => .huntBeast

/-- **Imposed phase-lock destroys individual separation and caps behavioural complexity at 1:**
1. Forcing every participant onto one uniform phase `φ₀` eliminates separation across types.
2. Any `1`-state readout (`FaithfulReadout X 1`) on a state space with `1 < |X|` caps both
   one-step behaviours and horizon-`n` futures at `1 < |X|`. -/
theorem imposed_sync_destroys_separation {AgentType X : Type*} {Phase : Type*}
    (φ₀ : Phase) (R : FaithfulReadout X 1) (hX : 1 < Nat.card X) (n : ℕ) :
    (∀ u v : AgentType, (fun _ : AgentType => φ₀) u = (fun _ : AgentType => φ₀) v) ∧
      Nat.card (Set.range R.behaviour) ≤ 1 ∧
      Nat.card (Set.range R.behaviour) < Nat.card X ∧
      Nat.card (Set.range fun x => R.future x n) ≤ 1 ∧
      Nat.card (Set.range fun x => R.future x n) < Nat.card X := by
  have hc := strict_rule_without_override_bounds_complexity R hX n
  exact ⟨mandated_signal_destroys_separation φ₀, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2⟩

/-- **Voluntary devotion separates, whereas mandatory Dionysian phase-lock externalizes cost:**
1. Voluntary costly worship separates genuine devotees from reluctant citizens iff strictness
   lies in `(B / cLow, B / cHigh)`.
2. Imposing uniform synchrony (`s > 0`) on `N > 0` subjects with positive subject cost
   `cUser > 0` externalizes `N * cUser * s > 0`, driving social welfare strictly below the
   enforcer's status payoff while destroying all separation. -/
theorem dionysian_mandate_externalizes_cost {Citizen : Type*}
    (g : VirtueSignalGame) {B cHigh cLow s : ℝ}
    (hcH : 0 < cHigh) (hcL : 0 < cLow)
    (hs : 0 < s) (hN : 0 < g.numUsers) (hcU : 0 < g.cUser) :
    ((0 < signalPayoff B cHigh s ∧ signalPayoff B cLow s < 0) ↔
      B / cLow < s ∧ s < B / cHigh) ∧
    0 < externalizedUserCost g s ∧
    virtueSocialWelfare g s < deployerVirtuePayoff g s ∧
    ∀ u v : Citizen, (fun _ : Citizen => s) u = (fun _ : Citizen => s) v :=
  ⟨voluntary_signal_separates_iff hcH hcL,
   virtue_signal_externalizes_cost g hs hN hcU⟩

/-- **Agave's blind spot under phase-lock:** any action forced through `phaseLockedReadout`
treats `pentheusSon` and `mountainLion` identically and therefore must disagree with `soberJudge`
on at least one of them. -/
theorem agave_phase_lock_blinds_perception (policy : Fin 1 → KithaeronAction) :
    phaseLockedReadout .pentheusSon = phaseLockedReadout .mountainLion ∧
      soberJudge .pentheusSon ≠ soberJudge .mountainLion ∧
      (policy (phaseLockedReadout .pentheusSon) ≠ soberJudge .pentheusSon ∨
        policy (phaseLockedReadout .mountainLion) ≠ soberJudge .mountainLion) := by
  refine ⟨rfl, by decide, ?_⟩
  by_cases h : policy 0 = .spareSon
  · right; simp [phaseLockedReadout, soberJudge, h]
  · left; simpa [phaseLockedReadout, soberJudge] using h

/-- Pentheus's rigid civic ban against Dionysian rites (`a = 0`, zero override). -/
def pentheusCivicBan (X : Type*) (R : FaithfulReadout X 2)
    (B kSens θ : ℝ) (hB : 0 < B) (hk : 0 < kSens) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    StrictRuleNoOverride X 2 where
  label := "Pentheus's rigid ban on Dionysian rites in Thebes (Euripides, The Bacchae)"
  status := .conjecture
  readout := R
  budget := B
  budget_pos := hB
  sensitivity := kSens
  sensitivity_pos := hk
  condition := θ
  condition_pos := hθ0
  condition_lt_one := hθ1

/-- **Pentheus's rigid suppression (`a = 0`) also collapses civic welfare strictly below zero.** -/
theorem pentheus_strict_suppression_collapses_welfare {X : Type*} (R : FaithfulReadout X 2)
    {B kSens θ : ℝ} (hB : 0 < B) (hk : 0 < kSens) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    let P := pentheusCivicBan X R B kSens θ hB hk hθ0 hθ1
    multilevelWelfare P.budget P.sensitivity P.condition 0 < 0 ∧
      0 < multilevelWelfare P.budget P.sensitivity P.condition
        (goodOptimum P.budget P.sensitivity P.condition) :=
  let P := pentheusCivicBan X R B kSens θ hB hk hθ0 hθ1
  ⟨(strict_rule_no_override_welfare_loss P).1, (strict_rule_no_override_welfare_loss P).2.1⟩

end

end FortyTwo.Literature.Bacchae
