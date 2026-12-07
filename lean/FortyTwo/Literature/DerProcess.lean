/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import FortyTwo.PoliticalEconomy

/-!
# Franz Kafka, *Der Process* (German original, 1925): Enforcement Without Legible Rules

**CONJECTURE (`derProcessConjecture`):** Reading Franz Kafka's *Der Process* (German
original, 1925, Public Domain) — where Josef K. is arrested without charge (*"Jemand mußte
Josef K. verleumdet haben"*), subjected to an opaque court whose laws are kept secret
(*"die Gesetze ... bleiben geheim"*), and meets the priest's parable *Vor dem Gesetz* —
as the **exact opposite boundary failure** to Creon and Javert: **arbitrary enforcement /
override without a legible code**.

## What the Formal Model Proves

1. **Mirror boundary welfare collapse (`kafka_override_without_code_collapses_welfare`):**
   While strict rule without override sits at `a = 0`, arbitrary unconstrained authority
   without legible rules sits at `a = B`, driving `multilevelWelfare B k θ B < 0` with
   exact mirror symmetry at `θ = 1/2` (`mirror_collapse_symmetry`).
2. **Zero return to compliance (`josef_k_compliance_strictly_wasteful`):**
   Under an `IllegibleTribunal`, every positive compliance or petitioning effort `c > 0`
   (hiring Advokat Huld, drafting an exhaustive *Eingabe*, consulting Titorelli) strictly
   reduces Josef K.'s expected payoff by `c` without altering conviction hazard.
3. **Unlearnability of secret law (`secret_law_unlearnable_by_subject`):**
   Whenever two hidden court states produce identical observations for Josef K. (`obs s₁ = obs s₂`)
   yet opposite verdicts (`verdict s₁ ≠ verdict s₂`), NO compliance strategy factoring
   through Josef K.'s observations can reliably predict or satisfy the court.
-/

namespace FortyTwo.Literature.DerProcess

noncomputable section

open FortyTwo.Primitives
open FortyTwo.PoliticalEconomy

/-- Epistemic tag: identifying *Der Process* with the illegible-enforcement model is a conjecture. -/
def derProcessConjecture : ClaimStatus := .conjecture

/-- **Unconstrained arbitrary authority (`a = B`, override without code) collapses multilevel
welfare below zero, symmetrically to strict rule without override (`a = 0`).** -/
theorem kafka_override_without_code_collapses_welfare {B k θ : ℝ}
    (hB : 0 < B) (hk : 0 < k) (hθ1 : θ < 1) :
    multilevelWelfare B k θ B < 0 ∧
      multilevelWelfare B k (1 / 2) 0 = multilevelWelfare B k (1 / 2) B ∧
      0 < multilevelWelfare B k (1 / 2) (B / 2) := by
  have hsym := mirror_collapse_symmetry hB hk.le
  refine ⟨?_, hsym.1, hsym.2.2⟩
  rw [unconstrained_agency_collapses_welfare]
  have hpos : 0 < k * ((1 - θ) * B) ^ 2 :=
    mul_pos hk (sq_pos_of_pos (mul_pos (sub_pos.mpr hθ1) hB))
  linarith

/-- **Compliance effort under an illegible court has strictly negative net return:**
Any positive effort `c > 0` spent trying to satisfy unstated rules lowers Josef K.'s
payoff by exactly `c` with zero reduction in conviction hazard. -/
theorem josef_k_compliance_strictly_wasteful (T : IllegibleTribunal)
    (endowment : ℝ) {c : ℝ} (hc : 0 < c) :
    illegiblePayoff T endowment c < illegiblePayoff T endowment 0 ∧
      illegiblePayoff T endowment 0 - illegiblePayoff T endowment c = c :=
  illegible_enforcement_zero_compliance_return T endowment hc

/-- **Epistemic unlearnability of secret law (*Vor dem Gesetz* / hidden statutes):**
If the court's hidden state space admits two states `s₁, s₂` indistinguishable under Josef K.'s
observation map (`obs s₁ = obs s₂`) that yield different verdicts (`verdict s₁ ≠ verdict s₂`),
then no strategy `strat : Obs → Verdict` can match the court's verdict on all states. -/
theorem secret_law_unlearnable_by_subject {State Obs Verdict : Type*}
    (obs : State → Obs) (verdict : State → Verdict)
    (hsecret : ∃ s₁ s₂ : State, obs s₁ = obs s₂ ∧ verdict s₁ ≠ verdict s₂) :
    ¬ ∃ strat : Obs → Verdict, ∀ s : State, strat (obs s) = verdict s := by
  rintro ⟨strat, hstrat⟩
  obtain ⟨s₁, s₂, hobs, hverd⟩ := hsecret
  apply hverd
  rw [← hstrat s₁, ← hstrat s₂, hobs]

/-- **Opaque court with constant observation (`Obs = Unit`) is unlearnable whenever both
acquittal and conviction exist.** -/
theorem opaque_court_unlearnable {State : Type*}
    (verdict : State → Bool) (hAcq : ∃ s, verdict s = false) (hConv : ∃ s, verdict s = true) :
    ¬ ∃ strat : Unit → Bool, ∀ s : State, strat () = verdict s := by
  obtain ⟨s₁, hs₁⟩ := hAcq
  obtain ⟨s₂, hs₂⟩ := hConv
  exact secret_law_unlearnable_by_subject (fun _ => ()) verdict
    ⟨s₁, s₂, rfl, by rw [hs₁, hs₂]; decide⟩

end

end FortyTwo.Literature.DerProcess
