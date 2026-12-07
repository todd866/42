/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import FortyTwo.PoliticalEconomy

/-!
# Sophocles, *Antigone*: Written Decree Versus Unwritten Law (Rule Without Override)

**CONJECTURE (`antigoneConjecture`):** Reading Creon's decree forbidding the burial of
Polynices (*kērygma*, strictly enforced without exception) against Antigone's appeal to
unwritten divine laws (*agrapta nomima*) and Haemon's plea for flexible judgement as an
instance of the rules-and-good module (`FortyTwo.Primitives` + `FortyTwo.PoliticalEconomy`).

## What the Formal Model Proves

1. **Written decree cannot determine the unwritten good (`creon_decree_cannot_determine_unwritten_law`):**
   A binary friend/traitor decree `R : Ω → Fin 2` on any moral state space with `2 < |Ω|`
   necessarily merges morally distinct situations and cannot determine an `UndefinedGood`.
2. **Complexity cap under no-override enforcement (`creon_no_override_caps_complexity`):**
   Forcing civic conduct through Creon's binary readout with no override caps one-step
   behaviours and horizon-`n` futures at `≤ 2 < |X|`.
3. **No-override equilibrium suffers strict welfare collapse (`creon_no_override_welfare_loss`):**
   Setting individual/familial override agency `a = 0` drives multilevel welfare strictly
   negative (`-k * (θ * B)^2 < 0`), whereas Haemon's interior override (`a = goodOptimum`)
   restores strictly positive welfare with exact gap `(1 + k) * (goodOptimum B k θ)^2`.
-/

namespace FortyTwo.Literature.Antigone

noncomputable section

open FortyTwo.Primitives
open FortyTwo.PoliticalEconomy

/-- Epistemic tag: identifying *Antigone* with the strict-rule / no-override model is a conjecture. -/
def antigoneConjecture : ClaimStatus := .conjecture

/-- Shared formal package for a strict written rule enforced without override (reused across
works, e.g., Creon in *Antigone* and Javert in *Les Misérables*). -/
structure StrictRuleNoOverride (X : Type*) (k : ℕ) where
  /-- Human-readable identification of the enforcer/rule. -/
  label : String
  /-- Epistemic tag (`.conjecture` for textual identifications). -/
  status : ClaimStatus
  /-- Finite `k`-state readout through which conduct is forced with no override. -/
  readout : FaithfulReadout X k
  /-- Coupled agency-vs-coordination budget `B > 0`. -/
  budget : ℝ
  budget_pos : 0 < budget
  /-- Condition-alignment sensitivity `kSens > 0`. -/
  sensitivity : ℝ
  sensitivity_pos : 0 < sensitivity
  /-- Environmental/moral condition parameter `θ ∈ (0, 1)`. -/
  condition : ℝ
  condition_pos : 0 < condition
  condition_lt_one : condition < 1

/-- Creon's binary civic decree (`Fin 2`: loyal citizen vs traitor) enforced with zero override. -/
def creonBinaryDecree (X : Type*) (R : FaithfulReadout X 2)
    (B kSens θ : ℝ) (hB : 0 < B) (hk : 0 < kSens) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    StrictRuleNoOverride X 2 where
  label := "Creon's edict forbidding burial of Polynices (Sophocles, Antigone)"
  status := .conjecture
  readout := R
  budget := B
  budget_pos := hB
  sensitivity := kSens
  sensitivity_pos := hk
  condition := θ
  condition_pos := hθ0
  condition_lt_one := hθ1

/-- **Written decree cannot determine the unwritten law (`UndefinedGood`):**
On any finite moral state space `Ω` with more than 2 distinct states (e.g., distinguishing
civic loyalty, treason, kin funeral obligation, and civic reconciliation), Creon's binary
decree `R : Ω → Fin 2` merges distinct states and cannot determine `G : UndefinedGood Ω Val`. -/
theorem creon_decree_cannot_determine_unwritten_law {Ω Val : Type*} [Fintype Ω]
    (decree : Ω → Fin 2) (unwrittenLaw : UndefinedGood Ω Val) (hΩ : 2 < Fintype.card Ω) :
    ¬ ∃ f : Fin 2 → Val, ∀ ω : Ω, f (decree ω) = unwrittenLaw.eval ω :=
  low_dim_rule_cannot_determine_good decree unwrittenLaw hΩ

/-- **No-override enforcement caps civic complexity:**
Forcing behaviour through Creon's `2`-state decree without override caps distinguishable
behaviours and horizon-`n` futures at `2 < Nat.card X`. -/
theorem creon_no_override_caps_complexity {X : Type*} (C : StrictRuleNoOverride X 2)
    (hX : 2 < Nat.card X) (n : ℕ) :
    Nat.card (Set.range C.readout.behaviour) ≤ 2 ∧
      Nat.card (Set.range C.readout.behaviour) < Nat.card X ∧
      Nat.card (Set.range fun x => C.readout.future x n) ≤ 2 ∧
      Nat.card (Set.range fun x => C.readout.future x n) < Nat.card X :=
  strict_rule_without_override_bounds_complexity C.readout hX n

/-- **No-override equilibrium suffers strict welfare loss:**
Under any `StrictRuleNoOverride` instance `S`, enforcing the rule strictly (`a = 0`) yields
strictly negative multilevel welfare, whereas permitting the interior override
`goodOptimum S.budget S.sensitivity S.condition` yields strictly positive welfare, with exact
welfare loss `(1 + S.sensitivity) * (goodOptimum S.budget S.sensitivity S.condition)^2`. -/
theorem strict_rule_no_override_welfare_loss {X : Type*} {k : ℕ}
    (S : StrictRuleNoOverride X k) :
    multilevelWelfare S.budget S.sensitivity S.condition 0 < 0 ∧
      0 < multilevelWelfare S.budget S.sensitivity S.condition
        (goodOptimum S.budget S.sensitivity S.condition) ∧
      multilevelWelfare S.budget S.sensitivity S.condition
          (goodOptimum S.budget S.sensitivity S.condition) -
        multilevelWelfare S.budget S.sensitivity S.condition 0 =
        (1 + S.sensitivity) * (goodOptimum S.budget S.sensitivity S.condition) ^ 2 := by
  have hB := S.budget_pos
  have hk := S.sensitivity_pos
  have hθ0 := S.condition_pos
  have hθ1 := S.condition_lt_one
  refine ⟨?_, ?_, ?_⟩
  · rw [total_rule_collapses_welfare]
    have hpos : 0 < S.sensitivity * (S.condition * S.budget) ^ 2 :=
      mul_pos hk (sq_pos_of_pos (mul_pos hθ0 hB))
    linarith
  · have hdiff := multilevelWelfare_diff_from_optimum
      (B := S.budget) (k := S.sensitivity) (θ := S.condition)
      (a := S.condition * S.budget) (by linarith)
    have hpos_at_theta : 0 < multilevelWelfare S.budget S.sensitivity S.condition
        (S.condition * S.budget) := by
      unfold multilevelWelfare
      have : S.condition * S.budget * (S.budget - S.condition * S.budget) -
          S.sensitivity * (S.condition * S.budget - S.condition * S.budget) ^ 2 =
          S.condition * (1 - S.condition) * S.budget ^ 2 := by ring
      rw [this]
      exact mul_pos (mul_pos hθ0 (sub_pos.mpr hθ1)) (sq_pos_of_pos hB)
    have hnn : 0 ≤ (1 + S.sensitivity) *
        (S.condition * S.budget - goodOptimum S.budget S.sensitivity S.condition) ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    linarith
  · have hdiff := multilevelWelfare_diff_from_optimum
      (B := S.budget) (k := S.sensitivity) (θ := S.condition) (a := 0) (by linarith)
    rw [hdiff]
    ring

/-- **Creon's no-override equilibrium vs Haemon's interior override:**
Direct specialization of `strict_rule_no_override_welfare_loss` to Creon's binary decree. -/
theorem creon_no_override_equilibrium_welfare_loss {X : Type*} (R : FaithfulReadout X 2)
    {B kSens θ : ℝ} (hB : 0 < B) (hk : 0 < kSens) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    let C := creonBinaryDecree X R B kSens θ hB hk hθ0 hθ1
    multilevelWelfare C.budget C.sensitivity C.condition 0 < 0 ∧
      0 < multilevelWelfare C.budget C.sensitivity C.condition
        (goodOptimum C.budget C.sensitivity C.condition) :=
  let C := creonBinaryDecree X R B kSens θ hB hk hθ0 hθ1
  ⟨(strict_rule_no_override_welfare_loss C).1, (strict_rule_no_override_welfare_loss C).2.1⟩

end

end FortyTwo.Literature.Antigone
