/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import FortyTwo.Literature.Antigone

/-!
# Victor Hugo, *Les Misérables*: Inspector Javert as the Rule Held as the Good

**CONJECTURE (`lesMiserablesConjecture`):** Reading Inspector Javert — whose entire moral
identity identifies the penal code with the absolute good, and who collapses into the Seine
after Jean Valjean spares his life at the barricade and rescues Marius — as an instance of
`StrictRuleNoOverride` (the exact same strict-rule failure as Creon in *Antigone*) together
with a formal proof of the rule-vs-good contradiction.

## What the Formal Model Proves

1. **Penal classification cannot determine the good (`javert_code_cannot_determine_good`):**
   A binary penal classifier `code : Ω → Fin 2` (law-abiding vs convict/recidivist) on any
   human moral state space `Ω` with `2 < |Ω|` necessarily merges distinct moral realities
   and cannot determine `UndefinedGood`.
2. **Strict-rule welfare collapse (`javert_no_override_welfare_loss`):**
   Instantiating `Antigone.StrictRuleNoOverride`, Javert's zero-override enforcement (`a = 0`)
   drives multilevel welfare strictly negative while capping distinguishable behaviours.
3. **Javert's Seine contradiction (`javert_rule_good_contradiction`):**
   Any agent holding *both* (i) that moral goodness factors identically through the finite
   penal code (`∀ ω, G.eval ω = verdict (code ω)`) and (ii) the witnessed empirical fact
   from the barricade that two identically classified convicts (`code x = code y`) differ
   in actual goodness (`G.eval x ≠ G.eval y`) derives `False`. When an agent refuses to
   abandon (i) and cannot unsee (ii), the internal model breaks.
-/

namespace FortyTwo.Literature.LesMiserables

noncomputable section

open FortyTwo.Primitives
open FortyTwo.PoliticalEconomy
open FortyTwo.Literature.Antigone

/-- Epistemic tag: identifying Javert with `StrictRuleNoOverride` is a conjecture. -/
def lesMiserablesConjecture : ClaimStatus := .conjecture

/-- **CONJECTURE:** Inspector Javert's rigid binary penal classification (`Fin 2`:
compliant citizen vs convict/outlaw) enforced with zero override. -/
def javertPenalCode (X : Type*) (R : FaithfulReadout X 2)
    (B kSens θ : ℝ) (hB : 0 < B) (hk : 0 < kSens) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    StrictRuleNoOverride X 2 where
  label := "Inspector Javert's strict penal code without override (Victor Hugo, Les Misérables)"
  status := .conjecture
  readout := R
  budget := B
  budget_pos := hB
  sensitivity := kSens
  sensitivity_pos := hk
  condition := θ
  condition_pos := hθ0
  condition_lt_one := hθ1

/-- **Javert's binary penal code cannot determine human moral worth (`UndefinedGood`).** -/
theorem javert_code_cannot_determine_good {Ω Val : Type*} [Fintype Ω]
    (penalCode : Ω → Fin 2) (G : UndefinedGood Ω Val) (hΩ : 2 < Fintype.card Ω) :
    ¬ ∃ f : Fin 2 → Val, ∀ ω : Ω, f (penalCode ω) = G.eval ω :=
  low_dim_rule_cannot_determine_good penalCode G hΩ

/-- **Javert's zero-override enforcement collapses multilevel welfare below zero.** -/
theorem javert_no_override_welfare_loss {X : Type*} (R : FaithfulReadout X 2)
    {B kSens θ : ℝ} (hB : 0 < B) (hk : 0 < kSens) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    let J := javertPenalCode X R B kSens θ hB hk hθ0 hθ1
    multilevelWelfare J.budget J.sensitivity J.condition 0 < 0 ∧
      0 < multilevelWelfare J.budget J.sensitivity J.condition
        (goodOptimum J.budget J.sensitivity J.condition) :=
  let J := javertPenalCode X R B kSens θ hB hk hθ0 hθ1
  ⟨(strict_rule_no_override_welfare_loss J).1, (strict_rule_no_override_welfare_loss J).2.1⟩

/-- **Javert's collapse theorem (divergence of rule and good):**
If an agent identifies moral goodness with a readout through a finite code
(`∃ verdict, ∀ ω, verdict (penalCode ω) = G.eval ω`), AND encounters a concrete witness
(Jean Valjean sparing Javert at the barricade) where two individuals share the exact same
penal tag (`penalCode convictA = penalCode valjean`) yet hold distinct moral realities
(`G.eval convictA ≠ G.eval valjean`), the conjunction is inconsistent (`False`). -/
theorem javert_rule_good_contradiction {Ω Val : Type*}
    (penalCode : Ω → Fin 2) (G : UndefinedGood Ω Val)
    (hRuleIsGood : ∃ verdict : Fin 2 → Val, ∀ ω : Ω, verdict (penalCode ω) = G.eval ω)
    (hBarricadeWitness : ∃ x y : Ω, penalCode x = penalCode y ∧ G.eval x ≠ G.eval y) :
    False := by
  obtain ⟨verdict, hfac⟩ := hRuleIsGood
  obtain ⟨x, y, hsame, hdiff⟩ := hBarricadeWitness
  apply hdiff
  rw [← hfac x, ← hfac y, hsame]

/-- **Necessity of the divergence witness on any rich human state space (`2 < |Ω|`):**
On any finite moral state space with more than 2 distinct states, a barricade-style
divergence witness `x, y` with `penalCode x = penalCode y ∧ G.eval x ≠ G.eval y`
ALWAYS exists. -/
theorem barricade_divergence_witness_always_exists {Ω Val : Type*} [Fintype Ω]
    (penalCode : Ω → Fin 2) (G : UndefinedGood Ω Val) (hΩ : 2 < Fintype.card Ω) :
    ∃ x y : Ω, penalCode x = penalCode y ∧ G.eval x ≠ G.eval y := by
  obtain ⟨x, y, hxy, hcode⟩ := low_dim_rule_merges_states penalCode hΩ
  exact ⟨x, y, hcode, fun h => hxy (G.separates h)⟩

end

end FortyTwo.Literature.LesMiserables
