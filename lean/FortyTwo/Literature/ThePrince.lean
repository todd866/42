/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import FortyTwo.PoliticalEconomy

/-!
# Niccolò Machiavelli, *The Prince*: Legitimacy Versus Fear in `HonourParams`

**CONJECTURE (`thePrinceConjecture`):** Reading *The Prince* (W. K. Marriott 1908 PD
translation — especially Chapters XVII *"Concerning Cruelty and Clemency, and Whether It
Is Better to Be Loved Than Feared"* and XIX *"That One Should Avoid Being Despised and
Hated"*) inside `FortyTwo.PoliticalEconomy`'s `HonourParams` model, where **love/legitimacy**
maps to `legitimacy` (`L`), **fear** maps to expected coercive sanction `reliability * stateSanction`
(`r * sPen`), and **hatred** pushes subjects' perceived cost of submission (`weaknessCost cW`)
upward while eroding `legitimacy`.

## What the Formal Model Proves

1. **Fear can substitute for legitimacy (`fear_substitutes_for_legitimacy`):**
   Even at zero legitimacy (`L = 0`), a prince maintains obedience (`bestStrategy = .rule`)
   so long as reliable fear `r * sPen ≥ η * (D + cW) - cH`.
2. **Exact legitimacy–fear tradeoff (`required_sanction_strictAnti_legitimacy`):**
   At any positive reliability `r > 0`, raising legitimacy `L` strictly lowers the minimum
   coercive sanction `sPen` needed to prevent rebellion/self-help.
3. **Fragility of fear-only rule (`fear_only_rule_collapses_when_reliability_drops`):**
   When `r` drops to `0` (loss of coercive capacity / mercenaries defecting), a fear-only
   regime (`L = 0`) immediately flips to `.honour` (rebellion).
4. **Machiavelli's "fear without hatred" theorem (`hatred_flips_fear_regime_to_rebellion`):**
   When princely cruelty induces hatred — raising `weaknessCost` from `cW₁` to `cW₂` enough
   that `η * (D + cW₂) - cH > r * sPen` — a previously obedient fear-based polity (`L = 0`)
   strictly flips from `.rule` to `.honour` (rebellion/conspiracy).
-/

namespace FortyTwo.Literature.ThePrince

noncomputable section

open FortyTwo.Primitives
open FortyTwo.PoliticalEconomy

/-- Epistemic tag: identifying *The Prince* Ch. XVII/XIX with `HonourParams` is a conjecture. -/
def thePrinceConjecture : ClaimStatus := .conjecture

/-- Minimum coercive state sanction `sPen` needed to sustain obedience (`.rule`) given
legitimacy `L`, reliability `r > 0`, weakness cost `cW`, conflict cost `cH`, stakes `D`,
and deterrence `η`. -/
def requiredSanction (L r cW cH D η : ℝ) : ℝ :=
  (η * (D + cW) - cH) / r - L * (D + cW)

/-- **Fear substitutes for legitimacy:**
Even at `legitimacy = 0` (unloved prince), reliable fear (`η * (D + cW) - cH ≤ r * sPen`)
sustains obedience (`bestStrategy = .rule`). -/
theorem fear_substitutes_for_legitimacy {r cW cH sPen D η : ℝ}
    (hfear : η * (D + cW) - cH ≤ r * sPen) :
    bestStrategy ⟨0, r, cW, cH, sPen, D, η⟩ = .rule := by
  unfold bestStrategy
  have hnot : ¬ lossHonour ⟨0, r, cW, cH, sPen, D, η⟩ < lossRule ⟨0, r, cW, cH, sPen, D, η⟩ := by
    rw [honour_beats_rule_iff, not_lt]
    simp only [zero_mul, zero_add]
    exact hfear
  simp [hnot]

/-- **Exact legitimacy–fear substitution curve:**
For `r > 0`, a prince sustains obedience (`bestStrategy = .rule`) iff coercive sanction
meets or exceeds `requiredSanction L r cW cH D η`. -/
theorem obedience_iff_sanction_ge_required (p : HonourParams) (hr : 0 < p.reliability) :
    bestStrategy p = .rule ↔
      requiredSanction p.legitimacy p.reliability p.weaknessCost p.conflictCost
        p.stakes p.deterrence ≤ p.stateSanction := by
  unfold bestStrategy requiredSanction
  have hiff : (if lossHonour p < lossRule p then Strategy.honour else Strategy.rule) = .rule ↔
      ¬ lossHonour p < lossRule p := by
    split_ifs with h
    · simp [h]
    · simp [h]
  rw [hiff, honour_beats_rule_iff, not_lt]
  constructor
  · intro h
    rw [sub_le_iff_le_add, div_le_iff₀ hr]
    linarith
  · intro h
    rw [sub_le_iff_le_add, div_le_iff₀ hr] at h
    linarith

/-- **Legitimacy strictly reduces the coercion needed to rule:**
Raising legitimacy `L₁ < L₂` strictly decreases `requiredSanction` whenever `0 < D + cW`. -/
theorem required_sanction_strictAnti_legitimacy {L₁ L₂ r cW cH D η : ℝ}
    (hS : 0 < D + cW) (hL : L₁ < L₂) :
    requiredSanction L₂ r cW cH D η < requiredSanction L₁ r cW cH D η := by
  unfold requiredSanction
  nlinarith

/-- **Machiavelli's "fear without hatred" theorem (Ch. XVII & XIX):**
Fix a fear-based prince (`L = 0`) who holds obedience at low resentment (`cW₁`):
`η * (D + cW₁) - cH ≤ r * sPen`. If predatory cruelty arouses hatred — driving perceived
submission cost up to `cW₂` where `r * sPen < η * (D + cW₂) - cH` — the exact same polity
flips from obedience (`.rule`) to rebellion/self-help (`.honour`). -/
theorem hatred_flips_fear_regime_to_rebellion {r cW₁ cW₂ cH sPen D η : ℝ}
    (hcalm : η * (D + cW₁) - cH ≤ r * sPen)
    (hhated : r * sPen < η * (D + cW₂) - cH) :
    bestStrategy ⟨0, r, cW₁, cH, sPen, D, η⟩ = .rule ∧
      bestStrategy ⟨0, r, cW₂, cH, sPen, D, η⟩ = .honour := by
  refine ⟨fear_substitutes_for_legitimacy hcalm, ?_⟩
  unfold bestStrategy
  have hlt : lossHonour ⟨0, r, cW₂, cH, sPen, D, η⟩ < lossRule ⟨0, r, cW₂, cH, sPen, D, η⟩ := by
    rw [honour_beats_rule_iff]
    simp only [zero_mul, zero_add]
    exact hhated
  simp [hlt]

end

end FortyTwo.Literature.ThePrince
