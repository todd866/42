/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Tactic

/-!
# Risk-sensitive foraging: the energy-budget rule

Stephens (1981, *The logic of risk-sensitive foraging preferences*, Animal Behaviour 29,
628–629 [verify]); Stephens & Krebs (1986, *Foraging Theory*,
ch. 6 [verify]). Applied to human foragers and farmers by Winterhalder (1986 [verify]) and
Winterhalder, Lu & Tucker (1999, *Risk-sensitive adaptive tactics: models and evidence from
subsistence studies in biology and anthropology*, Journal of Archaeological Research 7,
301–348 [verify]).

## Model (DEFINITION)

A forager must gather at least `R` (the requirement: a household's needs before a lean season,
say) to avoid shortfall. A safe option returns `m` for sure. A variable option has the same
mean: `m + d` or `m - d` with probability `1/2` each (`d > 0`). The forager maximises the
probability of meeting the requirement.

## Main results

* `variable_better_iff` (BRIDGE): the variable option has strictly higher success probability
  iff `m < R ≤ m + d`: expected return below the requirement, and a good draw meets it.
* `safe_better_iff` (BRIDGE): the safe option is strictly better iff `m - d < R ≤ m`: expected
  return meets the requirement, and a bad draw does not.
* Otherwise the two are tied (`tie_iff`).
* `locationScale_rule` (BRIDGE): for any return `m + σ Z` with `Z` having a strictly increasing
  distribution function `F`, the upper-tail value `1 - F((R - m)/σ)` (the success probability
  when `F` is continuous)
  strictly rises with `σ` when `m < R` and strictly falls when `m > R`.
-/

namespace Anthro.Behaviour.RiskSensitive

noncomputable section

open scoped Classical in
/-- DEFINITION. Success probability of the safe option. -/
def pSafe (m R : ℝ) : ℝ := if R ≤ m then 1 else 0

open scoped Classical in
/-- DEFINITION. Success probability of the two-point variable option. -/
def pVar (m d R : ℝ) : ℝ := ((if R ≤ m + d then 1 else 0) + (if R ≤ m - d then 1 else 0)) / 2

/-- BRIDGE (Stephens 1981). With `d > 0`, the variable option is strictly better iff
`m < R ≤ m + d`. -/
theorem variable_better_iff {m d R : ℝ} (hd : 0 < d) :
    pSafe m R < pVar m d R ↔ m < R ∧ R ≤ m + d := by
  unfold pSafe pVar
  by_cases h1 : R ≤ m - d
  · have h2 : R ≤ m := by linarith
    have h3 : R ≤ m + d := by linarith
    simp only [ite_eq_left h1, ite_eq_left h2, ite_eq_left h3]
    constructor
    · intro h; norm_num at h
    · rintro ⟨a, -⟩; linarith
  · by_cases h2 : R ≤ m
    · have h3 : R ≤ m + d := by linarith
      simp only [ite_eq_right h1, ite_eq_left h2, ite_eq_left h3]
      constructor
      · intro h; norm_num at h
      · rintro ⟨a, -⟩; linarith
    · by_cases h3 : R ≤ m + d
      · simp only [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
        constructor
        · intro _; exact ⟨lt_of_not_ge h2, h3⟩
        · intro _; norm_num
      · simp only [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
        constructor
        · intro h; norm_num at h
        · rintro ⟨-, b⟩; exact absurd b h3

/-- BRIDGE (Stephens 1981). With `d > 0`, the safe option is strictly better iff
`m - d < R ≤ m`. -/
theorem safe_better_iff {m d R : ℝ} (hd : 0 < d) :
    pVar m d R < pSafe m R ↔ m - d < R ∧ R ≤ m := by
  unfold pSafe pVar
  by_cases h1 : R ≤ m - d
  · have h2 : R ≤ m := by linarith
    have h3 : R ≤ m + d := by linarith
    simp only [ite_eq_left h1, ite_eq_left h2, ite_eq_left h3]
    constructor
    · intro h; norm_num at h
    · rintro ⟨a, -⟩; linarith
  · by_cases h2 : R ≤ m
    · have h3 : R ≤ m + d := by linarith
      simp only [ite_eq_right h1, ite_eq_left h2, ite_eq_left h3]
      constructor
      · intro _; exact ⟨lt_of_not_ge h1, h2⟩
      · intro _; norm_num
    · by_cases h3 : R ≤ m + d
      · simp only [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
        constructor
        · intro h; norm_num at h
        · rintro ⟨-, b⟩; exact absurd b h2
      · simp only [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
        constructor
        · intro h; norm_num at h
        · rintro ⟨-, b⟩; exact absurd b h2

/-- PROVED. The options tie iff `R ≤ m - d` or `m + d < R`. -/
theorem tie_iff {m d R : ℝ} (hd : 0 < d) : pVar m d R = pSafe m R ↔ R ≤ m - d ∨ m + d < R := by
  have h1 := variable_better_iff (m := m) (R := R) hd
  have h2 := safe_better_iff (m := m) (R := R) hd
  constructor
  · intro h
    by_contra hc; push Not at hc
    by_cases hR : R ≤ m
    · exact absurd (h2.mpr ⟨hc.1, hR⟩) (by rw [h]; exact lt_irrefl _)
    · exact absurd (h1.mpr ⟨lt_of_not_ge hR, hc.2⟩) (by rw [h]; exact lt_irrefl _)
  · intro h
    rcases lt_trichotomy (pVar m d R) (pSafe m R) with hl | he | hg
    · obtain ⟨a, b⟩ := h2.mp hl; rcases h with h | h <;> linarith
    · exact he
    · obtain ⟨a, b⟩ := h1.mp hg; rcases h with h | h <;> linarith

/-- DEFINITION. Success probability for the return `m + σ Z`, `Z` with distribution function
`F`: `P(m + σ Z ≥ R) = 1 - F((R - m)/σ)` (taking `F` continuous). -/
def pLS (F : ℝ → ℝ) (m σ R : ℝ) : ℝ := 1 - F ((R - m) / σ)

/-- BRIDGE (Stephens & Krebs 1986). With `F` strictly increasing and `0 < σ₁ < σ₂`: if the
mean is below the requirement, the more variable option succeeds strictly more often; if
above, strictly less often. -/
theorem locationScale_rule {F : ℝ → ℝ} (hF : StrictMono F) {m R σ₁ σ₂ : ℝ} (h₁ : 0 < σ₁)
    (h₁₂ : σ₁ < σ₂) :
    (m < R → pLS F m σ₁ R < pLS F m σ₂ R) ∧ (R < m → pLS F m σ₂ R < pLS F m σ₁ R) := by
  have h₂ : 0 < σ₂ := h₁.trans h₁₂
  unfold pLS
  constructor
  · intro h
    have : (R - m) / σ₂ < (R - m) / σ₁ := div_lt_div_of_pos_left (by linarith) h₁ h₁₂
    linarith [hF this]
  · intro h
    have : (R - m) / σ₁ < (R - m) / σ₂ := by
      rw [div_lt_div_iff₀ h₁ h₂]; nlinarith
    linarith [hF this]

end

end Anthro.Behaviour.RiskSensitive
