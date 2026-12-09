/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Tactic

/-!
# Plea bargaining as screening

Stylised (after the screening literature on plea bargaining, e.g. Grossman and Katz (1983),
"Plea Bargaining and Social Welfare", *American Economic Review* 73 [verify]). A prosecutor (a
person) offers a sentence `s` in exchange for a guilty plea. A defendant who goes to trial faces
sentence `S > 0` if convicted, with conviction probability `π_g` if guilty and `π_i` if innocent,
`0 ≤ π_i < π_g ≤ 1`. Defendants are risk-neutral and accept iff `s ≤ π·S` (DEFINITION; ties
accept).

* `separates_iff` (PROVED): the guilty accept and the innocent reject iff `π_i S < s ≤ π_g S`;
  `separating_offer_exists` (PROVED): this region is nonempty.
* `innocent_pleads` (PROVED): for `s ≤ π_i S` both types accept, so innocent defendants are
  convicted by plea.
* The prosecutor's payoff (NAMED PREMISE: expected sentence imposed, less a cost `κ ≥ 0` per
  trial; a share `θ` of defendants is guilty). `prosecutor_best` (PROVED): no offer beats the
  better of the pooling offer `π_i S` (payoff `π_i S`) and the separating offer `π_g S`
  (payoff `θπ_g S + (1 - θ)(π_i S - κ)`). `pooling_preferred_iff` (PROVED): pooling is strictly
  better iff `(1 - θ)κ > θ(π_g - π_i)S`; at that offer every innocent defendant pleads guilty.

Reading (THESIS): when trials are costly relative to the evidential gap between guilty and
innocent defendants, a prosecutor who weighs sentences against trial costs is drawn to offers
that innocent people accept.
-/

namespace FortyTwo.Law.Enforcement.Plea

/-- **DEFINITION. A defendant with conviction probability `π` accepts `s`** iff `s ≤ π·S`. -/
def Accepts (π S s : ℝ) : Prop := s ≤ π * S

/-- **PROVED. Separation.** The guilty accept and the innocent reject iff `π_i S < s ≤ π_g S`. -/
theorem separates_iff {πg πi S s : ℝ} :
    (Accepts πg S s ∧ ¬ Accepts πi S s) ↔ πi * S < s ∧ s ≤ πg * S := by
  unfold Accepts; rw [not_le]; exact and_comm

/-- **PROVED. A separating offer exists** when `S > 0` and `π_i < π_g` (for example `s = π_g S`). -/
theorem separating_offer_exists {πg πi S : ℝ} (hS : 0 < S) (hπ : πi < πg) :
    ∃ s, Accepts πg S s ∧ ¬ Accepts πi S s :=
  ⟨πg * S, separates_iff.mpr ⟨mul_lt_mul_of_pos_right hπ hS, le_rfl⟩⟩

/-- **PROVED. Innocent people plead.** For `s ≤ π_i S` (with `S ≥ 0`, `π_i ≤ π_g`) both the
innocent and the guilty accept. -/
theorem innocent_pleads {πg πi S s : ℝ} (hS : 0 ≤ S) (hπ : πi ≤ πg) (hs : s ≤ πi * S) :
    Accepts πi S s ∧ Accepts πg S s :=
  ⟨hs, le_trans hs (mul_le_mul_of_nonneg_right hπ hS)⟩

/-- **DEFINITION. The prosecutor's expected payoff per defendant** from offer `s`: sentences
imposed by plea or at trial, less `κ` per trial, with a share `θ` guilty. -/
noncomputable def payoff (πg πi S κ θ s : ℝ) : ℝ :=
  (if s ≤ πg * S then θ * s else θ * (πg * S - κ)) +
    (if s ≤ πi * S then (1 - θ) * s else (1 - θ) * (πi * S - κ))

/-- **PROVED. The pooling offer `π_i S` earns `π_i S`.** -/
theorem payoff_pool {πg πi S κ θ : ℝ} (hS : 0 ≤ S) (hπ : πi ≤ πg) :
    payoff πg πi S κ θ (πi * S) = πi * S := by
  unfold payoff
  have h1 : πi * S ≤ πg * S := mul_le_mul_of_nonneg_right hπ hS
  simp only [h1, le_refl, ite_true]; ring

/-- **PROVED. The separating offer `π_g S` earns `θπ_g S + (1 - θ)(π_i S - κ)`.** -/
theorem payoff_sep {πg πi S κ θ : ℝ} (hS : 0 < S) (hπ : πi < πg) :
    payoff πg πi S κ θ (πg * S) = θ * (πg * S) + (1 - θ) * (πi * S - κ) := by
  unfold payoff
  have h2 : ¬ πg * S ≤ πi * S := not_le.mpr (mul_lt_mul_of_pos_right hπ hS)
  simp only [le_refl, ite_true, h2, ite_false]

/-- **PROVED. The prosecutor's best offer is pooling or separating.** With `θ ∈ [0, 1]`,
`κ ≥ 0`, `S ≥ 0`, `π_i ≤ π_g`, every offer earns at most the larger of `π_i S` and
`θπ_g S + (1 - θ)(π_i S - κ)`. -/
theorem prosecutor_best {πg πi S κ θ : ℝ} (hS : 0 ≤ S) (hπ : πi ≤ πg) (hκ : 0 ≤ κ)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (s : ℝ) :
    payoff πg πi S κ θ s ≤ max (πi * S) (θ * (πg * S) + (1 - θ) * (πi * S - κ)) := by
  have h1 : 0 ≤ 1 - θ := by linarith
  have hgi : πi * S ≤ πg * S := mul_le_mul_of_nonneg_right hπ hS
  unfold payoff
  split_ifs with hg hi hi
  · -- both plead: payoff `s ≤ π_i S`
    apply le_max_of_le_left; linarith
  · -- separating region: `θ s + (1-θ)(π_i S - κ) ≤ θ π_g S + …`
    apply le_max_of_le_right
    have := mul_le_mul_of_nonneg_left hg hθ0
    linarith
  · exact absurd (le_trans hi hgi) hg
  · -- everyone to trial
    apply le_max_of_le_right
    nlinarith

/-- **PROVED. When the prosecutor prefers pooling.** Pooling earns strictly more than separating
iff `θ(π_g - π_i)S < (1 - θ)κ`; at the pooling offer every innocent defendant pleads guilty
(`innocent_pleads`). -/
theorem pooling_preferred_iff {πg πi S κ θ : ℝ} :
    θ * (πg * S) + (1 - θ) * (πi * S - κ) < πi * S ↔ θ * (πg - πi) * S < (1 - θ) * κ := by
  constructor <;> intro h <;> nlinarith

end FortyTwo.Law.Enforcement.Plea
