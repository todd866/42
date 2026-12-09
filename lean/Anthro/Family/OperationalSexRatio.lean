/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Tactic

/-!
# Potential reproductive rate and the operational sex ratio

Time-in / time-out model of Clutton-Brock & Parker (1992, *Potential reproductive rates and
the operation of sexual selection*, Quarterly Review of Biology 67, 437–456 [verify]); the
operational sex ratio is from Emlen & Oring (1977, Science 197, 215–223 [verify]).

## Model (DEFINITION)

There are `N_m` adult men and `N_f` adult women. Each conception takes one man and one woman
out of the mating pool, for times `T_m` and `T_f` (time out: pregnancy, lactation and care
for women; whatever the corresponding time is for men). The potential reproductive rate of
each sex is `1 / T`. In a steady state with `M ≥ 0` conceptions per unit time, `M T_m` men and
`M T_f` women are out. The available numbers are `A_m = N_m - M T_m` and `A_f = N_f - M T_f`.
The one structural premise is that every conception involves exactly one of each sex, so
the same `M` appears in both. The operational sex ratio is `A_m / A_f`.

## Main results

* `osr_male_biased_iff` (PROVED): more men than women are available iff
  `N_f - N_m < M (T_f - T_m)`.
* `higher_prr_more_available` (BRIDGE): with an equal adult sex ratio, `M > 0`, `T_m > 0` and `T_f > 0`, men are in
  excess in the mating pool iff their potential reproductive rate is higher (`T_m < T_f`).
* `competition_stronger` (PROVED): then each available man faces more same-sex competitors
  per available partner than each available woman does (`A_f/A_m < 1 < A_m/A_f`).

Not attempted: the Bateman gradient (regression of reproductive success on mating success).
-/

namespace Anthro.Family.OperationalSexRatio

noncomputable section

/-- DEFINITION. Number available to mate, for a sex with `N` adults and time out `T`, at
conception rate `M`. -/
def available (N T M : ℝ) : ℝ := N - M * T

/-- PROVED. More men than women are available iff `N_f - N_m < M (T_f - T_m)`. -/
theorem osr_male_biased_iff (Nm Nf Tm Tf M : ℝ) :
    available Nf Tf M < available Nm Tm M ↔ Nf - Nm < M * (Tf - Tm) := by
  unfold available
  constructor <;> intro h <;> linarith

/-- BRIDGE (Clutton-Brock & Parker 1992 [verify]). Equal adult sex ratio, a positive
conception rate and positive times out `T_m, T_f`: men are in excess in the
mating pool iff their time out is shorter, that is iff their potential reproductive rate
`1/T` is higher. -/
theorem higher_prr_more_available {N Tm Tf M : ℝ} (hM : 0 < M) (hTm : 0 < Tm)
    (hTf : 0 < Tf) :
    available N Tf M < available N Tm M ↔ 1 / Tf < 1 / Tm := by
  rw [osr_male_biased_iff, sub_self, one_div_lt_one_div hTf hTm]
  constructor
  · intro h
    by_contra hc
    push Not at hc
    nlinarith
  · intro h
    nlinarith

/-- PROVED. When both pools are non-empty and men are in excess, the ratio of available
competitors to available partners is above one for men and below one for women. -/
theorem competition_stronger {Am Af : ℝ} (hAf : 0 < Af) (hlt : Af < Am) :
    Af / Am < 1 ∧ 1 < Am / Af := by
  have hAm : 0 < Am := hAf.trans hlt
  exact ⟨(div_lt_one hAm).mpr hlt, (one_lt_div hAf).mpr hlt⟩

end

end Anthro.Family.OperationalSexRatio
