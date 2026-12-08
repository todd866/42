/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Unification.Signalling.SelfOpaque
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Convex.Jensen

set_option linter.unusedSectionVars false

/-!
# Cheap talk is capped by the self-forecast; a priced commitment is not

Author's thesis, with the part a theorem carries. A high-dimensional sender does not have a fixed future type to reveal.
What it has now is a forecast of that type: a joint law `J` of (future type `A`, present
forecast `ι`). Cheap talk is a message `M` drawn from a kernel `μ : ι → ProbDist M` that
reads only the forecast. A costly signal is different: it is a recorded, priced change
to the sender's own future payoffs, so the future type is downstream of the signal.

* `log_sum_le`: the log-sum inequality, from the convexity of `t log t`.
* `cheapTalk_le_forecast` (data processing): for every joint `J` on `A × ι` and every
  stochastic message kernel `μ`, `I(A; M) ≤ I(A; ι)`. Cheap talk never carries more about
  the future type than the forecast does.
* `cheapTalk_le_selfForecast`: the same for a sender whose forecast is a stochastic
  self-channel `κ` (upstream `SelfOpaque.SelfChannel`). Upstream proved the deterministic
  case (`cheapTalk_le_selfKnowledge`) and the fully opaque case
  (`opaque_channel_cheapTalk`); this is the general stochastic statement.
* `opaque_forecast_cheapTalk_silent`: a fully opaque forecast leaves every cheap-talk
  message, deterministic or randomised, independent of the future action.
* `bondLaw`, `costly_signal_informative`, `cheap_signal_silent`: a sender who does not know
  which circumstance (calm or tempted) it will meet, and whose forecast is therefore opaque,
  decides by a fair draw whether to post a bond `c` against breaking. When the bond is
  priced into its payoffs (`T ≤ c`), the posted bond and the later action have strictly
  positive mutual information, although `I(A; ι) = 0`. When the same draw is sent without
  being priced in (`c = 0`), the mutual information is zero. The signal is informative
  because it changes what the sender will do, not because it reveals what the sender knew.

The temptation/cost model is upstream `SelfOpaque.chosen` (keep unless the temptation
exceeds the sunk cost).

## Reference
* T. M. Cover & J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley (2006):
  the log-sum inequality (Thm 2.7.1) and the data-processing inequality (Thm 2.8.1).
  [verify: theorem numbers]
-/

open Finset Real Unification.Landauer Unification.FeedbackBound
open Unification.Signalling.SelfOpaque
open scoped BigOperators

namespace Unification.Signalling.GameTheory.SelfForecast

noncomputable section

/-! ### The log-sum inequality -/

/-- PROVED (BRIDGE). Log-sum inequality: for nonnegative `x, y` with `y i = 0 → x i = 0`,
`(∑ x) log((∑ x)/(∑ y)) ≤ ∑ xᵢ log(xᵢ / yᵢ)`. -/
theorem log_sum_le {ι : Type*} [Fintype ι] (x y : ι → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hy : ∀ i, 0 ≤ y i) (hxy : ∀ i, y i = 0 → x i = 0) :
    (∑ i, x i) * Real.log ((∑ i, x i) / (∑ i, y i)) ≤ ∑ i, x i * Real.log (x i / y i) := by
  set Y := ∑ i, y i
  rcases (Finset.sum_nonneg (fun i _ => hy i) : 0 ≤ Y).lt_or_eq with hY | hY
  · have hw0 : ∀ i ∈ (univ : Finset ι), 0 ≤ y i / Y := fun i _ => div_nonneg (hy i) hY.le
    have hw1 : ∑ i ∈ (univ : Finset ι), y i / Y = 1 := by
      rw [← Finset.sum_div, div_self hY.ne']
    have hmem : ∀ i ∈ (univ : Finset ι), x i / y i ∈ Set.Ici (0 : ℝ) :=
      fun i _ => div_nonneg (hx i) (hy i)
    have hJ := convexOn_mul_log.map_sum_le hw0 hw1 hmem
    simp only [smul_eq_mul] at hJ
    have hpt : ∀ i, y i / Y * (x i / y i) = x i / Y := by
      intro i
      by_cases h0 : y i = 0
      · rw [h0, hxy i h0]; simp
      · field_simp
    have hpt2 : ∀ i, y i / Y * (x i / y i * Real.log (x i / y i)) =
        x i * Real.log (x i / y i) / Y := by
      intro i
      by_cases h0 : y i = 0
      · rw [h0, hxy i h0]; simp
      · field_simp
    simp_rw [hpt, hpt2] at hJ
    rw [← Finset.sum_div, ← Finset.sum_div] at hJ
    have := mul_le_mul_of_nonneg_left hJ hY.le
    rw [mul_div_cancel₀ _ hY.ne'] at this
    calc (∑ i, x i) * Real.log ((∑ i, x i) / Y)
        = Y * ((∑ i, x i) / Y * Real.log ((∑ i, x i) / Y)) := by
          have hYne : Y ≠ 0 := hY.ne'
          have hYX : Y * ((∑ i, x i) / Y) = ∑ i, x i := by field_simp [hYne]
          rw [← mul_assoc, hYX]
      _ ≤ _ := this
  · have hy0 : ∀ i, y i = 0 := by
      intro i
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hy i)).mp hY.symm i (mem_univ i)
      exact this
    have hx0 : ∀ i, x i = 0 := fun i => hxy i (hy0 i)
    simp [hx0]

/-! ### Data processing for cheap talk -/

variable {A ι M : Type*} [Fintype A] [Fintype ι] [Fintype M] [DecidableEq ι] [DecidableEq M]

/-- DEFINITION. The joint law of (future type, message) when the message is drawn from
`μ` given the forecast. -/
def compose (J : ProbDist (A × ι)) (μ : ι → ProbDist M) : ProbDist (A × M) where
  prob am := ∑ i, J.prob (am.1, i) * (μ i).prob am.2
  nonneg am := Finset.sum_nonneg fun i _ => mul_nonneg (J.nonneg _) ((μ i).nonneg _)
  sum_eq_one := by
    rw [Fintype.sum_prod_type]
    have : ∀ a, ∑ m, ∑ i, J.prob (a, i) * (μ i).prob m = ∑ i, J.prob (a, i) := by
      intro a
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.mul_sum, (μ i).sum_eq_one, mul_one]
    simp_rw [this]
    rw [← Fintype.sum_prod_type]
    exact J.sum_eq_one

theorem fstMarginal_compose (J : ProbDist (A × ι)) (μ : ι → ProbDist M) (a : A) :
    (fstMarginal (compose J μ)).prob a = (fstMarginal J).prob a := by
  simp only [fstMarginal, compose]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum, (μ i).sum_eq_one, mul_one]

theorem sndMarginal_compose (J : ProbDist (A × ι)) (μ : ι → ProbDist M) (m : M) :
    (sndMarginal (compose J μ)).prob m = ∑ i, (sndMarginal J).prob i * (μ i).prob m := by
  simp only [sndMarginal, compose]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]

/-- PROVED (BRIDGE: data-processing inequality). If the message is drawn from a kernel that
reads only the forecast, the message carries no more information about the future type than
the forecast does: `I(A; M) ≤ I(A; ι)`. -/
theorem cheapTalk_le_forecast (J : ProbDist (A × ι)) (μ : ι → ProbDist M) :
    mutualInfo (compose J μ) ≤ mutualInfo J := by
  rw [mutualInfo_eq_klDiv, mutualInfo_eq_klDiv]
  unfold klDiv
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [ProbDist.prod]
  set pA := fstMarginal J
  set pI := sndMarginal J
  have hpt : ∀ a m,
      (compose J μ).prob (a, m) *
          Real.log ((compose J μ).prob (a, m) /
            ((fstMarginal (compose J μ)).prob a * (sndMarginal (compose J μ)).prob m)) ≤
        ∑ i, (μ i).prob m * (J.prob (a, i) * Real.log (J.prob (a, i) / (pA.prob a * pI.prob i))) := by
    intro a m
    rw [fstMarginal_compose, sndMarginal_compose]
    have hsumx : (compose J μ).prob (a, m) = ∑ i, J.prob (a, i) * (μ i).prob m := rfl
    have hsumy : pA.prob a * ∑ i, pI.prob i * (μ i).prob m =
        ∑ i, pA.prob a * (pI.prob i * (μ i).prob m) := by rw [Finset.mul_sum]
    rw [hsumx, hsumy]
    refine (log_sum_le (fun i => J.prob (a, i) * (μ i).prob m)
      (fun i => pA.prob a * (pI.prob i * (μ i).prob m))
      (fun i => mul_nonneg (J.nonneg _) ((μ i).nonneg _))
      (fun i => mul_nonneg (pA.nonneg _) (mul_nonneg (pI.nonneg _) ((μ i).nonneg _)))
      (fun i h0 => ?_)).trans (le_of_eq ?_)
    · rcases mul_eq_zero.mp h0 with h | h
      · rw [prob_eq_zero_of_fstMarginal_eq_zero J a i h, zero_mul]
      · rcases mul_eq_zero.mp h with h | h
        · rw [prob_eq_zero_of_sndMarginal_eq_zero J a i h, zero_mul]
        · rw [h, mul_zero]
    · refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hμ : (μ i).prob m = 0
      · simp [hμ]
      · have : J.prob (a, i) * (μ i).prob m / (pA.prob a * (pI.prob i * (μ i).prob m)) =
            J.prob (a, i) / (pA.prob a * pI.prob i) := by
          rw [← mul_assoc, mul_div_mul_right _ _ hμ]
        rw [this]
        ring
  calc ∑ a, ∑ m, (compose J μ).prob (a, m) *
          Real.log ((compose J μ).prob (a, m) /
            ((fstMarginal (compose J μ)).prob a * (sndMarginal (compose J μ)).prob m))
      ≤ ∑ a, ∑ m, ∑ i, (μ i).prob m *
          (J.prob (a, i) * Real.log (J.prob (a, i) / (pA.prob a * pI.prob i))) :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun m _ => hpt a m
    _ = ∑ a, ∑ i, J.prob (a, i) * Real.log (J.prob (a, i) / (pA.prob a * pI.prob i)) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_mul, (μ i).sum_eq_one, one_mul]

/-- PROVED. A sender whose forecast of its future type is the stochastic self-channel `κ`
cannot transmit more about that type through any randomised cheap-talk message than the
forecast contains. -/
theorem cheapTalk_le_selfForecast (p : ProbDist A) (κ : SelfChannel A ι) (μ : ι → ProbDist M) :
    mutualInfo (compose (channelJoint p κ) μ) ≤ mutualInfo (channelJoint p κ) :=
  cheapTalk_le_forecast _ μ

/-- PROVED. With a fully opaque forecast, every randomised cheap-talk message is independent
of the future type. -/
theorem opaque_forecast_cheapTalk_silent (p : ProbDist A) (κ : SelfChannel A ι)
    (h : IsOpaque κ) (μ : ι → ProbDist M) :
    mutualInfo (compose (channelJoint p κ) μ) = 0 :=
  le_antisymm ((cheapTalk_le_selfForecast p κ μ).trans_eq (opaque_channel_mutualInfo p κ h))
    (mutualInfo_nonneg _)

/-! ### A priced commitment is informative without self-knowledge -/

/-- DEFINITION. The circumstance `s` (calm `0` or tempted `1`) and the bond decision `m`
(`1`: post a bond of `c` against breaking) are independent fair draws; the sender cannot
condition the bond on a circumstance it has not met. The action is upstream
`chosen T (cost) s` with the bond priced in. The law of (action, bond). -/
def bondLaw (T c : ℚ) : ProbDist (Fin 2 × Fin 2) :=
  push (ProbDist.uniform : ProbDist (Fin 2 × Fin 2))
    (fun sm => (chosen T (if sm.2 = 1 then c else 0) sm.1, sm.2))

theorem uniform_fin2x2 (z : Fin 2 × Fin 2) :
    (ProbDist.uniform : ProbDist (Fin 2 × Fin 2)).prob z = 1 / 4 := by
  simp [ProbDist.uniform]

theorem bondLaw_prob {T c : ℚ} (a m : Fin 2) :
    (bondLaw T c).prob (a, m) =
      ∑ s : Fin 2, ∑ m' : Fin 2,
        if (a, m) = (chosen T (if m' = 1 then c else 0) s, m') then 1 / 4 else 0 := by
  simp only [bondLaw, push, uniform_fin2x2, Fintype.sum_prod_type]

/-- PROVED. When the bond is priced in and meets the temptation (`0 < T ≤ c`), the posted
bond carries strictly positive information about the later action. -/
theorem costly_signal_informative {T c : ℚ} (hT : 0 < T) (hc : T ≤ c) :
    0 < mutualInfo (bondLaw T c) := by
  have hopen := chosen_open (temptation := T) (cost := 0) hT
  have hcomm := chosen_committed (temptation := T) (cost := c) hc
  have h11 : (bondLaw T c).prob (1, 1) = 0 := by
    rw [bondLaw_prob]
    simp [Fin.sum_univ_two, hopen, hcomm]
  have hA1 : (fstMarginal (bondLaw T c)).prob 1 = 1 / 4 := by
    simp only [fstMarginal, Fin.sum_univ_two, bondLaw_prob]
    simp [hopen, hcomm]
  have hM1 : (sndMarginal (bondLaw T c)).prob 1 = 1 / 2 := by
    simp only [sndMarginal, Fin.sum_univ_two, bondLaw_prob]
    simp [hopen, hcomm]
    norm_num
  rcases (mutualInfo_nonneg (bondLaw T c)).lt_or_eq with hpos | hzero
  · exact hpos
  · exfalso
    have hprod := (mutualInfo_eq_zero_iff (bondLaw T c)).mp hzero.symm
    have := congrArg (fun q : ProbDist (Fin 2 × Fin 2) => q.prob (1, 1)) hprod
    simp only [ProbDist.prod] at this
    rw [h11, hA1, hM1] at this
    norm_num at this

/-- PROVED. The same fair draw sent without pricing it in (`c = 0`) is independent of the
action. -/
theorem cheap_signal_silent {T : ℚ} (hT : 0 < T) : mutualInfo (bondLaw T 0) = 0 := by
  have hopen := chosen_open (temptation := T) (cost := 0) hT
  have hprod : bondLaw T 0 =
      (ProbDist.uniform : ProbDist (Fin 2)).prod (ProbDist.uniform : ProbDist (Fin 2)) := by
    ext ⟨a, m⟩
    rw [bondLaw_prob]
    simp only [ite_self, hopen, id]
    fin_cases a <;> fin_cases m <;> simp [Fin.sum_univ_two, ProbDist.prod, ProbDist.uniform] <;>
      norm_num
  rw [hprod, mutualInfo_prod]

/-- PROVED. The contrast in one statement, about one action. Let `pA` be the law of the
sender's action in the bond model. A sender whose forecast of that action is opaque has
`I(A; ι) = 0`, and every randomised cheap-talk message read off the forecast carries zero
information about the action; the priced bond carries strictly positive information about
the same action. -/
theorem commitment_beats_forecast_cap {T c : ℚ} (hT : 0 < T) (hc : T ≤ c) (i₀ : ι)
    (μ : ι → ProbDist M) :
    mutualInfo (channelJoint (fstMarginal (bondLaw T c)) (opaquePointChannel i₀)) = 0 ∧
      mutualInfo (compose (channelJoint (fstMarginal (bondLaw T c))
        (opaquePointChannel i₀)) μ) = 0 ∧
      0 < mutualInfo (bondLaw T c) :=
  ⟨opaque_channel_mutualInfo _ _ (opaquePointChannel_opaque i₀),
    opaque_forecast_cheapTalk_silent _ _ (opaquePointChannel_opaque i₀) μ,
    costly_signal_informative hT hc⟩

end

end Unification.Signalling.GameTheory.SelfForecast

#print axioms Unification.Signalling.GameTheory.SelfForecast.log_sum_le
#print axioms Unification.Signalling.GameTheory.SelfForecast.cheapTalk_le_forecast
#print axioms Unification.Signalling.GameTheory.SelfForecast.cheapTalk_le_selfForecast
#print axioms Unification.Signalling.GameTheory.SelfForecast.opaque_forecast_cheapTalk_silent
#print axioms Unification.Signalling.GameTheory.SelfForecast.costly_signal_informative
#print axioms Unification.Signalling.GameTheory.SelfForecast.cheap_signal_silent
#print axioms Unification.Signalling.GameTheory.SelfForecast.commitment_beats_forecast_cap
