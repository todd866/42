import Anthro.Religion.UndefinedGood
import Anthro.Religion.RulingsAndDrift
import Anthro.Religion.ClassicalPilots
import Lean.Data.Json

/-!
Executable Lean 4 golden vectors for `rust/religion-objectives`.
Every rational formula is accompanied by a proved `ℚ → ℝ` cast lemma linking it to the
corresponding `ℝ` definition in `Unification.Anthro.Religion.*`.
-/

namespace ReligionObjectivesGolden

open Lean

private def obj := Json.mkObj
private def list (encode : α → Json) (xs : List α) : Json := .arr (xs.map encode).toArray
private def rat (q : ℚ) : Json := obj [("num", toJson q.num), ("den", toJson q.den)]

private def row (name : String) (input output : Json) : Json :=
  obj [("name", toJson name), ("input", input), ("output", output)]

/-! ### Proved `ℚ → ℝ` Cast Lemmas -/

private theorem curriculumResidual_coe (r₀ ρ : ℚ) (n : ℕ) :
    ((r₀ * (1 - ρ) ^ n : ℚ) : ℝ) =
      Unification.Anthro.Religion.UndefinedGood.curriculumResidual r₀ ρ n := by
  unfold Unification.Anthro.Religion.UndefinedGood.curriculumResidual
  push_cast
  ring

private theorem harmonicResidual_coe (r₀ wSum : ℚ) :
    ((r₀ / (1 + wSum) : ℚ) : ℝ) =
      Unification.Anthro.Religion.UndefinedGood.harmonicResidual r₀ wSum := by
  unfold Unification.Anthro.Religion.UndefinedGood.harmonicResidual
  push_cast
  ring

private theorem frozenRulingFit_coe (W₀ κ θ₀ v τ : ℚ) :
    ((W₀ - κ * (v * τ) ^ 2 : ℚ) : ℝ) =
      Unification.Anthro.Religion.RulingsAndDrift.frozenRulingFit W₀ κ θ₀ v τ := by
  unfold Unification.Anthro.Religion.RulingsAndDrift.frozenRulingFit
    Unification.Anthro.PoliticalEconomy.RuleLifecycle.strictRuleWelfare
    Unification.Anthro.PoliticalEconomy.RuleLifecycle.worldState
  push_cast
  ring

private theorem informalWorkaroundShare_coe (κ cWork v τ : ℚ) :
    (((κ * (v * τ) ^ 2) / (κ * (v * τ) ^ 2 + cWork) : ℚ) : ℝ) =
      Unification.Anthro.Religion.RulingsAndDrift.informalWorkaroundShare κ cWork v τ := by
  unfold Unification.Anthro.Religion.RulingsAndDrift.informalWorkaroundShare
    Unification.Anthro.PoliticalEconomy.RuleLifecycle.corruptionAtAge
    Unification.Anthro.PoliticalEconomy.RuleLifecycle.corruptionShare
    Unification.Anthro.PoliticalEconomy.RuleLifecycle.ruleWelfareGap
  push_cast
  ring

private theorem openOverrideFit_coe (W₀ κ v p cIjt : ℚ) :
    ((W₀ - κ * (v / p) ^ 2 - cIjt : ℚ) : ℝ) =
      Unification.Anthro.Religion.RulingsAndDrift.openOverrideFit W₀ κ v p cIjt := by
  unfold Unification.Anthro.Religion.RulingsAndDrift.openOverrideFit
    Unification.Anthro.PoliticalEconomy.RuleLifecycle.politicsWelfare
    Unification.Anthro.PoliticalEconomy.RuleLifecycle.ruleWelfareGap
    Unification.Anthro.PoliticalEconomy.RuleLifecycle.politicalLag
  push_cast
  ring

private theorem fastingDeferAdvantage_coe (wDin wNafs timely harm harmDefer : ℚ) :
    ((wNafs * (harm - harmDefer) - wDin * timely : ℚ) : ℝ) =
      Unification.Anthro.Religion.ClassicalPilots.fastingDeferAdvantage
        ⟨wDin, wNafs, timely, harm, harm, harm, harmDefer⟩ .healthyResident := by
  unfold Unification.Anthro.Religion.ClassicalPilots.fastingDeferAdvantage
    Unification.Anthro.Religion.ClassicalPilots.fastingBurden
  push_cast
  ring

private theorem prayerShortenAdvantage_coe (wDin wNafs fullness strain strainShort : ℚ) :
    ((wNafs * (strain - strainShort) - wDin * fullness : ℚ) : ℝ) =
      Unification.Anthro.Religion.ClassicalPilots.prayerShortenAdvantage
        ⟨wDin, wNafs, fullness, strain, strain, strainShort⟩ .resident := by
  unfold Unification.Anthro.Religion.ClassicalPilots.prayerShortenAdvantage
    Unification.Anthro.Religion.ClassicalPilots.prayerFullStrain
  push_cast
  ring

private theorem solomonGap_coe (cCost expRisk unexpRisk : ℚ) :
    (((cCost - expRisk) - (cCost - (expRisk + unexpRisk)) : ℚ) : ℝ) =
      Unification.Anthro.Religion.ClassicalPilots.perceivedOverrideGain cCost expRisk -
        Unification.Anthro.Religion.ClassicalPilots.trueOverrideGain cCost expRisk unexpRisk := by
  unfold Unification.Anthro.Religion.ClassicalPilots.perceivedOverrideGain
    Unification.Anthro.Religion.ClassicalPilots.trueOverrideGain
    Unification.Anthro.Religion.ClassicalPilots.trueOverridePayoff
    Unification.Anthro.Religion.ClassicalPilots.boundaryPayoff
  push_cast
  ring

/-! ### Case Builders -/

private def undefinedGoodCase (name : String)
    (r₀ ρ wSum wAdd : ℚ) (n : ℕ)
    (guides : List ℚ) (reification δ sampleVar : ℚ) (nInf : ℕ) : Json :=
  let geomCur := r₀ * (1 - ρ) ^ n
  let geomNext := r₀ * (1 - ρ) ^ (n + 1)
  let harmCur := r₀ / (1 + wSum)
  let harmNext := r₀ / (1 + wSum + wAdd)
  let m : ℚ := (guides.length : ℚ)
  let gSum : ℚ := guides.foldl (· + ·) 0
  let balancedMean : ℚ := gSum / m
  let finger : ℚ := guides.headD 0
  let target : ℚ := (m / (m + reification)) * balancedMean + (reification / (m + reification)) * finger
  let structuralError : ℚ := |target - balancedMean|
  let distToFinger : ℚ := |target - finger|
  let singleMse : ℚ := δ ^ 2 + sampleVar / (nInf : ℚ)
  let balancedMse : ℚ := sampleVar / (m * (nInf : ℚ))
  row name
    (obj [("r0", rat r₀), ("rho", rat ρ), ("w_sum", rat wSum), ("w_add", rat wAdd),
          ("steps", toJson n), ("guides", list rat guides),
          ("reification", rat reification), ("bias", rat δ),
          ("sample_var", rat sampleVar), ("inferences", toJson nInf)])
    (obj [("geom_residual", rat geomCur),
          ("geom_next_residual", rat geomNext),
          ("geom_shrunk_and_positive", toJson (decide (0 < geomNext ∧ geomNext < geomCur))),
          ("harmonic_residual", rat harmCur),
          ("harmonic_next_residual", rat harmNext),
          ("harmonic_shrunk_and_positive", toJson (decide (0 < harmNext ∧ harmNext < harmCur))),
          ("balanced_mean", rat balancedMean),
          ("finger_target", rat target),
          ("structural_error", rat structuralError),
          ("dist_to_finger", rat distToFinger),
          ("single_cut_mse", rat singleMse),
          ("balanced_cut_mse", rat balancedMse),
          ("raft_beats_reification", toJson (decide (balancedMse < singleMse)))])

private def rulingsDriftCase (name : String)
    (W₀ : ℚ) (weights targetsC1 targetsC2 : List ℚ)
    (v τ cWork p cIjt : ℚ) : Json :=
  let sumW : ℚ := weights.foldl (· + ·) 0
  let dot1 : ℚ := (weights.zip targetsC1).foldl (fun acc (w, t) => acc + w * t) 0
  let dot2 : ℚ := (weights.zip targetsC2).foldl (fun acc (w, t) => acc + w * t) 0
  let r1 : ℚ := dot1 / sumW
  let r2 : ℚ := dot2 / sumW
  let fit1Opt : ℚ := W₀ - (weights.zip targetsC1).foldl (fun acc (w, t) => acc + w * (r1 - t) ^ 2) 0
  let fit2AtR1 : ℚ := W₀ - (weights.zip targetsC2).foldl (fun acc (w, t) => acc + w * (r1 - t) ^ 2) 0
  let fit2Opt : ℚ := W₀ - (weights.zip targetsC2).foldl (fun acc (w, t) => acc + w * (r2 - t) ^ 2) 0
  let drift : ℚ := v * τ
  let gap : ℚ := sumW * drift ^ 2
  let frozenFit : ℚ := W₀ - gap
  let workShare : ℚ := gap / (gap + cWork)
  let workLoss : ℚ := (gap * cWork) / (gap + cWork)
  let workFit : ℚ := W₀ - workLoss
  let ijtLag : ℚ := v / p
  let ijtFit : ℚ := W₀ - sumW * ijtLag ^ 2 - cIjt
  row name
    (obj [("w0", rat W₀), ("weights", list rat weights),
          ("targets_c1", list rat targetsC1), ("targets_c2", list rat targetsC2),
          ("drift_rate", rat v), ("age", rat τ), ("workaround_cost", rat cWork),
          ("override_rate", rat p), ("override_cost", rat cIjt)])
    (obj [("total_weight", rat sumW),
          ("derived_ruling_c1", rat r1),
          ("derived_ruling_c2", rat r2),
          ("ruling_shifted", toJson (decide (r1 ≠ r2))),
          ("fit_c1_optimal", rat fit1Opt),
          ("fit_c2_at_r1", rat fit2AtR1),
          ("fit_c2_optimal", rat fit2Opt),
          ("frozen_shortfall", rat gap),
          ("frozen_fit", rat frozenFit),
          ("workaround_share", rat workShare),
          ("workaround_fit", rat workFit),
          ("open_override_lag", rat ijtLag),
          ("open_override_fit", rat ijtFit),
          ("override_beats_frozen", toJson (decide (frozenFit < ijtFit))),
          ("override_beats_workaround", toJson (decide (workFit < ijtFit)))])

private def ramadanCase (name : String)
    (wDin wNafs timely hHealthy hSick hTravel hDefer : ℚ) : Json :=
  let advH : ℚ := wNafs * (hHealthy - hDefer) - wDin * timely
  let advS : ℚ := wNafs * (hSick - hDefer) - wDin * timely
  let advT : ℚ := wNafs * (hTravel - hDefer) - wDin * timely
  let rH := if 0 < advH then "defer_makeup" else "fast_now"
  let rS := if 0 < advS then "defer_makeup" else "fast_now"
  let rT := if 0 < advT then "defer_makeup" else "fast_now"
  row name
    (obj [("w_din", rat wDin), ("w_nafs", rat wNafs), ("timely_bonus", rat timely),
          ("harm_healthy", rat hHealthy), ("harm_sick", rat hSick),
          ("harm_travel", rat hTravel), ("harm_defer", rat hDefer)])
    (obj [("adv_healthy", rat advH), ("adv_sick", rat advS), ("adv_travel", rat advT),
          ("ruling_healthy", toJson rH), ("ruling_sick", toJson rS), ("ruling_travel", toJson rT),
          ("reproduces_classical", toJson (decide (rH = "fast_now" ∧ rS = "defer_makeup" ∧ rT = "defer_makeup")))])

private def prayerCase (name : String)
    (wDin wNafs fullness sRes sTrav sShort : ℚ) : Json :=
  let advR : ℚ := wNafs * (sRes - sShort) - wDin * fullness
  let advT : ℚ := wNafs * (sTrav - sShort) - wDin * fullness
  let rR := if 0 < advR then "shortened_two_rakat" else "full_four_rakat"
  let rT := if 0 < advT then "shortened_two_rakat" else "full_four_rakat"
  row name
    (obj [("w_din", rat wDin), ("w_nafs", rat wNafs), ("fullness_bonus", rat fullness),
          ("strain_resident", rat sRes), ("strain_travel", rat sTrav), ("strain_short", rat sShort)])
    (obj [("adv_resident", rat advR), ("adv_travel", rat advT),
          ("ruling_resident", toJson rR), ("ruling_travel", toJson rT),
          ("reproduces_classical", toJson (decide (rR = "full_four_rakat" ∧ rT = "shortened_two_rakat")))])

private def compressionsCase (name : String)
    (wLove bRF bIF bRD bID : ℚ)
    (scoreMaj scoreMin cRecall : ℚ)
    (complianceCost exposedRisk unexposedRisk : ℚ) : Json :=
  let augF := if wLove * bIF < wLove * bRF then "restrain" else "intervene"
  let augD := if wLove * bRD < wLove * bID then "intervene" else "restrain"
  let archNoMin : ℚ := scoreMaj
  let archWithMin : ℚ := max scoreMaj (scoreMin - cRecall)
  let minGain : ℚ := archWithMin - archNoMin
  let bPay : ℚ := -complianceCost
  let percGain : ℚ := complianceCost - exposedRisk
  let truePay : ℚ := -(exposedRisk + unexposedRisk)
  let trueGain : ℚ := truePay - bPay
  let solGap : ℚ := percGain - trueGain
  row name
    (obj [("w_love", rat wLove), ("b_restrain_fragile", rat bRF), ("b_intervene_fragile", rat bIF),
          ("b_restrain_danger", rat bRD), ("b_intervene_danger", rat bID),
          ("score_maj", rat scoreMaj), ("score_min", rat scoreMin), ("recall_cost", rat cRecall),
          ("compliance_cost", rat complianceCost), ("exposed_risk", rat exposedRisk),
          ("unexposed_risk", rat unexposedRisk)])
    (obj [("augustine_fragile", toJson augF),
          ("augustine_danger", toJson augD),
          ("augustine_reverses", toJson (decide (augF = "restrain" ∧ augD = "intervene"))),
          ("archive_without_minority", rat archNoMin),
          ("archive_with_minority", rat archWithMin),
          ("minority_adaptation_gain", rat minGain),
          ("boundary_payoff", rat bPay),
          ("perceived_override_gain", rat percGain),
          ("true_override_payoff", rat truePay),
          ("true_override_gain", rat trueGain),
          ("solomon_hidden_gap", rat solGap),
          ("solomon_trap_active", toJson (decide (0 < percGain ∧ trueGain < 0)))])

private def fixture : Json := obj [
  ("undefined_good", .arr #[
    undefinedGoodCase "raft_posture_shallow" 10 (1/4) 2 1 3 [14, 9, 9, 8] 0 4 16 64,
    undefinedGoodCase "finger_for_moon_steep" 10 (1/4) 2 1 3 [14, 9, 9, 8] 36 4 16 64,
    undefinedGoodCase "moderate_reification_five_maqasid" 20 (1/5) 5 2 5 [15, 10, 10, 8, 7] 5 5 25 25,
    undefinedGoodCase "zero_steps_still_shrinks" 8 (1/2) 0 1 0 [12, 8, 10] 3 2 12 16
  ]),
  ("rulings_drift", .arr #[
    rulingsDriftCase "fresh_introduction_zero_drift" 20 [2, 3, 1, 1, 1] [2, 2, 2, 2, 2] [2, 6, 2, 2, 2] (1/2) 0 12 1 1,
    rulingsDriftCase "moderate_drift_workarounds_rise" 20 [2, 3, 1, 1, 1] [2, 2, 2, 2, 2] [2, 6, 2, 2, 2] (1/2) 2 12 1 1,
    rulingsDriftCase "severe_drift_frozen_negative" 20 [2, 3, 1, 1, 1] [2, 2, 2, 2, 2] [2, 6, 2, 2, 2] (1/2) 4 12 1 1,
    rulingsDriftCase "high_override_cost_young_code" 20 [1, 1] [1, 3] [3, 5] (1/4) 1 10 2 5
  ]),
  ("ramadan", .arr #[
    ramadanCase "classical_witness" 2 3 2 1 5 4 1,
    ramadanCase "higher_nafs_weight" 2 5 3 1 4 3 1,
    ramadanCase "severe_healthy_heatwave_edge" 2 3 2 4 6 5 1,
    ramadanCase "mild_travel_below_threshold" 4 1 3 1 15 2 1
  ]),
  ("prayer", .arr #[
    prayerCase "classical_qasr_witness" 2 3 2 1 4 1,
    prayerCase "high_din_weight_needs_higher_strain" 5 2 2 1 8 1,
    prayerCase "zero_travel_strain_no_shortening" 2 3 2 1 1 1,
    prayerCase "equal_weights_clear_shift" 3 3 2 1 5 1
  ]),
  ("compressions", .arr #[
    compressionsCase "canonical_augustine_eduyot_solomon" 2 5 1 1 5 3 8 1 4 0 7,
    compressionsCase "minority_recall_too_costly" 2 5 1 1 5 6 7 3 4 1 6,
    compressionsCase "low_unexposed_risk_no_solomon_trap" 3 6 2 2 7 2 9 2 5 1 2,
    compressionsCase "no_augustine_reversal_uniform_act" 2 5 1 5 1 4 10 2 3 0 5
  ])
]

#eval IO.println fixture.pretty

end ReligionObjectivesGolden
