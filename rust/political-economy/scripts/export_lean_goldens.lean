import Anthro.PoliticalEconomy.Monopoly
import Anthro.PoliticalEconomy.HonourCulture
import Anthro.PoliticalEconomy.WeaponsBadges
import Anthro.PoliticalEconomy.Scapegoat
import Anthro.PoliticalEconomy.PoliticalReligion
import Anthro.PoliticalEconomy.RulesAndGood
import Anthro.PoliticalEconomy.AuthorityGradient
import Anthro.PoliticalEconomy.LayeredStack
import Anthro.PoliticalEconomy.DebtCodeLayer
import Anthro.PoliticalEconomy.HistoryStack
import Anthro.PoliticalEconomy.VoluntarySignal
import Anthro.PoliticalEconomy.SynchronyPrimitive
import Anthro.PoliticalEconomy.ChannelSaturation
import Anthro.PoliticalEconomy.RuleLifecycle
import Lean.Data.Json

/-!
Executable Lean 4 golden vectors for `rust/political-economy`.
Each rational formula is accompanied by a cast lemma linking it to the proved
`ℝ` definition in `Unification.Anthro.PoliticalEconomy.*`.
-/

namespace PoliticalEconomyGolden

open Lean

private def obj := Json.mkObj
private def list (encode : α → Json) (xs : List α) : Json := .arr (xs.map encode).toArray
private def rat (q : ℚ) : Json := obj [("num", toJson q.num), ("den", toJson q.den)]
private def f64 (q : ℚ) : Float := q.num.toFloat / q.den.toFloat

private def optRat : Option ℚ → Json
  | none => Json.null
  | some q => rat q

private def floating (x : Float) : Json :=
  if x == 0 then .num 0 else
  let raw := x.toBits.toNat
  let exponent := (raw / 2^52) % 2048
  let mantissa := raw % 2^52 + if exponent = 0 then 0 else 2^52
  let sign : Int := if raw / 2^63 = 0 then 1 else -1
  let power := max exponent 1
  if power ≥ 1075 then
    .num ⟨sign * (mantissa * 2^(power - 1075) : Nat), 0⟩
  else
    let places := 1075 - power
    .num ⟨sign * (mantissa * 5^places : Nat), places⟩

private def row (name : String) (input output : Json) : Json :=
  obj [("name", toJson name), ("input", input), ("output", output)]

/-! ### Module 1: Monopoly on violence -/

private def tierJson (a0 a1 a2 a3 a4 : ℚ) : Json :=
  obj [("individual", rat a0), ("unit", rat a1), ("band", rat a2),
       ("community", rat a3), ("state", rat a4)]

private def monopolyCase (name : String) (e0 e1 e2 e3 e4 v0 v1 v2 v3 v4 w0 w1 w2 w3 κ : ℚ) : Json :=
  let baseLower := e0 + e1 + e2 + e3
  let baseTotal := baseLower + e4
  let r0 := e0 + κ * e4 * w0
  let r1 := e1 + κ * e4 * w1
  let r2 := e2 + κ * e4 * w2
  let r3 := e3 + κ * e4 * w3
  let relLower := r0 + r1 + r2 + r3
  let lvr := w0 * v0 + w1 * v1 + w2 * v2 + w3 * v3
  let baseV := v0 * e0 + v1 * e1 + v2 * e2 + v3 * e3 + v4 * e4
  let relV := v0 * r0 + v1 * r1 + v2 * r2 + v3 * r3
  let dv := relV - baseV
  row name
    (obj [("alloc", tierJson e0 e1 e2 e3 e4),
          ("violence_rate", tierJson v0 v1 v2 v3 v4),
          ("weights", obj [("individual", rat w0), ("unit", rat w1),
                           ("band", rat w2), ("community", rat w3)]),
          ("escalation", rat κ)])
    (obj [("baseline_lower", rat baseLower),
          ("baseline_total", rat baseTotal),
          ("relocated_alloc", tierJson r0 r1 r2 r3 0),
          ("relocated_lower", rat relLower),
          ("lower_violence_rate", rat lvr),
          ("baseline_violence", rat baseV),
          ("relocated_violence", rat relV),
          ("violence_change", rat dv),
          ("violence_rises", toJson (decide (0 < dv))),
          ("violence_falls", toJson (decide (dv < 0)))])

/-! ### Module 2: Honour versus rule culture -/

private def honourCase (name : String) (L r cW cH sPen D η : ℚ) : Json :=
  let total := D + cW
  let lRule := (1 - L * r) * total
  let lHon := (1 - η) * total + cH + r * sPen
  let adv := lRule - lHon
  let rDen := L * total + sPen
  let rThresh : Option ℚ := if 0 < rDen then some ((η * total - cH) / rDen) else none
  let lDen := r * total
  let lThresh : Option ℚ := if 0 < lDen then some ((η * total - cH - r * sPen) / lDen) else none
  let strat := if lHon < lRule then "honour" else "rule"
  row name
    (obj [("legitimacy", rat L), ("reliability", rat r), ("weakness_cost", rat cW),
          ("conflict_cost", rat cH), ("state_sanction", rat sPen),
          ("stakes", rat D), ("deterrence", rat η)])
    (obj [("loss_rule", rat lRule), ("loss_honour", rat lHon),
          ("honour_advantage", rat adv),
          ("reliability_threshold", optRat rThresh),
          ("legitimacy_threshold", optRat lThresh),
          ("best_strategy", toJson strat)])

/-! ### Module 3: Weapons versus badges -/

private def weaponsCase (name : String) (wL wH cH cL ρ wS wC wP : ℚ)
    (s1 c1 p1 s2 c2 p2 : ℚ) : Json :=
  let netH := (1 - ρ) * cH
  let netL := (1 - ρ) * cL
  let width := netL - netH
  let gap := wH - wL
  let sep := decide (netH < gap ∧ gap < netL)
  let d1 := wS * s1 + wC * c1 + wP * p1
  let d2 := wS * s2 + wC * c2 + wP * p2
  let rev := decide ((s1 > s2 ∧ d1 < d2) ∨ (s2 > s1 ∧ d2 < d1))
  row name
    (obj [("wage_low", rat wL), ("wage_high", rat wH),
          ("cost_high", rat cH), ("cost_low", rat cL),
          ("retractability", rat ρ),
          ("w_somatic", rat wS), ("w_coalition", rat wC), ("w_prestige", rat wP),
          ("ind1", list rat [s1, c1, p1]),
          ("ind2", list rat [s2, c2, p2])])
    (obj [("net_cost_high", rat netH), ("net_cost_low", rat netL),
          ("window_width", rat width), ("wage_gap", rat gap),
          ("strict_separating", toJson sep),
          ("dominance1", rat d1), ("dominance2", rat d2),
          ("somatic_ranking_reversed", toJson rev)])

/-! ### Module 4: Scapegoat under debt stress -/

private def targetJson (vis prot attr share : ℚ) : Json :=
  obj [("visibility", rat vis), ("protection", rat prot),
       ("believed_attribution", rat attr), ("actual_ledger_share", rat share)]

private def scapegoatCase (name : String) (σ α κ cAct harm : ℚ)
    (cv cp ca cs vv vp va vs : ℚ) : Json :=
  let pCred := α * σ * cv * ca - κ * cp - cAct
  let pVis := α * σ * vv * va - κ * vp - cAct
  let den := α * vv * va
  let thresh : Option ℚ := if 0 < den then some ((κ * vp + cAct) / den) else none
  let trig := decide (0 < pVis)
  let rHarm : ℚ := if trig then harm else 0
  let rRel : ℚ := if trig then vs * σ else 0
  row name
    (obj [("env", obj [("debt_stress", rat σ), ("mobilization", rat α),
                       ("protection_cost", rat κ), ("action_cost", rat cAct),
                       ("target_harm", rat harm)]),
          ("actual_creditor", targetJson cv cp ca cs),
          ("visible_target", targetJson vv vp va vs)])
    (obj [("creditor_payoff", rat pCred),
          ("visible_payoff", rat pVis),
          ("visible_threshold", optRat thresh),
          ("visible_triggered", toJson trig),
          ("visible_harm", rat rHarm),
          ("visible_debt_relief", rat rRel),
          ("selects_visible_over_ledger", toJson (decide (pCred < pVis)))])

/-! ### Module 5: Costly signalling as religion -/

private def religionCase (name : String) (B cH cL s M cCarry uStay uDef pen ρ : ℚ) : Json :=
  let sMin := B / cL
  let sMax := B / cH
  let screens := decide (sMin < s ∧ s < sMax)
  let wCode := M * s / (1 + s) - cCarry * s
  let mF := f64 M
  let cF := f64 cCarry
  let sStar := Float.sqrt (mF / cF) - 1.0
  let wStar := mF * sStar / (1.0 + sStar) - cF * sStar
  let isOver : Bool := decide (sStar < f64 s)
  let postDef := uDef - (1 - ρ) * pen
  let binds := decide (postDef < uStay)
  row name
    (obj [("club_benefit", rat B), ("cost_high", rat cH), ("cost_low", rat cL),
          ("strictness", rat s), ("badge_ceiling", rat M), ("carrying_cost", rat cCarry),
          ("u_stay", rat uStay), ("u_defect", rat uDef),
          ("exit_penalty", rat pen), ("retractability", rat ρ)])
    (obj [("screen_min", rat sMin), ("screen_max", rat sMax),
          ("screens_free_riders", toJson screens),
          ("code_welfare", rat wCode),
          ("optimal_code_strength", floating sStar),
          ("optimal_code_welfare", floating wStar),
          ("overshoots_optimum", toJson isOver),
          ("post_complicity_defect", rat postDef),
          ("complicity_binds", toJson binds)])

/-! ### Module 6: Rules and the good -/

private def rulesCase (name : String) (B k θ a : ℚ) : Json :=
  let w (x : ℚ) := x * (B - x) - k * (x - θ * B) ^ 2
  let aOpt := B * (1 + 2 * k * θ) / (2 * (1 + k))
  let wVal := w a
  let wOpt := w aOpt
  let wRule := w 0
  let wAgency := w B
  let short := wOpt - wVal
  row name
    (obj [("budget", rat B), ("sensitivity", rat k),
          ("condition", rat θ), ("agency", rat a)])
    (obj [("welfare", rat wVal), ("optimum_agency", rat aOpt),
          ("optimum_welfare", rat wOpt),
          ("total_rule_welfare", rat wRule),
          ("unconstrained_agency_welfare", rat wAgency),
          ("shortfall", rat short),
          ("in_good_region", toJson (decide (0 < wVal)))])

/-! ### Module 7: Authority gradient and the learner -/

private def iterLearn (α target x : ℚ) : Nat → ℚ
  | 0 => x
  | t + 1 => iterLearn α target ((1 - α) * x + α * target) t

private def authorityCase (name : String) (cuts : List ℚ) (g α x0 : ℚ)
    (steps : Nat) (δ sVar : ℚ) (n : Nat) : Json :=
  let m : ℚ := (cuts.length : ℚ)
  let bMean : ℚ := cuts.foldl (· + ·) 0 / m
  let y0 : ℚ := cuts.headD 0
  let tgt : ℚ := (m / (m + g)) * bMean + (g / (m + g)) * y0
  let biasBal := tgt - bMean
  let gapAuth := tgt - y0
  let xEnd := iterLearn α tgt x0 steps
  let nQ : ℚ := (n : ℚ)
  let sMSE := δ * δ + sVar / nQ
  let bMSE := sVar / (m * nQ)
  row name
    (obj [("cuts", list rat cuts), ("gradient", rat g), ("alpha", rat α),
          ("initial", rat x0), ("steps", toJson steps),
          ("definitional_bias", rat δ), ("sample_var", rat sVar),
          ("inferences", toJson n)])
    (obj [("balanced_mean", rat bMean), ("target", rat tgt),
          ("bias_from_balanced", rat biasBal), ("gap_to_authority_cut", rat gapAuth),
          ("estimate_after_steps", rat xEnd),
          ("single_cut_mse", rat sMSE), ("balanced_cut_mse", rat bMSE),
          ("balanced_beats_single", toJson (decide (bMSE < sMSE)))])

/-! ### Module 8: The layered stack -/

private def stackCase (name : String) (wVar bVar q eLow eHigh cFP cFN lam : ℚ) : Json :=
  let mseCens := wVar + bVar
  let mseUnc := wVar
  let fpUnc := (1 - q) * eLow * cFP
  let fpSt := (1 - q) * eHigh * cFP
  let fpSav := fpUnc - fpSt
  let vUnc := fpUnc + q * eLow * cFN
  let vSt := fpSt + q * eHigh * cFN
  let cCens := lam * mseCens + vSt
  let cUnc := lam * mseUnc + vUnc
  let cSt := lam * mseUnc + vSt
  row name
    (obj [("within_var", rat wVar), ("between_var", rat bVar), ("overlap_q", rat q),
          ("low_d_error", rat eLow), ("high_d_error", rat eHigh),
          ("cost_fp", rat cFP), ("cost_fn", rat cFN), ("truth_weight", rat lam)])
    (obj [("mse_censored", rat mseCens), ("mse_uncensored", rat mseUnc),
          ("fp_unconnected", rat fpUnc), ("fp_stacked", rat fpSt), ("fp_saving", rat fpSav),
          ("verdict_unconnected", rat vUnc), ("verdict_stacked", rat vSt),
          ("combined_censored", rat cCens), ("combined_unconnected", rat cUnc),
          ("combined_stacked", rat cSt),
          ("stack_weakly_dominates", toJson (decide (cSt ≤ cCens ∧ cSt ≤ cUnc))),
          ("stack_strictly_dominates", toJson (decide (cSt < cCens ∧ cSt < cUnc)))])

/-! ### Module 2 (Part 2 upgrade): Repeated honour equilibrium -/

private def honourRepeatedCase (name : String) (v vRep L r cH sPen D η : ℚ) : Json :=
  let stEnf := r * (L * D + sPen) + cH
  let immDet := η * D
  let hMargin := immDet + v * vRep - stEnf
  let dMargin := immDet - stEnf
  let vThresh : Option ℚ := if 0 < vRep then some ((stEnf - immDet) / vRep) else none
  row name
    (obj [("visibility", rat v), ("rep_value", rat vRep),
          ("state_legitimacy", rat L), ("state_reliability", rat r),
          ("conflict_cost", rat cH), ("state_sanction", rat sPen),
          ("stakes", rat D), ("deterrence", rat η)])
    (obj [("honourable_margin", rat hMargin),
          ("dishonoured_margin", rat dMargin),
          ("visibility_threshold", optRat vThresh),
          ("honour_equilibrium_exists", toJson (decide (0 ≤ hMargin)))])

/-! ### Module 9: Debt as a code layer -/

private def debtCase (name : String)
    (P R V e F cE q uLoc uStr s M cDist g κ δ cReset T H stigma rent u0
     σ vC pC aC vS pS aS kProt cAct : ℚ) : Json :=
  let lend := R - P - cE
  let bRep := V - R
  let bDef := V - e * (R + F)
  let rThresh := R / (R + F)
  let eq := decide (0 < lend ∧ bDef < bRep)
  let relS := (1 - q) * uLoc
  let strG := q * (uStr - cE)
  let qSurp := relS + strG
  let enfW := M * s / (1 + s) - cDist * s
  let sOpt := Float.sqrt (f64 M / f64 cDist) - 1.0
  let jAvg := g - (κ * δ / 2) * (T - 1) - cReset / T
  let noR := g - (κ * δ / 2) * (H - 1)
  let tOpt := Float.sqrt (2.0 * f64 cReset / (f64 κ * f64 δ))
  let jBeats := decide (noR < jAvg)
  let cHold := u0 + rent - stigma
  let uncomp := u0 - stigma
  let cEq := decide (0 < stigma ∧ stigma < rent)
  let cScap := σ * vC * aC - kProt * pC - cAct
  let sScap := σ * vS * aS - kProt * pS - cAct
  let cSel := decide (sScap < cScap)
  row name
    (obj [("principal", rat P), ("repayment", rat R), ("project_value", rat V),
          ("enforce_rel", rat e), ("default_penalty", rat F), ("contract_cost", rat cE),
          ("stranger_share", rat q), ("local_surplus", rat uLoc), ("stranger_surplus", rat uStr),
          ("enforcement_strength", rat s), ("trade_ceiling", rat M), ("distortion_cost", rat cDist),
          ("period_gain", rat g), ("distortion_severity", rat κ), ("overhang_drift", rat δ),
          ("reset_cost", rat cReset), ("jubilee_cadence", rat T), ("horizon", rat H),
          ("caste_stigma", rat stigma), ("caste_rent", rat rent), ("mainstream_payoff", rat u0),
          ("debt_stress", rat σ), ("caste_visibility", rat vC), ("caste_protection", rat pC),
          ("caste_attribution", rat aC), ("sovereign_visibility", rat vS),
          ("sovereign_protection", rat pS), ("sovereign_attribution", rat aS),
          ("scapegoat_prot_cost", rat kProt), ("scapegoat_action_cost", rat cAct)])
    (obj [("lender_payoff", rat lend), ("borrower_repay_payoff", rat bRep),
          ("borrower_default_payoff", rat bDef), ("repayment_threshold", rat rThresh),
          ("stranger_credit_equilibrium", toJson eq),
          ("relational_surplus", rat relS), ("quantified_surplus", rat qSurp),
          ("stranger_gain", rat strG), ("enforcement_welfare", rat enfW),
          ("optimal_debt_enforcement", floating sOpt),
          ("jubilee_avg_welfare", rat jAvg), ("no_reset_avg_welfare", rat noR),
          ("optimal_jubilee_cadence", floating tOpt),
          ("jubilee_beats_no_reset", toJson jBeats),
          ("caste_holder_payoff", rat cHold), ("uncompensated_payoff", rat uncomp),
          ("caste_equilibrium", toJson cEq),
          ("caste_scapegoat_payoff", rat cScap), ("sovereign_scapegoat_payoff", rat sScap),
          ("caste_selected_over_sovereign", toJson cSel)])

/-! ### Module 10: History as a stack of code layers -/

private def historyCase (name : String) (obs leg q v army cBull stake : ℚ)
    (depth : Nat) (instCov overhang : ℚ) : Json :=
  let branches : Nat := 2 ^ depth
  let isCam : Bool := decide (depth = 0)
  let pLoc := obs * leg * (1 - q) * (1 - v)
  let lCred := (1 - pLoc) * stake
  let lBull := cBull - army
  let cAdv := lBull - lCred
  let baseReg := if lCred < lBull then "virtual_credit" else "bullion"
  let pStack := pLoc + instCov * (1 - pLoc)
  let lStack := (1 - pStack) * stake
  let stReg := if lStack < lBull then "virtual_credit" else "bullion"
  let cancRest := decide (lBull ≤ lCred + overhang ∧ lCred < lBull)
  row name
    (obj [("local_obs", rat obs), ("local_leg", rat leg), ("stranger_share", rat q),
          ("mobile_violence", rat v), ("army_coin_demand", rat army),
          ("bullion_cost", rat cBull), ("stake", rat stake),
          ("stack_depth", toJson depth), ("inst_coverage", rat instCov),
          ("overhang", rat overhang)])
    (obj [("reflexive_branches", toJson branches), ("is_camera", toJson isCam),
          ("local_credit_reliability", rat pLoc), ("loss_credit", rat lCred),
          ("loss_bullion", rat lBull), ("credit_advantage", rat cAdv),
          ("base_regime", toJson baseReg), ("stacked_credit_reliability", rat pStack),
          ("loss_credit_stacked", rat lStack), ("stacked_regime", toJson stReg),
          ("cancellation_restores_credit", toJson cancRest)])

/-! ### Module 11: Voluntary signal vs enforced rule -/

private def signalCase (name : String) (eL eH dI S : ℚ) : Json :=
  let cL := eL * dI
  let cH := eH * dI
  let vL := S - cL
  let vMim := S - cH
  let vSep := decide (cL < S ∧ S < cH)
  let mL := -cL
  let mH := -cH
  let gap := cH - cL
  let lux := vL - mH
  row name
    (obj [("exposure_low", rat eL), ("exposure_high", rat eH),
          ("info_value", rat dI), ("status_reward", rat S)])
    (obj [("cost_low", rat cL), ("cost_high", rat cH),
          ("voluntary_payoff_low", rat vL), ("voluntary_mimic_high", rat vMim),
          ("voluntary_separates", toJson vSep),
          ("mandate_payoff_low", rat mL), ("mandate_payoff_high", rat mH),
          ("mandate_separates", toJson false),
          ("exposure_cost_gap", rat gap), ("luxury_belief_gap", rat lux)])

/-! ### Module 12: Synchrony as the primitive -/

private def synchronyCase (name : String) (nOsc : ℕ) (B k θ K₀ K F cH cL : ℚ) : Json :=
  let drive := K + F
  let r := drive / (K₀ + drive)
  let nQ : ℚ := (nOsc : ℚ)
  let effDim := nQ / (1 + (nQ - 1) * r ^ 2)
  let fullDim : ℚ := 1
  let rOpt := (1 + 2 * k * (1 - θ)) / (2 * (1 + k))
  let kOpt := K₀ * rOpt / (1 - rOpt)
  let w := B ^ 2 * (r * (1 - r) - k * ((1 - θ) - r) ^ 2)
  let wOpt := B ^ 2 * (rOpt * (1 - rOpt) - k * ((1 - θ) - rOpt) ^ 2)
  let wLock := -(k * (θ * B) ^ 2)
  let wUnc := -(k * ((1 - θ) * B) ^ 2)
  let pH := B * r - cH * K
  let pL := B * r - cL * K
  row name
    (obj [("n_oscillators", toJson nOsc), ("budget", rat B), ("sensitivity", rat k),
          ("condition", rat θ), ("half_sat", rat K₀), ("coupling", rat K),
          ("forcing", rat F), ("cost_high", rat cH), ("cost_low", rat cL)])
    (obj [("coherence", rat r), ("effective_dim", rat effDim), ("full_lock_dim", rat fullDim),
          ("optimal_coherence", rat rOpt), ("optimal_coupling", rat kOpt),
          ("welfare", rat w), ("optimal_welfare", rat wOpt),
          ("full_lock_welfare", rat wLock), ("uncoupled_welfare", rat wUnc),
          ("projected_payoff_high", rat pH), ("projected_payoff_low", rat pL),
          ("screens_mismatched", toJson (decide (0 < pH ∧ pL < 0))),
          ("in_good_region", toJson (decide (0 < w))),
          ("retains_high_dimension", toJson (decide (1 < effDim))),
          ("overshot_optimum", toJson (decide (kOpt < drive)))])

/-! ### Module 13: Channel saturation and faster-is-slower jamming -/

private def channelCase (name : String) (H C uCrit U : ℚ) (m : ℕ) : Json :=
  let sOver := max (H - C) 0
  let exRat := sOver / C
  let disFrac := sOver / H
  let sJam := (2 * C * uCrit * U) / (uCrit ^ 2 + U ^ 2)
  let sDiss := U - sJam
  let mQ : ℚ := (m : ℚ)
  let mOver := max (H - mQ * C) 0
  let uPer := U / mQ
  let mJam := mQ * ((2 * C * uCrit * uPer) / (uCrit ^ 2 + uPer ^ 2))
  let gain := mJam - sJam
  row name
    (obj [("upstream_entropy", rat H), ("channel_capacity", rat C),
          ("threshold_drive", rat uCrit), ("drive", rat U), ("num_channels", toJson m)])
    (obj [("single_overflow", rat sOver), ("excess_ratio", rat exRat),
          ("dissipated_fraction", rat disFrac),
          ("single_jam_throughput", rat sJam), ("single_jam_dissipated", rat sDiss),
          ("in_faster_is_slower", toJson (decide (uCrit < U))),
          ("multi_overflow", rat mOver), ("multi_jam_throughput", rat mJam),
          ("throughput_gain", rat gain), ("multi_relieves_jam", toJson (decide (sJam < mJam)))])

/-! ### Module 14: Rule lifecycle, corruption, and politics -/

private def lifecycleCase (name : String) (W₀ κ v τ cInf cBreak p cPol : ℚ) : Json :=
  let δ := v * τ
  let gap := κ * δ ^ 2
  let wStrict := W₀ - gap
  let corr := gap / (gap + cInf)
  let gLoss := (gap * cInf) / (gap + cInf)
  let wGrease := W₀ - gLoss
  let gGain := wGrease - wStrict
  let wBreak := W₀ - cBreak
  let lag := v / p
  let polGap := κ * lag ^ 2
  let wPol := W₀ - polGap - cPol
  let polCorr := polGap / (polGap + cInf)
  let reg :=
    if wStrict ≥ wBreak then "young_rule"
    else if wGrease ≥ wBreak then "grease_empire"
    else "break_crossover"
  row name
    (obj [("baseline_welfare", rat W₀), ("sensitivity", rat κ), ("drift_rate", rat v),
          ("rule_age", rat τ), ("informal_cost", rat cInf), ("break_cost", rat cBreak),
          ("politics_rate", rat p), ("politics_cost", rat cPol)])
    (obj [("drift", rat δ), ("welfare_gap", rat gap), ("strict_welfare", rat wStrict),
          ("corruption_share", rat corr), ("grease_welfare", rat wGrease),
          ("grease_gain", rat gGain), ("break_welfare", rat wBreak),
          ("politics_welfare", rat wPol), ("politics_corruption", rat polCorr),
          ("regime", toJson reg),
          ("corruption_raises_welfare", toJson (decide (wStrict < wGrease))),
          ("breaking_beats_grease", toJson (decide (wGrease < wBreak))),
          ("politics_dominates_both", toJson (decide (wGrease < wPol ∧ wStrict ≤ wGrease)))])

/-! ### Rational-to-Real cast sanity checks against the proved modules -/

private theorem honour_lossRule_coe (L r cW D : ℚ) :
    (((1 - L * r) * (D + cW) : ℚ) : ℝ) =
      Unification.Anthro.PoliticalEconomy.HonourCulture.lossRule ⟨L, r, cW, 0, 0, D, 1⟩ := by
  unfold Unification.Anthro.PoliticalEconomy.HonourCulture.lossRule
  push_cast
  ring

private theorem rules_optimum_coe (B k θ : ℚ) :
    ((B * (1 + 2 * k * θ) / (2 * (1 + k)) : ℚ) : ℝ) =
      Unification.Anthro.PoliticalEconomy.RulesAndGood.goodOptimum B k θ := by
  unfold Unification.Anthro.PoliticalEconomy.RulesAndGood.goodOptimum
  push_cast
  ring

private theorem weapons_window_coe (cH cL ρ : ℚ) :
    (((1 - ρ) * cL - (1 - ρ) * cH : ℚ) : ℝ) =
      Unification.Anthro.PoliticalEconomy.WeaponsBadges.separatingWindowWidth cH cL ρ := by
  unfold Unification.Anthro.PoliticalEconomy.WeaponsBadges.separatingWindowWidth
    Unification.Anthro.PoliticalEconomy.WeaponsBadges.netSignalCost
  push_cast
  ring

private theorem scapegoat_payoff_coe (σ α κ cAct vis prot attr : ℚ) :
    ((α * σ * vis * attr - κ * prot - cAct : ℚ) : ℝ) =
      Unification.Anthro.PoliticalEconomy.Scapegoat.scapegoatPayoff
        ⟨σ, α, κ, cAct, 1⟩ ⟨vis, prot, attr, 0⟩ := by
  unfold Unification.Anthro.PoliticalEconomy.Scapegoat.scapegoatPayoff
  push_cast
  ring

private theorem debt_jubilee_avg_coe (g κ δ cReset T : ℚ) :
    ((g - (κ * δ / 2) * (T - 1) - cReset / T : ℚ) : ℝ) =
      Unification.Anthro.PoliticalEconomy.DebtCodeLayer.jubileeAvgWelfare g κ δ cReset T := by
  unfold Unification.Anthro.PoliticalEconomy.DebtCodeLayer.jubileeAvgWelfare
  push_cast
  ring

private theorem history_lossCredit_coe (obs leg q v stake : ℚ) :
    (((1 - obs * leg * (1 - q) * (1 - v)) * stake : ℚ) : ℝ) =
      Unification.Anthro.PoliticalEconomy.HistoryStack.lossCredit ⟨obs, leg, q, v, 0, 1, stake⟩ := by
  unfold Unification.Anthro.PoliticalEconomy.HistoryStack.lossCredit
    Unification.Anthro.PoliticalEconomy.HistoryStack.localCreditReliability
  push_cast
  ring

private theorem signal_voluntaryPayoff_coe (e dI S : ℚ) :
    ((S - e * dI : ℚ) : ℝ) =
      Unification.Anthro.PoliticalEconomy.VoluntarySignal.voluntarySignalPayoff e dI S := by
  unfold Unification.Anthro.PoliticalEconomy.VoluntarySignal.voluntarySignalPayoff
    Unification.Anthro.PoliticalEconomy.VoluntarySignal.forgoneCost
  push_cast
  ring

private theorem synchrony_effectiveDim_coe (N : ℕ) (r : ℚ) :
    (((N : ℚ) / (1 + ((N : ℚ) - 1) * r ^ 2) : ℚ) : ℝ) =
      Unification.Anthro.PoliticalEconomy.SynchronyPrimitive.syncEffectiveDim N r := by
  unfold Unification.Anthro.PoliticalEconomy.SynchronyPrimitive.syncEffectiveDim
  push_cast
  ring

private theorem channel_jamThroughput_coe (C uCrit u : ℚ) :
    (((2 * C * uCrit * u) / (uCrit ^ 2 + u ^ 2) : ℚ) : ℝ) =
      Unification.Anthro.PoliticalEconomy.ChannelSaturation.jamThroughput C uCrit u := by
  unfold Unification.Anthro.PoliticalEconomy.ChannelSaturation.jamThroughput
  push_cast
  ring

private theorem lifecycle_corruptionShare_coe (κ cInf δ : ℚ) :
    (((κ * δ ^ 2) / (κ * δ ^ 2 + cInf) : ℚ) : ℝ) =
      Unification.Anthro.PoliticalEconomy.RuleLifecycle.corruptionShare κ cInf δ := by
  unfold Unification.Anthro.PoliticalEconomy.RuleLifecycle.corruptionShare
    Unification.Anthro.PoliticalEconomy.RuleLifecycle.ruleWelfareGap
  push_cast
  ring

private def fixture : Json := obj [
  ("monopoly", .arr #[
    monopolyCase "pacifying_state" 1 1 1 1 6 2 (3/2) (6/5) (9/10) (1/2) (1/4) (1/4) (1/4) (1/4) (5/4),
    monopolyCase "predatory_state" 1 1 1 1 6 2 (3/2) (6/5) (9/10) (5/2) (1/4) (1/4) (1/4) (1/4) (5/4),
    monopolyCase "parity_boundary" 1 1 1 1 6 2 (3/2) (6/5) (9/10) (7/4) (1/4) (1/4) (1/4) (1/4) (5/4),
    monopolyCase "zero_state" 2 2 3 3 0 2 (3/2) (6/5) (9/10) (1/2) (1/2) (1/4) (1/8) (1/8) 1
  ]),
  ("honour", .arr #[
    honourCase "low_legitimacy_honour" (1/5) (1/2) 6 2 4 10 (4/5),
    honourCase "high_legitimacy_rule" (9/10) (9/10) 6 2 4 10 (4/5),
    honourCase "zero_reliability_frontier" (1/2) 0 8 2 4 10 (9/10),
    honourCase "weakness_cost_flip" (3/5) (3/5) 14 2 4 10 (9/10)
  ]),
  ("weapons", .arr #[
    weaponsCase "irreversible_bone_limit" 0 6 4 10 0 1 2 1 9 0 0 5 3 1,
    weaponsCase "partial_retraction_border" 0 6 4 10 (1/2) 1 2 1 9 0 0 5 3 1,
    weaponsCase "full_retraction_pools" 0 6 4 10 1 1 2 1 9 0 0 5 3 1,
    weaponsCase "somatic_dominant_equal_coalition" 0 7 4 10 (1/5) 2 1 1 10 2 1 6 2 1
  ]),
  ("scapegoat", .arr #[
    scapegoatCase "england_1290_conjecture" 4 1 2 (1/2) 10 (1/10) (9/10) (1/5) (9/10) (9/10) (1/10) (4/5) (1/10),
    scapegoatCase "weimar_conjecture" 5 1 2 (1/2) 10 (1/20) 1 (1/10) 1 (4/5) (1/5) (4/5) 0,
    scapegoatCase "low_stress_peace" (1/2) 1 2 (1/2) 10 (1/20) 1 (1/10) 1 (4/5) (1/5) (4/5) 0,
    scapegoatCase "high_protection_deters" 3 1 4 (1/2) 10 (1/10) 1 (1/10) 1 (4/5) (9/10) (4/5) 0
  ]),
  ("religion", .arr #[
    religionCase "at_interior_optimum" 6 2 6 2 9 1 2 5 6 0,
    religionCase "below_optimum_no_screen" 6 2 6 (1/2) 9 1 2 5 6 0,
    religionCase "race_overshoot_positive" 6 2 6 5 9 1 2 5 6 0,
    religionCase "race_overshoot_negative" 6 2 6 9 9 1 2 5 6 0,
    religionCase "retractable_no_lockin" 6 2 6 2 4 1 2 5 6 (3/4)
  ]),
  ("rules", .arr #[
    rulesCase "balanced_interior" 10 2 (1/2) 5,
    rulesCase "total_rule_boundary" 10 2 (1/2) 0,
    rulesCase "unconstrained_agency_boundary" 10 2 (1/2) 10,
    rulesCase "shifted_conditions_high" 10 2 (4/5) 5,
    rulesCase "shifted_conditions_low" 10 2 (1/5) 3
  ]),
  ("authority", .arr #[
    authorityCase "shallow_recovers" [14, 9, 9, 8] 0 (1/2) 0 4 4 16 64,
    authorityCase "moderate_gradient" [14, 9, 9, 8] 4 (1/2) 0 4 4 16 16,
    authorityCase "steep_traps" [14, 9, 9, 8] 36 (1/2) 0 4 4 16 64,
    authorityCase "unbiased_cut" [10, 10, 10, 10] 10 (1/4) 2 3 0 8 4
  ]),
  ("stack", .arr #[
    stackCase "egfr_conjecture" 180 20 (1/5) (1/4) (1/20) 100 150 1,
    stackCase "zero_between_var" 100 0 (1/4) (1/5) (1/10) 50 80 1,
    stackCase "perfect_applier" 150 30 (1/3) (3/10) 0 90 120 (1/2),
    stackCase "no_applier_gain" 120 40 (1/5) (1/4) (1/4) 100 150 1
  ]),
  ("honour_repeated", .arr #[
    honourRepeatedCase "invisible_destroys_equilibrium" 0 10 (4/5) (4/5) 2 4 10 (7/10),
    honourRepeatedCase "visible_sustains_honour" (4/5) 10 (4/5) (4/5) 2 4 10 (7/10),
    honourRepeatedCase "strong_state_eliminates_honour" (1/2) 6 1 1 3 8 10 (7/10),
    honourRepeatedCase "exact_visibility_boundary" (9/25) 10 (4/5) (4/5) 2 4 10 (7/10)
  ]),
  ("debt", .arr #[
    debtCase "jubilee_and_caste_worked" 10 12 20 (4/5) 8 1 (1/2) 6 10 2 9 1 8 1 (1/2) 18 6 40 3 5 4 4 (4/5) (1/5) (3/4) (1/10) (9/10) (1/4) 2 (1/2),
    debtCase "no_enforcement_breaks_credit" 10 12 20 0 8 1 (1/2) 6 10 (1/2) 9 1 8 1 (1/2) 18 10 40 3 5 4 4 (4/5) (1/5) (3/4) (1/10) (9/10) (1/4) 2 (1/2),
    debtCase "overfrequent_reset_negative" 10 12 20 (4/5) 8 1 (1/4) 6 10 5 9 1 8 1 (1/2) 18 1 20 3 5 4 1 (4/5) (1/5) (3/4) (1/10) (9/10) (1/4) 2 (1/2),
    debtCase "uncompensated_no_caste" 10 12 20 (9/10) 8 1 (3/4) 6 10 2 16 1 8 1 (1/2) 18 8 40 5 3 4 4 (4/5) (1/5) (3/4) (1/10) (9/10) (1/4) 2 (1/2)
  ]),
  ("history", .arr #[
    historyCase "era1_agrarian_empires" (9/10) (9/10) (1/10) (1/10) (1/2) 6 10 0 0 3,
    historyCase "era2_axial_age" (2/5) (1/2) (3/5) (7/10) 3 6 10 1 0 0,
    historyCase "era3_middle_ages" (9/10) (4/5) (1/5) (1/5) (1/2) 6 10 1 0 2,
    historyCase "era4_capitalist_empires" (1/2) (3/5) (7/10) (3/5) 3 6 10 3 0 0,
    historyCase "era5_post1971_misfit_and_stack" (3/10) (3/5) (9/10) (1/5) 1 6 10 4 (9/10) 0
  ]),
  ("signal", .arr #[
    signalCase "luxury_belief_separating" (1/5) 2 5 4,
    signalCase "reward_too_low_no_signal" (1/2) 2 5 1,
    signalCase "reward_too_high_both_signal" (1/5) (1/2) 4 3,
    signalCase "high_info_gap_widens_incidence" (1/10) 3 8 5
  ]),
  ("synchrony", .arr #[
    synchronyCase "partial_sync_interior_optimum" 10 10 2 (1/2) 2 2 0 1 4,
    synchronyCase "uncoupled_zero_drive" 10 10 2 (1/2) 2 0 0 1 4,
    synchronyCase "mass_rally_forcing_overshoot" 24 10 2 (1/2) 2 1 17 1 4,
    synchronyCase "shifted_condition_voluntary" 12 10 2 (1/4) 2 4 0 1 3
  ]),
  ("channel", .arr #[
    channelCase "peak_unjammed_single_channel" 4 4 4 4 1,
    channelCase "faster_is_slower_jam_vs_4_exits" 16 4 4 12 4,
    channelCase "severe_panic_vs_8_channels" 32 4 4 24 8,
    channelCase "underloaded_below_threshold" 3 4 4 2 2
  ]),
  ("lifecycle", .arr #[
    lifecycleCase "introduction_optimal_zero_corruption" 10 1 (1/2) 0 12 6 1 1,
    lifecycleCase "middle_grease_empire" 10 1 (1/2) 6 12 6 1 1,
    lifecycleCase "degenerate_break_crossover" 10 1 (1/2) 8 12 6 1 1,
    lifecycleCase "dimensionless_age_rescaled" 10 1 1 3 12 6 2 1
  ])
]

#eval IO.println fixture.pretty

end PoliticalEconomyGolden
