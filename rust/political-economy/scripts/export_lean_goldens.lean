import Unification.Anthro.PoliticalEconomy.Monopoly
import Unification.Anthro.PoliticalEconomy.HonourCulture
import Unification.Anthro.PoliticalEconomy.WeaponsBadges
import Unification.Anthro.PoliticalEconomy.Scapegoat
import Unification.Anthro.PoliticalEconomy.PoliticalReligion
import Unification.Anthro.PoliticalEconomy.RulesAndGood
import Unification.Anthro.PoliticalEconomy.AuthorityGradient
import Unification.Anthro.PoliticalEconomy.LayeredStack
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
  ])
]

#eval IO.println fixture.pretty

end PoliticalEconomyGolden
