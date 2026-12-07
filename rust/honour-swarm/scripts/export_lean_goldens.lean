import Unification.Anthro.Swarm.Readout
import Unification.Anthro.Swarm.MissionCommand
import Unification.Anthro.Swarm.Veto
import Unification.Anthro.Swarm.CertifiedCompression
import Lean.Data.Json

/-!
Executable golden vectors for `rust/honour-swarm`.
Imports the proved Lean modules `Readout`, `MissionCommand`, `Veto`, and
`CertifiedCompression`, proves exact rational-to-real cast lemmas linking every
executable evaluator to the corresponding Lean definition, and emits a JSON grid via `#eval`.
-/

namespace HonourSwarmGolden

open Lean
open Unification.Anthro.Swarm.Readout
open Unification.Anthro.Swarm.MissionCommand
open Unification.Anthro.Swarm.Veto
open Unification.Anthro.Swarm.CertifiedCompression

private def obj := Json.mkObj
private def jlist (encode : α → Json) (xs : List α) : Json := .arr (xs.map encode).toArray
private def rat (q : ℚ) : Json := obj [("num", toJson q.num), ("den", toJson q.den)]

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

/-! ## Executable rational mirrors with Lean cast proofs -/

private def betweenVarQ (σy ρ : ℚ) : ℚ := ρ ^ 2 * σy ^ 2
private def withinSpreadSqQ (σy ρ : ℚ) : ℚ := (1 - ρ ^ 2) * σy ^ 2
private def mseWithGroupQ (D d : ℕ) (σy ρ : ℚ) : ℚ :=
  withinSpreadSqQ σy ρ * ((((D - min (d - 1) D : ℕ) : ℚ)) / (D : ℚ))
private def mseNoGroupQ (D d : ℕ) (σy ρ : ℚ) : ℚ :=
  betweenVarQ σy ρ + withinSpreadSqQ σy ρ * ((((D - min d D : ℕ) : ℚ)) / (D : ℚ))
private def readoutFloorQ (D d : ℕ) (σy ρ : ℚ) : ℚ :=
  if d = 0 then σy ^ 2 else min (mseWithGroupQ D d σy ρ) (mseNoGroupQ D d σy ρ)

private theorem betweenVarQ_coe (σy ρ : ℚ) :
    ((betweenVarQ σy ρ : ℚ) : ℝ) = betweenVariance (σy : ℝ) (ρ : ℝ) := by
  simp [betweenVarQ, betweenVariance]

private theorem withinSpreadSqQ_coe (σy ρ : ℚ) :
    ((withinSpreadSqQ σy ρ : ℚ) : ℝ) = withinSpreadSq (σy : ℝ) (ρ : ℝ) := by
  simp [withinSpreadSqQ, withinSpreadSq]

private theorem mseWithGroupQ_coe (D d : ℕ) (σy ρ : ℚ) :
    ((mseWithGroupQ D d σy ρ : ℚ) : ℝ) = mseWithGroup D d (σy : ℝ) (ρ : ℝ) := by
  simp [mseWithGroupQ, mseWithGroup, withinSpreadSqQ, withinSpreadSq]

private theorem mseNoGroupQ_coe (D d : ℕ) (σy ρ : ℚ) :
    ((mseNoGroupQ D d σy ρ : ℚ) : ℝ) = mseNoGroup D d (σy : ℝ) (ρ : ℝ) := by
  simp [mseNoGroupQ, mseNoGroup, betweenVarQ, betweenVariance, withinSpreadSqQ, withinSpreadSq]

private theorem readoutFloorQ_coe (D d : ℕ) (σy ρ : ℚ) :
    ((readoutFloorQ D d σy ρ : ℚ) : ℝ) = readoutErrorFloor D d (σy : ℝ) (ρ : ℝ) := by
  unfold readoutFloorQ readoutErrorFloor
  split_ifs
  · simp
  · rw [Rat.cast_min, mseWithGroupQ_coe, mseNoGroupQ_coe]

private def popAnovaQ (outcomes weights : List ℚ) (groups : List ℕ) : ℚ × ℚ × ℚ :=
  let popMean := (weights.zip outcomes).foldl (fun acc (w, y) => acc + w * y) 0
  let indexed := (outcomes.zip weights).zip groups
  let groupMean (g : ℕ) : ℚ :=
    let gw := indexed.foldl (fun acc ((_, w), gr) => if gr == g then acc + w else acc) 0
    let gwy := indexed.foldl (fun acc ((y, w), gr) => if gr == g then acc + w * y else acc) 0
    if gw == 0 then 0 else gwy / gw
  let tot := indexed.foldl (fun acc ((y, w), _) => acc + w * (y - popMean) ^ 2) 0
  let bet := indexed.foldl (fun acc ((_, w), g) => acc + w * (groupMean g - popMean) ^ 2) 0
  let wit := indexed.foldl (fun acc ((y, w), g) => acc + w * (y - groupMean g) ^ 2) 0
  (tot, bet, wit)

private def readoutCase (name : String) (D d : ℕ) (σy ρ : ℚ)
    (outcomes weights : List ℚ) (groups : List ℕ) : Json :=
  let bv := betweenVarQ σy ρ
  let ws := withinSpreadSqQ σy ρ
  let wg := mseWithGroupQ D d σy ρ
  let ng := mseNoGroupQ D d σy ρ
  let fl := readoutFloorQ D d σy ρ
  let pen := ng - fl
  let beats := decide ((1 : ℚ) < ((D + 1 : ℕ) : ℚ) * ρ ^ 2)
  let (tot, bet, wit) := popAnovaQ outcomes weights groups
  row name
    (obj [
      ("d_world", toJson D),
      ("d_agent", toJson d),
      ("sigma_y", rat σy),
      ("rho", rat ρ),
      ("pop_outcomes", jlist rat outcomes),
      ("pop_weights", jlist rat weights),
      ("pop_groups", toJson groups)
    ])
    (obj [
      ("between_variance", rat bv),
      ("within_spread_sq", rat ws),
      ("mse_with_group", rat wg),
      ("mse_no_group", rat ng),
      ("readout_error_floor", rat fl),
      ("ban_noticing_penalty", rat pen),
      ("group_beats_single_feature", toJson beats),
      ("pop_total_var", rat tot),
      ("pop_between_var", rat bet),
      ("pop_within_var", rat wit)
    ])

/-! ## Mission command executable mirrors -/

private def listLog : AppendOnlyLog ℕ ℕ (List (ℕ × ℕ)) where
  empty := []
  append l e := l ++ [e]
  read l := l
  read_empty := rfl
  read_append _ _ := rfl

private def maxRat (xs : List ℚ) : ℚ :=
  match xs with
  | [] => 0
  | x :: rest => rest.foldl max x

private def missionCase (name : String) (payoffs : List ℚ) (honourable : List Bool)
    (repCost forgeCost : ℚ) (rawStates ontStates : ℕ) (hist : List (ℕ × ℕ)) : Json :=
  let paired := payoffs.zip honourable
  let honPays := (paired.filter (·.2)).map (·.1)
  let disPays := (paired.filter (!·.2)).map (·.1)
  let bestHon := maxRat honPays
  let (bestDisAud, bestDisForged, holdsAud, breaksForge) :=
    if disPays.isEmpty then
      (bestHon, bestHon, true, false)
    else
      let maxDis := maxRat disPays
      let aud := maxDis - repCost
      let forg := maxDis - forgeCost
      (aud, forg, decide (aud < bestHon), decide (bestHon < forg))
  let replayed := listLog.read (listLog.replay hist)
  let faithful := decide (replayed == hist)
  let n := payoffs.length
  let hCount := honPays.length
  let ruledOut := n - hCount
  let entCeil := Float.log hCount.toFloat
  let recNats := Float.log (n.toFloat / hCount.toFloat)
  let cmdCeil := Float.log ontStates.toFloat
  let rawCeil := Float.log rawStates.toFloat
  let histJson := jlist (fun (s, a) => obj [("situation", toJson s), ("action", toJson a)]) hist
  row name
    (obj [
      ("task_payoffs", jlist rat payoffs),
      ("honourable", toJson honourable),
      ("rep_cost", rat repCost),
      ("forge_cost", rat forgeCost),
      ("raw_states", toJson rawStates),
      ("ontology_states", toJson ontStates),
      ("history", histJson)
    ])
    (obj [
      ("n_actions", toJson n),
      ("honourable_count", toJson hCount),
      ("ruled_out_count", toJson ruledOut),
      ("best_honourable_payoff", rat bestHon),
      ("best_dishonourable_audited_payoff", rat bestDisAud),
      ("best_dishonourable_forged_payoff", rat bestDisForged),
      ("honour_bound_holds_audited", toJson holdsAud),
      ("forgery_breaks_bound", toJson breaksForge),
      ("audit_log_faithful", toJson faithful),
      ("honour_entropy_ceiling_nats", floating entCeil),
      ("commitment_record_nats", floating recNats),
      ("commander_entropy_ceiling_nats", floating cmdCeil),
      ("raw_entropy_ceiling_nats", floating rawCeil)
    ])

/-! ## Veto & accountability executable mirrors with cast proofs -/

private def badgeHarmQ (q e cFP : ℚ) : ℚ := (1 - q) * e * cFP
private def cmdPayoffQ (v cRev α h : ℚ) : ℚ := v - cRev - α * h
private def vetoSavingQ (q e eCmd cFP : ℚ) : ℚ := (1 - q) * (e - eCmd) * cFP

private theorem cmdPayoffQ_coe (v cRev α h : ℚ) :
    ((cmdPayoffQ v cRev α h : ℚ) : ℝ) = commanderPayoff (v : ℝ) (cRev : ℝ) (α : ℝ) (h : ℝ) := by
  simp [cmdPayoffQ, commanderPayoff]

private theorem vetoSavingQ_coe (q e eCmd cFP : ℚ) :
    ((vetoSavingQ q e eCmd cFP : ℚ) : ℝ) =
      vetoHarmSaving (q : ℝ) (e : ℝ) (eCmd : ℝ) (cFP : ℝ) := by
  simp [vetoSavingQ, vetoHarmSaving]

private def vetoCase (name : String) (D d : ℕ) (σy ρ q e eCmd eCens cFP cRoute taskVal α : ℚ) :
    Json :=
  let fl := readoutFloorQ D d σy ρ
  let ng := mseNoGroupQ D d σy ρ
  let unsupH := badgeHarmQ q e cFP
  let cmdH := badgeHarmQ q eCmd cFP
  let censH := badgeHarmQ q eCens cFP
  let saving := unsupH - cmdH
  let censLoss := ng + censH
  let unsupLoss := fl + unsupH
  let stackLoss := fl + cmdH + cRoute
  let denVeto := cmdPayoffQ taskVal cRoute 0 cmdH
  let denSkip := cmdPayoffQ taskVal 0 0 unsupH
  let liabVeto := cmdPayoffQ taskVal cRoute α cmdH
  let liabSkip := cmdPayoffQ taskVal 0 α unsupH
  let accVeto := cmdPayoffQ taskVal cRoute 1 cmdH
  let accSkip := cmdPayoffQ taskVal 0 1 unsupH
  let thresh : Json := if saving > 0 then rat (cRoute / saving) else Json.null
  row name
    (obj [
      ("d_world", toJson D),
      ("d_agent", toJson d),
      ("sigma_y", rat σy),
      ("rho", rat ρ),
      ("overlap_q", rat q),
      ("agent_error_e", rat e),
      ("commander_error_e", rat eCmd),
      ("censored_error_e", rat eCens),
      ("c_fp", rat cFP),
      ("review_cost", rat cRoute),
      ("task_value", rat taskVal),
      ("liability_share", rat α)
    ])
    (obj [
      ("unsupervised_ind_harm", rat unsupH),
      ("commander_ind_harm", rat cmdH),
      ("veto_harm_saving", rat saving),
      ("censored_system_loss", rat censLoss),
      ("unsupervised_system_loss", rat unsupLoss),
      ("stacked_system_loss", rat stackLoss),
      ("dominates_censored", toJson (decide (stackLoss ≤ censLoss))),
      ("dominates_unsupervised", toJson (decide (stackLoss ≤ unsupLoss))),
      ("deniable_payoff_veto", rat denVeto),
      ("deniable_payoff_skip", rat denSkip),
      ("liable_payoff_veto", rat liabVeto),
      ("liable_payoff_skip", rat liabSkip),
      ("accountable_payoff_veto", rat accVeto),
      ("accountable_payoff_skip", rat accSkip),
      ("accountability_threshold", thresh),
      ("full_accountability_enforces_veto", toJson (decide (accSkip ≤ accVeto)))
    ])

/-! ## Certified compression executable mirrors (using Lean-defined `compressCohort` directly) -/

private def triageJson : TriageDecision → Json
  | .noAction => toJson "no_action"
  | .scheduleFollowUp => toJson "schedule_follow_up"
  | .immediateEscalation => toJson "immediate_escalation"

private def criteriaJson (c : ScreeningCriteria) : Json :=
  obj [
    ("min_age", toJson c.minAge),
    ("min_systolic", toJson c.minSystolic),
    ("min_biomarker_x10", toJson c.minBiomarkerX10),
    ("min_risk_flags", toJson c.minRiskFlags),
    ("urgent_systolic", toJson c.urgentSystolic),
    ("urgent_biomarker_x10", toJson c.urgentBiomarkerX10)
  ]

private def recordJson (r : ScreeningRecord) : Json :=
  obj [
    ("age_years", toJson r.ageYears),
    ("systolic_mmhg", toJson r.systolicMmHg),
    ("biomarker_x10", toJson r.biomarkerX10),
    ("risk_flags", toJson r.riskFlags),
    ("nuisance_tag", toJson r.nuisanceTag)
  ]

private def summaryJson (s : CohortSummary) : Json :=
  obj [
    ("total_records", toJson s.totalRecords),
    ("routine_count", toJson s.routineCount),
    ("follow_up_count", toJson s.followUpCount),
    ("urgent_count", toJson s.urgentCount)
  ]

private def entropyFloat (probs : List ℚ) : Float :=
  probs.foldl (fun acc q =>
    let p := q.num.toFloat / q.den.toFloat
    if p > 0.0 then acc - p * Float.log p else acc) 0.0

private def certifiedCase (name : String) (crit : ScreeningCriteria)
    (records : List ScreeningRecord) (altTags : List ℕ)
    (wageLow wageHigh certCost attemptPenalty epsBinding : ℚ)
    (regionProbs nuisanceProbs : List ℚ) : Json :=
  let sum := compressCohort crit records
  let altRecords := (records.zip altTags).map fun (r, tag) => { r with nuisanceTag := tag }
  let altSum := compressCohort crit altRecords
  let nuisInv := decide (sum = altSum)
  let conserved := decide
    (sum.routineCount + sum.followUpCount + sum.urgentCount = sum.totalRecords ∧
     sum.totalRecords = records.length)
  let gap := wageHigh - wageLow
  let sepHolds := decide (wageLow < wageHigh ∧ certCost < gap)
  let epsDeters := decide (epsBinding * gap < attemptPenalty)
  let hR := entropyFloat regionProbs
  let hN := entropyFloat nuisanceProbs
  let hRaw := hR + hN
  let rawDens := if hRaw > 0.0 then hR / hRaw else 0.0
  let compDens := if hR > 0.0 then 1.0 else 0.0
  row name
    (obj [
      ("criteria", criteriaJson crit),
      ("records", jlist recordJson records),
      ("alt_nuisance_tags", toJson altTags),
      ("wage_low", rat wageLow),
      ("wage_high", rat wageHigh),
      ("cert_cost", rat certCost),
      ("attempt_penalty", rat attemptPenalty),
      ("eps_binding", rat epsBinding),
      ("region_probs", jlist rat regionProbs),
      ("nuisance_probs", jlist rat nuisanceProbs)
    ])
    (obj [
      ("summary", summaryJson sum),
      ("actionable_count", toJson sum.actionableCount),
      ("triage_decision", triageJson (triageOfSummary sum)),
      ("nuisance_invariant", toJson nuisInv),
      ("counts_conserved", toJson conserved),
      ("separation_holds", toJson sepHolds),
      ("eps_binding_deters_forgery", toJson epsDeters),
      ("region_entropy_nats", floating hR),
      ("nuisance_entropy_nats", floating hN),
      ("raw_entropy_nats", floating hRaw),
      ("raw_signal_density", floating rawDens),
      ("compressed_signal_density", floating compDens)
    ])

private def gpRubric : ScreeningCriteria :=
  { minAge := 45, minSystolic := 140, minBiomarkerX10 := 65,
    minRiskFlags := 2, urgentSystolic := 180, urgentBiomarkerX10 := 90 }

private def allVectors : Json :=
  let readoutGrid := [
    readoutCase "d1_group_dominant" 8 1 1 (7/10)
      [1, 3, 5, 7] [1/4, 1/4, 1/4, 1/4] [0, 0, 1, 1],
    readoutCase "d3_partial_individual" 8 3 1 (7/10)
      [0, 2, 4, 6] [1/8, 3/8, 3/8, 1/8] [0, 0, 1, 1],
    readoutCase "d9_full_escape" 8 9 1 (7/10)
      [2, 2, 6, 6] [1/4, 1/4, 1/4, 1/4] [0, 0, 1, 1],
    readoutCase "weak_group_correlation" 8 2 2 (1/5)
      [1, 2, 3, 4] [1/4, 1/4, 1/4, 1/4] [0, 1, 0, 1],
    readoutCase "zero_budget" 4 0 (3/2) (3/5)
      [1, 5] [1/2, 1/2] [0, 1]
  ]
  let missionGrid := [
    missionCase "honour_holds_forgery_breaks"
      [1, 1, 8/5, 7/5] [true, true, false, false] (6/5) (1/10) 64 4 [(0, 0), (1, 1), (2, 0)],
    missionCase "high_forge_cost_prevents_break"
      [2, 3/2, 5/2, 9/4] [true, true, false, false] 1 (4/5) 32 4 [(10, 0), (11, 1)],
    missionCase "weak_rep_penalty_fails_even_audited"
      [1, 2, 5/2] [true, true, false] (1/4) 0 16 2 [],
    missionCase "all_honourable_boundary"
      [3/2, 2] [true, true] 1 0 8 2 [(0, 1)]
  ]
  let vetoGrid := [
    vetoCase "stacked_strictly_dominates_both"
      8 2 1 (7/10) (1/4) (3/10) (1/50) 0 2 (1/20) 5 (1/2),
    vetoCase "zero_route_ideal_commander"
      8 1 1 (7/10) (1/5) (2/5) 0 0 3 0 4 (1/4),
    vetoCase "high_review_cost_exceeds_saving"
      8 4 1 (7/10) (4/5) (1/5) (1/10) 0 1 (1/10) 3 (1/2),
    vetoCase "exact_accountability_threshold"
      4 1 1 (3/5) (1/2) (2/5) (1/10) 0 2 (3/20) 4 (1/2)
  ]
  let certifiedGrid := [
    certifiedCase "gp_routine_only_zero_cost_sep" gpRubric
      [⟨32, 118, 52, 0, 10001⟩, ⟨41, 126, 56, 1, 10002⟩, ⟨52, 124, 54, 0, 10003⟩, ⟨29, 115, 50, 0, 10004⟩]
      [99901, 99902, 99903, 99904]
      0 1 0 (1/1000) (1/1000000)
      [1/2, 1/2] [1/4, 1/4, 1/4, 1/4],
    certifiedCase "gp_followup_cohort" gpRubric
      [⟨58, 146, 61, 1, 20001⟩, ⟨49, 128, 68, 0, 20002⟩, ⟨63, 132, 59, 3, 20003⟩, ⟨36, 145, 55, 1, 20004⟩, ⟨51, 122, 57, 1, 20005⟩]
      [7, 42, 0, 123456, 88]
      1 3 (1/2) (1/10) (1/100)
      [1/4, 3/4] [1/8, 1/8, 1/8, 1/8, 1/8, 1/8, 1/8, 1/8],
    certifiedCase "gp_urgent_escalation_cohort" gpRubric
      [⟨67, 186, 72, 2, 30001⟩, ⟨54, 138, 94, 1, 30002⟩, ⟨47, 144, 60, 0, 30003⟩, ⟨39, 120, 53, 0, 30004⟩]
      [555, 666, 777, 888]
      0 5 0 (1/100) (1/1000)
      [1/3, 1/3, 1/3] [1/2, 1/2],
    certifiedCase "empty_cohort_weak_binding_boundary" gpRubric
      [] []
      2 3 1 (1/10) (1/5)
      [1] [1/2, 1/2],
    certifiedCase "exact_threshold_boundaries" gpRubric
      [⟨45, 140, 64, 0, 1⟩, ⟨44, 140, 65, 2, 2⟩, ⟨20, 180, 50, 0, 3⟩, ⟨20, 110, 90, 0, 4⟩]
      [4, 3, 2, 1]
      0 2 (1/4) (1/2) (1/10)
      [1/4, 1/4, 1/2] [1/2, 1/4, 1/4]
  ]
  obj [
    ("readout", .arr readoutGrid.toArray),
    ("mission-command", .arr missionGrid.toArray),
    ("veto", .arr vetoGrid.toArray),
    ("certified-compression", .arr certifiedGrid.toArray)
  ]

#eval IO.println allVectors.pretty

end HonourSwarmGolden
