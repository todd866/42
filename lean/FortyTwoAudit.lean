/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import FortyTwo
import Throughline
import Lean

/-!
# Axiom Audit for `FortyTwo`

Verifies that every constant defined in every exported module of `42`
(`Signalling.*`, `Anthro.*`, `Ethics.*`, and `FortyTwo.*`) depends exclusively
on the three standard Lean / Mathlib axioms
`[propext, Classical.choice, Quot.sound]`, with zero `sorryAx`, zero
`Lean.ofReduceBool` (`native_decide`), and zero custom axioms.
-/

open Lean in
run_cmd do
  let env ← getEnv
  let exportedModules : Array Name := #[
    `Anthro.Assemblies,
    `Anthro.Cities,
    `Throughline,
    `Anthro.Gifts,
    `FortyTwo.Law,
    `Anthro.Honour,
    `Anthro.Ritual,
    `Throughline.Contest,
    `Throughline.Hamilton,
    `Throughline.Luck,
    `Throughline.Segmentary,
    `Throughline.Threshold,
    `Anthro.Legibility,
    `Anthro.Property,
    `FortyTwo.Economics,
    `Signalling.Games,
    `Signalling.Games.CrawfordSobel,
    `Signalling.Games.ESS,
    `Signalling.Games.GrimTrigger,
    `Signalling.Games.Lewis,
    `Signalling.Games.ReplicatorStability,
    `Signalling.Games.Rubinstein,
    `Signalling.Games.SelfForecast,
    `Anthro.Commons,
    `Anthro.Commons.Tragedy,
    `Anthro.Commons.Ostrom,
    `Anthro.Commons.MultiplicativeLuck,
    `Anthro.Commons.Gini,
    `Anthro.Power,
    `Anthro.Power.Lanchester,
    `Anthro.Power.ReverseDominance,
    `Anthro.Power.Asabiya,
    `Anthro.Power.WarAltruism,
    `Anthro.SocialStructure,
    `Anthro.SocialStructure.CulturalGroupSelection,
    `Anthro.SocialStructure.FissionFusion,
    `Anthro.SocialStructure.GroupCompetition,
    `Anthro.SocialStructure.LayerRatios,
    `Anthro.SocialStructure.NestedLayers,
    `Anthro.SocialStructure.NonlinearCompetition,
    `Anthro.SocialStructure.SecularCycles,
    `Anthro.SocialStructure.StructuralDemographic,
    `Anthro.Decisions,
    `Anthro.Decisions.ErrorManagementSDT,
    `Anthro.Decisions.LessIsMore,
    `Anthro.Decisions.ScoringGap,
    `Anthro.Decisions.TakeTheBest,
    `Anthro.Decisions.TwoResolutions,
    `Anthro.LifeHistory,
    `Anthro.LifeHistory.DualInheritance,
    `Anthro.LifeHistory.EulerLotka,
    `Anthro.LifeHistory.ForceOfSelection,
    `Anthro.LifeHistory.Grandmother,
    `Anthro.LifeHistory.Hamilton,
    `Anthro.LifeHistory.Leslie,
    `Anthro.LifeHistory.SexRatio,
    `Anthro.LifeHistory.SmithFretwell,
    `Signalling.Games.ZeroSumCycles,
    `Signalling.Games.Exploitable,
    `Signalling.Games.CostlySignals,
    `Signalling.Games.CooperationRules,
    `Signalling.Games.NetworkReciprocity,
    `Signalling.Games.GroupSelection,
    `Signalling.Games.PublicGoods,
    `Signalling.Games.IndirectReciprocity,
    `Signalling.Games.RandomGames,
    `Signalling.Games.Commitment,
    `Signalling.Games.PricedRecord,
    `Signalling.Games.NoEquilibrium,
    `Signalling.Games.Coordination,
    `Signalling.Games.OpaqueCommitment,
    `Signalling.Games.ArgmaxUniform,
    `Anthro.States,
    `Anthro.States.Olson,
    `Anthro.States.Circumscription,
    `Anthro.States.EliteContest,
    `Anthro.States.FlatPower,
    `Anthro.Selectorate,
    `Anthro.Selectorate.Core,
    `Anthro.Selectorate.Loyalty,
    `Anthro.Selectorate.Survival,
    `Anthro.Selectorate.Handbook,
    `Anthro.Selectorate.Forecast,
    `Signalling.Games.IndependentReplies,
    `Signalling.Games.Selection,
    `Signalling.Games.FocalPoints,
    `Anthro.Legibility.TaxCode,
    `Anthro.Legibility.Segmentary,
    `Anthro.Legibility.ExitVoice,
    `Anthro.Legibility.BigMan,
    `Anthro.Property.Inheritance,
    `Anthro.Property.Bourgeois,
    `Anthro.Property.Tenure,
    `Anthro.Property.MarriageRights,
    `Signalling.Games.ManyPlayerReplies,
    `Signalling.Games.CodeReach,
    `Signalling.Games.MultiSelection,
    `Signalling.Games.StochasticStability,
    `Signalling.Games.LocalConventions,
    `Signalling.Games.Axelrod,
    `Signalling.Games.Axelrod.CollectiveStability,
    `Signalling.Games.Axelrod.ClusterInvasion,
    `Signalling.Games.Axelrod.NiceProvocable,
    `Signalling.Games.Axelrod.NeutralDrift,
    `Signalling.Games.Axelrod.ErrorsAndWSLS,
    `Anthro.Ritual.CostlyRitual,
    `Anthro.Ritual.CRED,
    `Anthro.Ritual.BelievedMonitoring,
    `Anthro.Ritual.RitualReach,
    `Anthro.Honour.Deterrence,
    `Anthro.Honour.Feud,
    `Anthro.Honour.Compensation,
    `Anthro.Honour.FeudScale,
    `Anthro.Honour.HostMeal,
    `Signalling.Games.ChainStore,
    `Signalling.Games.KrepsWilson,
    `Signalling.Games.FudenbergLevine,
    `Signalling.Games.ToughPartners,
    `Signalling.Games.OneShot,
    `Signalling.Games.StackelbergReply,
    `Signalling.Games.KrepsWilsonEq,
    `Signalling.Games.ImperfectMonitoring,
    `Signalling.Games.RubinsteinSPE,
    `Signalling.Games.WarOfAttrition,
    `Signalling.Games.OutsideOption,
    `Anthro.Gifts.GiftExchange,
    `Anthro.Gifts.Potlatch,
    `Anthro.Gifts.Kula,
    `Anthro.Gifts.Reciprocity,
    `Anthro.Cities.Zipf,
    `Anthro.Cities.Scaling,
    `Anthro.Cities.Schelling,
    `Anthro.Cities.KulaCycle,
    `Anthro.Assemblies.Council,
    `Anthro.Assemblies.MedianVoter,
    `Anthro.Assemblies.Sortition,
    `Anthro.Assemblies.Insurance,
    `Anthro.KinshipAlgebra.Weil,
    `Anthro.KinshipAlgebra.Sections,
    `Anthro.KinshipAlgebra.Exchange,
    `Anthro.Scaling.FlatBound,
    `Anthro.Scaling.Codes,
    `Anthro.Scaling.MeasuredFlat,
    `Anthro.Scaling.Layers,
    `Signalling.ByResolution,
    `Signalling.PhysicsLinks.Honesty,
    `Signalling.Resolution,
    `Anthro.Badge,
    `Anthro.Behaviour,
    `Anthro.Behaviour.Conformist,
    `Anthro.Behaviour.EmbodiedCapital,
    `Anthro.Behaviour.HuntingSignal,
    `Anthro.Behaviour.RiskSensitive,
    `Anthro.Codes,
    `Anthro.Codes.CodeSubstitution,
    `Anthro.Codes.HierarchyCodes,
    `Anthro.Codes.Landau,
    `Anthro.Codes.MeasuredFlatness,
    `Anthro.Codes.Prestige,
    `Anthro.Codes.WinnerLoser,
    `Anthro.Codes.WinnerLoserRandom,
    `Anthro.Culture,
    `Anthro.Culture.Internalisation,
    `Anthro.Culture.Language,
    `Anthro.Culture.Markers,
    `Anthro.Culture.Ratchet,
    `Anthro.Culture.Tasmania,
    `Anthro.Culture.Writing,
    `Anthro.Epidemics,
    `Anthro.Epidemics.CommunitySize,
    `Anthro.Epidemics.FinalSize,
    `Anthro.Epidemics.GroupSize,
    `Anthro.Epidemics.KinCare,
    `Anthro.Mating,
    `Anthro.Mating.Assortative,
    `Anthro.Mating.Bateman,
    `Anthro.Mating.Runaway,
    `Anthro.Mating.Secretary,
    `Anthro.Rearing,
    `Anthro.Rearing.Alloparenting,
    `Anthro.Rearing.Charnov,
    `Anthro.Rearing.SecretaryDerived,
    `Anthro.Rearing.Weaning,
    `Anthro.Medicine,
    `Anthro.Medicine.Fever,
    `Anthro.Medicine.Mismatch,
    `Anthro.Medicine.Resistance,
    `Anthro.Medicine.SmokeDetector,
    `Anthro.Mind,
    `Anthro.Mind.LowMood,
    `Anthro.Mind.SocialRank,
    `Anthro.Mind.Variance,
    `Anthro.Mind.AnxietyCalibration,
    `Anthro.Ageing,
    `Anthro.Ageing.Hamilton,
    `Anthro.Ageing.Pleiotropy,
    `Anthro.Ageing.Soma,
    `Anthro.Ageing.Menopause,
    `Anthro.Appetite,
    `Anthro.Appetite.SetPoint,
    `Anthro.Appetite.Ratchet,
    `Anthro.Appetite.Rebound,
    `Anthro.Appetite.BingeCycle,
    `Anthro.Demography,
    `Anthro.Demography.MarriagePayments,
    `Anthro.Demography.QuantityQuality,
    `Anthro.Demography.TimeBudget,
    `Anthro.Family,
    `Anthro.Family.OperationalSexRatio,
    `Anthro.Family.ParentOffspring,
    `Anthro.Family.PolygynyThreshold,
    `Anthro.Family.TriversWillard,
    `Anthro.Foraging,
    `Anthro.Foraging.FoodSharing,
    `Anthro.Foraging.IdealFree,
    `Anthro.Foraging.MarginalValue,
    `Anthro.Foraging.PreyChoice,
    `Anthro.PoliticalEconomy.AuthorityGradient,
    `Anthro.PoliticalEconomy.ChannelSaturation,
    `Anthro.PoliticalEconomy.DebtCodeLayer,
    `Anthro.PoliticalEconomy.HistoryStack,
    `Anthro.PoliticalEconomy.HonourCulture,
    `Anthro.PoliticalEconomy.LayeredStack,
    `Anthro.PoliticalEconomy.Monopoly,
    `Anthro.PoliticalEconomy.PoliticalReligion,
    `Anthro.PoliticalEconomy.RuleLifecycle,
    `Anthro.PoliticalEconomy.RulesAndGood,
    `Anthro.PoliticalEconomy.Scapegoat,
    `Anthro.PoliticalEconomy.SynchronyPrimitive,
    `Anthro.PoliticalEconomy.Tiers,
    `Anthro.PoliticalEconomy.VoluntarySignal,
    `Anthro.PoliticalEconomy.WeaponsBadges,
    `Anthro.Religion.ClassicalPilots,
    `Anthro.Religion.RulingsAndDrift,
    `Anthro.Religion.UndefinedGood,
    `Anthro.Swarm.CertifiedCompression,
    `Anthro.Swarm.MissionCommand,
    `Anthro.Swarm.Readout,
    `Anthro.Swarm.Veto,
    `Ethics.DyadicDeontic,
    `Ethics.FortyTwoBridge,
    `Ethics.GewirthPGC,
    `Ethics.GodelOntological,
    `Ethics.InputOutput,
    `Ethics.SemanticalEmbedding,
    `FortyTwo.Alignment.Disclosure,
    `FortyTwo.Bridge.Ageing,
    `FortyTwo.Bridge.Aviation,
    `FortyTwo.Bridge.Ethics,
    `FortyTwo.Bridge.Functor,
    `FortyTwo.Bridge.Historiography,
    `FortyTwo.Bridge.Immune,
    `FortyTwo.Bridge.Quantum,
    `FortyTwo.Bridge.Schema,
    `FortyTwo.Catalogue.LiteratureBatch2Trials,
    `FortyTwo.Catalogue.Matcher,
    `FortyTwo.Catalogue.OpaqueTrials,
    `FortyTwo.Catalogue.Structures,
    `FortyTwo.Catalogue.TraditionsBatch2Trials,
    `FortyTwo.Corpus,
    `FortyTwo.DebtOverride,
    `FortyTwo.Economics.Arrow,
    `FortyTwo.Economics.Auctions,
    `FortyTwo.Economics.BankRuns,
    `FortyTwo.Economics.BilateralTrade,
    `FortyTwo.Economics.Bondareva,
    `FortyTwo.Economics.Coase,
    `FortyTwo.Economics.Condorcet,
    `FortyTwo.Economics.EfficiencyWage,
    `FortyTwo.Economics.GibbardSatterthwaite,
    `FortyTwo.Economics.KiyotakiWright,
    `FortyTwo.Economics.Lemons,
    `FortyTwo.Economics.Matching,
    `FortyTwo.Economics.MatchingIncentives,
    `FortyTwo.Economics.May,
    `FortyTwo.Economics.NashBargaining,
    `FortyTwo.Economics.PrincipalAgent,
    `FortyTwo.Economics.PropertyRights,
    `FortyTwo.Economics.PublicGood,
    `FortyTwo.Economics.Reputation,
    `FortyTwo.Economics.RevenueEquivalence,
    `FortyTwo.Economics.Ricardo,
    `FortyTwo.Economics.Shapley,
    `FortyTwo.Economics.Tournament,
    `FortyTwo.Economics.Welfare,
    `FortyTwo.GraeberWengrow.AnarchistAnthropology,
    `FortyTwo.GraeberWengrow.BullshitJobs,
    `FortyTwo.GraeberWengrow.DawnOfEverything,
    `FortyTwo.GraeberWengrow.Debt,
    `FortyTwo.GraeberWengrow.OnKings,
    `FortyTwo.GraeberWengrow.Synthesis,
    `FortyTwo.GraeberWengrow.UtopiaOfRules,
    `FortyTwo.GraeberWengrow.ValueTheory,
    `FortyTwo.GraeberWengrow.WengrowMonsters,
    `FortyTwo.Guardrails,
    `FortyTwo.Law.Enforcement.Becker,
    `FortyTwo.Law.Enforcement.Community,
    `FortyTwo.Law.Enforcement.Compliance,
    `FortyTwo.Law.Enforcement.Constitution,
    `FortyTwo.Law.Enforcement.Contagion,
    `FortyTwo.Law.Enforcement.Corruption,
    `FortyTwo.Law.Enforcement.Displacement,
    `FortyTwo.Law.Enforcement.Dixit,
    `FortyTwo.Law.Enforcement.Ellickson,
    `FortyTwo.Law.Enforcement.Holdup,
    `FortyTwo.Law.Enforcement.Lockin,
    `FortyTwo.Law.Enforcement.Plea,
    `FortyTwo.Law.Enforcement.Protection,
    `FortyTwo.Law.Enforcement.Record,
    `FortyTwo.Law.Enforcement.Reputation,
    `FortyTwo.Law.Enforcement.Trust,
    `FortyTwo.Law.War.Ambiguity,
    `FortyTwo.Law.War.Balance,
    `FortyTwo.Law.War.Bargaining,
    `FortyTwo.Law.War.Escalation,
    `FortyTwo.Law.War.Commitment,
    `FortyTwo.Law.War.Legitimacy,
    `FortyTwo.Law.War.Linkage,
    `FortyTwo.Law.War.NegativeSum,
    `FortyTwo.Law.War.PrivateInfo,
    `FortyTwo.Law.War.Conflict,
    `FortyTwo.Law.War.Threats,
    `FortyTwo.Law.War.PowerTransition,
    `FortyTwo.Law.War.Trap,
    `FortyTwo.Law.War.Triangle,
    `FortyTwo.Law.GuardrailBridge,
    `FortyTwo.Law.Medicolegal.Causation,
    `FortyTwo.Law.Medicolegal.Consent,
    `FortyTwo.Law.Medicolegal.ConsentCode,
    `FortyTwo.Literature.Antigone,
    `FortyTwo.Literature.Bacchae,
    `FortyTwo.Literature.BhagavadGita,
    `FortyTwo.Literature.BillyBudd,
    `FortyTwo.Literature.BleakHouse,
    `FortyTwo.Literature.CrossWork,
    `FortyTwo.Literature.DerProcess,
    `FortyTwo.Literature.DonQuixote,
    `FortyTwo.Literature.Frankenstein,
    `FortyTwo.Literature.GrandInquisitor,
    `FortyTwo.Literature.GulliversTravels,
    `FortyTwo.Literature.HeartOfDarkness,
    `FortyTwo.Literature.Iliad,
    `FortyTwo.Literature.Inferno,
    `FortyTwo.Literature.IvanIlyich,
    `FortyTwo.Literature.LesMiserables,
    `FortyTwo.Literature.MeasureForMeasure,
    `FortyTwo.Literature.MerchantOfVenice,
    `FortyTwo.Literature.NjalsSaga,
    `FortyTwo.Literature.OedipusRex,
    `FortyTwo.Literature.Oresteia,
    `FortyTwo.Literature.ParadiseLost,
    `FortyTwo.Literature.ThePrince,
    `FortyTwo.PoliticalEconomy,
    `FortyTwo.Primitives,
    `FortyTwo.Traditions.CrossTradition
  ]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut idxToMod : Std.HashMap Nat Name := {}
  for modName in exportedModules do
    match env.getModuleIdx? modName with
    | some idx => idxToMod := idxToMod.insert idx.toNat modName
    | none => throwError "Exported module {modName} not loaded in environment"

  let mut modDecls : Std.HashMap Name (Array Name) := {}
  for modName in exportedModules do
    modDecls := modDecls.insert modName #[]

  for (name, _) in env.constants.map₁ do
    if let some idx := env.getModuleIdxFor? name then
      if let some modName := idxToMod[idx.toNat]? then
        let arr := modDecls[modName]?.getD #[]
        modDecls := modDecls.insert modName (arr.push name)

  let mut totalKernel : Nat := 0
  let mut totalUserDecls : Nat := 0
  let mut totalTheorems : Nat := 0
  let mut usedAll : Array Name := #[]

  for modName in exportedModules do
    let names := (modDecls[modName]?.getD #[]).qsort (fun a b => a.toString < b.toString)
    let mut modUser : Nat := 0
    let mut modThms : Nat := 0
    let mut modUsed : Array Name := #[]
    for name in names do
      let axioms ← collectAxioms name
      let unexpected := axioms.filter fun ax => !allowed.contains ax
      unless unexpected.isEmpty do
        throwError "UNEXPECTED AXIOMS in {modName} :: {name}: {unexpected.toList}"
      totalKernel := totalKernel + 1
      for ax in axioms do
        unless modUsed.contains ax do
          modUsed := modUsed.push ax
        unless usedAll.contains ax do
          usedAll := usedAll.push ax
      let isAux :=
        name.isInternalDetail ||
        isAuxRecursor env name ||
        isNoConfusion env name ||
        (match name with
         | .str _ s =>
           s.startsWith "_cstage" || s.startsWith "_closed" || s.startsWith "_boxed" ||
           s.startsWith "match_" || s.startsWith "eq_" || s.endsWith "_eq_1" ||
           s == "rec" || s == "recOn" || s == "casesOn" || s == "brecOn" ||
           s == "below" || s == "noConfusion" || s == "noConfusionType" ||
           s == "ctorIdx" || s == "toCtorIdx" || s == "elim" || s == "sizeOf_spec" ||
           s == "inj" || s == "injEq" || s == "mk"
         | _ => false)
      unless isAux do
        modUser := modUser + 1
        totalUserDecls := totalUserDecls + 1
        if let some info := env.find? name then
          if info.isTheorem then
            modThms := modThms + 1
            totalTheorems := totalTheorems + 1
    let foundMod := allowed.filter modUsed.contains
    logInfo m!"[OK] {modName}: {modUser} decls ({modThms} theorems, {names.size} kernel constants), axioms={foundMod.toList}"

  let foundAll := allowed.filter usedAll.contains
  logInfo m!"AUDIT_SUMMARY: {exportedModules.size} modules, {totalUserDecls} declarations, {totalTheorems} theorems, {totalKernel} kernel constants, axioms={foundAll.toList}, unexpected=0"
