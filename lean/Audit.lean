/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import FortyTwo
import Lean

/-!
# Axiom Audit for `FortyTwo`

Verifies that every constant defined in every exported module of `FortyTwo`
depends exclusively on the three standard Lean / Mathlib axioms
`[propext, Classical.choice, Quot.sound]`, with zero `sorryAx`, zero
`Lean.ofReduceBool` (`native_decide`), and zero custom axioms.
-/

open Lean in
run_cmd do
  let env ← getEnv
  let exportedModules : Array Name := #[
    `Unification.Alignment.Readout,
    `Unification.Anthro.Badge,
    `Unification.Anthro.ErrorManagement,
    `Unification.Anthro.Nested,
    `Unification.Anthro.PoliticalEconomy.AuthorityGradient,
    `Unification.Anthro.PoliticalEconomy.HonourCulture,
    `Unification.Anthro.PoliticalEconomy.LayeredStack,
    `Unification.Anthro.PoliticalEconomy.Monopoly,
    `Unification.Anthro.PoliticalEconomy.PoliticalReligion,
    `Unification.Anthro.PoliticalEconomy.RulesAndGood,
    `Unification.Anthro.PoliticalEconomy.Scapegoat,
    `Unification.Anthro.PoliticalEconomy.Tiers,
    `Unification.Anthro.PoliticalEconomy.WeaponsBadges,
    `Unification.Anthro.Price,
    `Unification.Anthro.Swarm.CertifiedCompression,
    `Unification.Anthro.Swarm.MissionCommand,
    `Unification.Anthro.Swarm.Readout,
    `Unification.Anthro.Swarm.Veto,
    `Unification.Clocks,
    `Unification.CodeOrigin,
    `Unification.CodeShadow,
    `Unification.CodeTiming,
    `Unification.Coherence,
    `Unification.FeedbackBound,
    `Unification.Hinge,
    `Unification.InfiniteWhole,
    `Unification.Landauer,
    `Unification.Metatime,
    `Unification.OmegaMoves,
    `Unification.Premises,
    `Unification.Quantum.Dynamics,
    `Unification.QuantumClassical,
    `Unification.RecordPrice,
    `Unification.RegistrarCycle,
    `Unification.Registration,
    `Unification.Signalling.ByResolution,
    `Unification.Signalling.Classical,
    `Unification.Signalling.PhysicsLinks.Honesty,
    `Unification.Signalling.Record,
    `Unification.Signalling.Resolution,
    `Unification.Signalling.SelfOpaque,
    `Unification.Simultaneity,
    `Unification.SteadyRegistrar,
    `Unification.TimeFromReversibleWhole,
    `Unification.Triads,
    `Unification.Turbulence,
    `Unification.WriteFluctuation,
    `Whole.BlockMul,
    `Whole.CutsVsWhole,
    `Whole.Objections,
    `Whole.SeparatingTest,
    `Whole.ZeitlinEven,
    `Whole.ZeitlinHardness,
    `Whole.ZeitlinKernel,
    `Whole.ZeitlinSide,
    `Whole.ZeitlinSphere,
    `Whole.ZeitlinWeyl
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
