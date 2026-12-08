import FortyTwo.Primitives
import FortyTwo.Guardrails
import FortyTwo.DebtOverride
import FortyTwo.PoliticalEconomy
import FortyTwo.Corpus
import FortyTwo.Literature.CrossWork
import FortyTwo.Law.Medicolegal.Consent
import FortyTwo.Law.Medicolegal.ConsentCode
import FortyTwo.Law.Medicolegal.Causation
import FortyTwo.Law.GuardrailBridge
import FortyTwo.Bridge.Functor
import FortyTwo.Alignment.Disclosure
import FortyTwo.Catalogue.Structures
import FortyTwo.Catalogue.Matcher
import FortyTwo.Catalogue.OpaqueTrials
import FortyTwo.Catalogue.LiteratureBatch2Trials
import FortyTwo.Catalogue.TraditionsBatch2Trials
import FortyTwo.Traditions.CrossTradition
import FortyTwo.GraeberWengrow

/-!
# FortyTwo Axiom Audit

Automated axiom audit verifying that every declaration in `FortyTwo.*` uses only the
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`,
zero `Lean.ofReduceBool` (`native_decide`), and zero custom axioms.
-/

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut checked : Nat := 0
  let mut used : Array Name := #[]
  for (name, _) in env.constants.map₁.toList do
    if name.getRoot == `FortyTwo then
      let axioms ← collectAxioms name
      let unexpected := axioms.filter fun ax => !allowed.contains ax
      unless unexpected.isEmpty do
        throwError "Axiom audit FAILED on {name}: unexpected axioms {unexpected.toList}"
      checked := checked + 1
      for ax in axioms do
        unless used.contains ax do
          used := used.push ax
  let found := allowed.filter used.contains
  logInfo m!"FortyTwo Axiom Audit PASSED: {checked} declarations checked, axioms = {found.toList}, 0 unexpected"
