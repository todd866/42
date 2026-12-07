/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Unification.Anthro.Nested
import Unification.Signalling.SelfOpaque
import Unification.Signalling.Record
import Unification.Signalling.Resolution
import Unification.Signalling.ByResolution

/-!
# Mission Command, Honour Dispositions, and Append-Only Audit Logs

A commander holds intent (`Intent`), while agents share a low-dimensional ontology
(`summary : Raw → Ont`) and an honour disposition (`HonourCode`, a predicate over
histories enforced by third-party-visible reputation).

## Main results

1. **Honour bounds actions in unanticipated situations** (`honour_strictly_dominates_dishonour`,
   `best_response_mem_honourable`, `honour_entropy_le_log_admissible`,
   `honour_commitment_record_gain`, `honour_chain_entropy_rate_bound`):
   when third-party observation is faithful and the reputation penalty exceeds the
   temptation gain (`temptation < repCost`), every payoff-maximising action in any
   unanticipated situation lies in the honour-admissible subset `honourableActions code h s`.
   Reusing `Unification.Signalling.Record`, `Resolution`, and `ByResolution`, any action
   distribution or stationary chain supported on that subset obeys the predictability ceiling
   `≤ log |honourableActions code h s|` (strictly below `log n` whenever honour rules out at
   least one action), without the commander specifying which action to take.
2. **Commander needs only intent and summaries** (`commander_invariant_on_summary_fibers`,
   `commander_constant_on_ontology_partition`, `commander_summary_entropy_le_log_card`,
   `mission_command_sufficiency`):
   the commander's steering rule factors through `(intent, summary x)`, inducing a
   `Finpartition` via `Unification.Anthro.Nested` so intra-cell job details stay local.
   The commander's information (entropy of `Unification.Signalling.SelfOpaque.push p summary`)
   is bounded by `log |Ont|` independently of `|Raw|`, while achieving the same strategic
   intent guarantee whenever local honourable execution meets the summary-level target.
3. **Reputation forgery breaks the bound; an append-only audit log restores it**
   (`forgery_breaks_honour_bound`, `appendOnlyLog_faithful`,
   `appendOnlyLog_prefix_preserved`, `appendOnlyLog_restores_honour_bound`,
   `appendOnlyLog_restores_entropy_bound`):
   if an agent can forge a clean visible history at cost `cForge < temptation`, a
   dishonourable action strictly dominates every honourable action even when
   `temptation < repCost`. Replacing malleable reputation reports with an append-only
   audit log (`AppendOnlyLog`) that agents can append to but cannot edit guarantees
   `read (replay h) = h` and prefix preservation, restoring the honour action bound and
   its entropy ceiling.

CONJECTURE: Historical mission-command doctrines (such as Auftragstaktik) and
reputation-policed professional codes may operate through this separation of strategic
intent from local execution, stabilized by tamper-evident third-party records. Testing
this identification empirically requires measuring ontology compression ratios,
third-party observability, and out-of-playbook action variance.
-/

namespace Unification.Anthro.Swarm.MissionCommand

noncomputable section

open Finset BigOperators
open Unification.Landauer
open Unification.TimeFromReversibleWhole
open Unification.Anthro.Nested
open Unification.Signalling.SelfOpaque
open Unification.Signalling.Record
open Unification.Signalling.Resolution
open Unification.Signalling.ByResolution

section HonourDisposition

variable {Sit A : Type*}

/-- A history is a chronological list of `(situation, action)` events. -/
abbrev History (Sit A : Type*) := List (Sit × A)

/-- An honour disposition is a predicate over histories enforced by third-party-visible
reputation. -/
structure HonourCode (Sit A : Type*) where
  admissible : History Sit A → Bool

/-- Actions that preserve honour after history `h` in situation `s`. -/
def honourableActions [Fintype A] [DecidableEq A] (code : HonourCode Sit A)
    (h : History Sit A) (s : Sit) : Finset A :=
  Finset.univ.filter fun a => code.admissible (h ++ [(s, a)]) = true

/-- Third-party reputation penalty incurred on a visible history. -/
def repPenalty (code : HonourCode Sit A) (repCost : ℝ) (visible : History Sit A) : ℝ :=
  if code.admissible visible = true then 0 else repCost

/-- Agent payoff in situation `s` after history `h` when taking action `a` under
third-party observation channel `obs`. -/
def agentPayoff (code : HonourCode Sit A) (taskPayoff : Sit → A → ℝ) (repCost : ℝ)
    (obs : History Sit A → History Sit A) (h : History Sit A) (s : Sit) (a : A) : ℝ :=
  taskPayoff s a - repPenalty code repCost (obs (h ++ [(s, a)]))

/-- Payoff when an agent uses a forgery channel `forge` at cost `cForge`. -/
def forgedPayoff (code : HonourCode Sit A) (taskPayoff : Sit → A → ℝ) (repCost cForge : ℝ)
    (forge : History Sit A → History Sit A) (h : History Sit A) (s : Sit) (a : A) : ℝ :=
  taskPayoff s a - repPenalty code repCost (forge (h ++ [(s, a)])) - cForge

theorem mem_honourableActions_iff [Fintype A] [DecidableEq A] (code : HonourCode Sit A)
    (h : History Sit A) (s : Sit) (a : A) :
    a ∈ honourableActions code h s ↔ code.admissible (h ++ [(s, a)]) = true := by
  simp [honourableActions]

/-- Under faithful third-party observation (`obs = id`), when the reputation penalty
exceeds the temptation gain (`temptation < repCost`), an honourable action strictly
dominates every dishonourable action in any unanticipated situation `s`. -/
theorem honour_strictly_dominates_dishonour [Fintype A] [DecidableEq A]
    (code : HonourCode Sit A) (taskPayoff : Sit → A → ℝ) {repCost temptation : ℝ}
    (h : History Sit A) (s : Sit) {a0 a : A}
    (ha0 : a0 ∈ honourableActions code h s)
    (ha : a ∉ honourableActions code h s)
    (htempt : taskPayoff s a - taskPayoff s a0 ≤ temptation)
    (hrep : temptation < repCost) :
    agentPayoff code taskPayoff repCost id h s a <
      agentPayoff code taskPayoff repCost id h s a0 := by
  have h0 : code.admissible (h ++ [(s, a0)]) = true :=
    (mem_honourableActions_iff code h s a0).mp ha0
  have h1 : code.admissible (h ++ [(s, a)]) ≠ true :=
    fun hc => ha ((mem_honourableActions_iff code h s a).mpr hc)
  unfold agentPayoff repPenalty
  simp only [id_eq, h0, ↓reduceIte, ite_eq_right h1]
  linarith

/-- **Honour bounds the set of rational actions in unanticipated situations.**
Every payoff-maximising action under faithful reputation belongs to
`honourableActions code h s`, without the commander enumerating actions for `s`. -/
theorem best_response_mem_honourable [Fintype A] [DecidableEq A]
    (code : HonourCode Sit A) (taskPayoff : Sit → A → ℝ) {repCost temptation : ℝ}
    (h : History Sit A) (s : Sit) {a0 aStar : A}
    (ha0 : a0 ∈ honourableActions code h s)
    (htempt : ∀ a, a ∉ honourableActions code h s → taskPayoff s a - taskPayoff s a0 ≤ temptation)
    (hrep : temptation < repCost)
    (hbest : ∀ a, agentPayoff code taskPayoff repCost id h s a ≤
      agentPayoff code taskPayoff repCost id h s aStar) :
    aStar ∈ honourableActions code h s := by
  by_contra hnot
  have hstrict := honour_strictly_dominates_dishonour code taskPayoff h s ha0 hnot
    (htempt aStar hnot) hrep
  have hle := hbest a0
  linarith

/-- **Predictability without specifying actions (Shannon entropy bound).**
Any action distribution supported on `honourableActions code h s` has Shannon entropy
at most `log |honourableActions code h s|`. -/
theorem honour_entropy_le_log_admissible [Fintype A] [DecidableEq A]
    (code : HonourCode Sit A) (h : History Sit A) (s : Sit) (p : ProbDist A)
    (hsupp : ∀ a, p.prob a ≠ 0 → a ∈ honourableActions code h s) :
    shannonEntropy p ≤ Real.log ((honourableActions code h s).card : ℝ) :=
  shannonEntropy_le_log_support p (honourableActions code h s) hsupp

/-- **Commitment record gain (reusing `Unification.Signalling.Record`).**
If honour rules out `m` of `n` actions in an unanticipated situation `s`, any
thermodynamic process from the uniform prior to a law supported on
`honourableActions code h s` carries at least `log (n / (n - m))` nats of predictability. -/
theorem honour_commitment_record_gain {bath : ThermalBath} {n m : ℕ}
    (hn : 0 < n) (hm : m < n) (code : HonourCode Sit (Fin n))
    (h : History Sit (Fin n)) (s : Sit)
    (hcard : (honourableActions code h s).card = n - m)
    (proc : ThermodynamicProcess (Ω := Fin n) bath)
    (hinit : proc.initial = @ProbDist.uniform (Fin n) _ ⟨⟨0, hn⟩⟩)
    (hsupp : ∀ a, proc.final.prob a ≠ 0 → a ∈ honourableActions code h s) :
    Real.log ((n : ℝ) / ((n - m : ℕ) : ℝ)) ≤
      shannonEntropy proc.initial - shannonEntropy proc.final :=
  commitment_record_at_least hn hm (honourableActions code h s) hcard proc hinit hsupp

/-- **Trajectory entropy rate bound (reusing `Unification.Signalling.Resolution` and
`ByResolution`).** Any stationary action chain supported on the `n - m` honourable
actions has entropy rate at most `log (n - m)`, strictly below the uncommitted ceiling
`log n` whenever `0 < m`, and the bound is attained by `ByResolution.supportedIid`. -/
theorem honour_chain_entropy_rate_bound {n m : ℕ} [NeZero n] (hm : m < n)
    (code : HonourCode Sit (Fin n)) (h : History Sit (Fin n)) (s : Sit)
    (hcard : (honourableActions code h s).card = n - m)
    (hne : (honourableActions code h s).Nonempty)
    (C : ActionChain (Fin n))
    (hsupp : ∀ a, C.stationary.prob a ≠ 0 → a ∈ honourableActions code h s) :
    entropyRate C ≤ Real.log ((n - m : ℕ) : ℝ) ∧
      entropyRate (supportedIid (honourableActions code h s) hne) =
        Real.log ((n - m : ℕ) : ℝ) ∧
      (0 < m → Real.log ((n - m : ℕ) : ℝ) < Real.log (n : ℝ)) := by
  refine ⟨?_, ?_, ?_⟩
  · have hle := entropyRate_le_log_support C (honourableActions code h s) hsupp
    simpa [hcard] using hle
  · rw [supportedIid_rate, hcard]
  · intro hmpos
    have hpos : (0 : ℝ) < ((n - m : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hm)
    have hlt : ((n - m : ℕ) : ℝ) < (n : ℝ) := Nat.cast_lt.mpr (by omega)
    exact Real.log_lt_log hpos hlt

end HonourDisposition

section CommanderSummaries

variable {Raw Ont Intent Dir A : Type*}

/-- A commander policy that depends solely on `(intent, summary raw)`, never on raw data. -/
def commanderPolicy (steer : Intent × Ont → Dir) (summary : Raw → Ont)
    (intent : Intent) (x : Raw) : Dir :=
  steer (intent, summary x)

/-- **Local details stay local.** Two raw states sharing the same ontology summary receive
the exact same commander directive. -/
theorem commander_invariant_on_summary_fibers (steer : Intent × Ont → Dir)
    (summary : Raw → Ont) (intent : Intent) {x₁ x₂ : Raw}
    (hsum : summary x₁ = summary x₂) :
    commanderPolicy steer summary intent x₁ = commanderPolicy steer summary intent x₂ := by
  unfold commanderPolicy
  rw [hsum]

/-- Equivalence relation on raw states induced by the shared low-dimensional ontology. -/
def ontologySetoid (summary : Raw → Ont) : Setoid Raw where
  r x y := summary x = summary y
  iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩

instance instDecidableRelOntologySetoid [DecidableEq Ont] (summary : Raw → Ont) :
    DecidableRel (ontologySetoid summary).r :=
  fun x y => inferInstanceAs (Decidable (summary x = summary y))

/-- The finite partition of raw states induced by the ontology summary
(via `Mathlib.Order.Partition.Finpartition` and `Unification.Anthro.Nested`). -/
def summaryPartition [DecidableEq Raw] [DecidableEq Ont]
    (summary : Raw → Ont) (U : Finset Raw) : Finpartition U :=
  Finpartition.ofSetSetoid (ontologySetoid summary) U

/-- Any two raw states in the same cell of `summaryPartition` share their summary and
therefore receive the same commander directive. -/
theorem commander_constant_on_ontology_partition [DecidableEq Raw] [DecidableEq Ont]
    (steer : Intent × Ont → Dir) (summary : Raw → Ont) (intent : Intent)
    (U : Finset Raw) {x₁ x₂ : Raw} (hx₁ : x₁ ∈ U) (hx₂ : x₂ ∈ U)
    (hpart : (summaryPartition summary U).part x₁ = (summaryPartition summary U).part x₂) :
    commanderPolicy steer summary intent x₁ = commanderPolicy steer summary intent x₂ := by
  have hmem : x₂ ∈ (summaryPartition summary U).part x₁ := by
    rw [hpart]
    exact (summaryPartition summary U).mem_part hx₂
  have hpart_eq :
      (summaryPartition summary U).part x₁ = {b ∈ U | summary x₁ = summary b} := by
    have hmem_parts : {b ∈ U | summary x₁ = summary b} ∈ (summaryPartition summary U).parts := by
      unfold summaryPartition
      rw [Finpartition.ofSetSetoid_parts, Finset.mem_image]
      exact ⟨x₁, hx₁, rfl⟩
    have hx1_in : x₁ ∈ {b ∈ U | summary x₁ = summary b} := by
      simp [hx₁]
    exact (summaryPartition summary U).part_eq_of_mem hmem_parts hx1_in
  rw [hpart_eq, Finset.mem_filter] at hmem
  exact commander_invariant_on_summary_fibers steer summary intent hmem.2

/-- **Commander information is bounded by the ontology dimension.**
Reusing `Unification.Signalling.SelfOpaque.push`, the Shannon entropy of the commander's
summary observation is at most `log |Ont|`, strictly below the full raw-state ceiling
`log |Raw|` whenever `0 < |Ont| < |Raw|`. -/
theorem commander_summary_entropy_le_log_card [Fintype Raw] [Fintype Ont] [DecidableEq Ont]
    (p : ProbDist Raw) (summary : Raw → Ont) :
    shannonEntropy (push p summary) ≤ Real.log (Fintype.card Ont : ℝ) ∧
      (0 < Fintype.card Ont → Fintype.card Ont < Fintype.card Raw →
        shannonEntropy (push p summary) < Real.log (Fintype.card Raw : ℝ)) := by
  have hle : shannonEntropy (push p summary) ≤ Real.log (Fintype.card Ont : ℝ) :=
    shannonEntropy_le_log_card (push p summary)
  refine ⟨hle, fun hpos hlt => ?_⟩
  have hlog : Real.log (Fintype.card Ont : ℝ) < Real.log (Fintype.card Raw : ℝ) :=
    Real.log_lt_log (Nat.cast_pos.mpr hpos) (Nat.cast_lt.mpr hlt)
  linarith

/-- **Mission-command sufficiency.** If agents executing locally under the commander's
summary directive `steer (intent, summary x)` meet the summary-level intent target
`target (summary x)` on every raw state `x`, then expected strategic performance under
summary-only steering meets the expected target without transmitting raw state data. -/
theorem mission_command_sufficiency [Fintype Raw]
    (p : ProbDist Raw) (summary : Raw → Ont) (steer : Intent × Ont → Dir)
    (intent : Intent) (localExec : Raw → Dir → A)
    (objective : Raw → A → ℝ) (target : Ont → ℝ)
    (hlocal : ∀ x : Raw, target (summary x) ≤
      objective x (localExec x (commanderPolicy steer summary intent x))) :
    ∑ x : Raw, p.prob x * target (summary x) ≤
      ∑ x : Raw, p.prob x * objective x (localExec x (commanderPolicy steer summary intent x)) :=
  Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hlocal x) (p.nonneg x)

end CommanderSummaries

section ForgeryAndAuditLog

variable {Sit A Log : Type*}

/-- **Forgery breaks the honour bound.** Even when `temptation < repCost`, if an agent can
forge a clean visible history (`code.admissible (forge (h ++ [(s, a)])) = true`) at cost
`cForge` strictly below the temptation gain of a dishonourable action `a`, then playing
`a` with forgery strictly dominates every honourable action `a0`. -/
theorem forgery_breaks_honour_bound [Fintype A] [DecidableEq A]
    (code : HonourCode Sit A) (taskPayoff : Sit → A → ℝ) {repCost cForge : ℝ}
    (forge : History Sit A → History Sit A) (h : History Sit A) (s : Sit) {a0 a : A}
    (ha0 : a0 ∈ honourableActions code h s)
    (hforged_clean : code.admissible (forge (h ++ [(s, a)])) = true)
    (hcheap : cForge < taskPayoff s a - taskPayoff s a0) :
    agentPayoff code taskPayoff repCost id h s a0 <
      forgedPayoff code taskPayoff repCost cForge forge h s a := by
  have h0 : code.admissible (h ++ [(s, a0)]) = true :=
    (mem_honourableActions_iff code h s a0).mp ha0
  unfold agentPayoff forgedPayoff repPenalty
  simp only [id_eq, h0, hforged_clean, ↓reduceIte]
  linarith

/-- An append-only audit log that agents can append events to but cannot edit or erase. -/
structure AppendOnlyLog (Sit A Log : Type*) where
  empty : Log
  append : Log → Sit × A → Log
  read : Log → History Sit A
  read_empty : read empty = []
  read_append : ∀ l e, read (append l e) = read l ++ [e]

/-- State of an append-only audit log after committing every event in history `h`. -/
def AppendOnlyLog.replay (L : AppendOnlyLog Sit A Log) (h : History Sit A) : Log :=
  h.foldl L.append L.empty

private lemma replay_append_aux (L : AppendOnlyLog Sit A Log) (l : Log) (h : History Sit A) :
    L.read (h.foldl L.append l) = L.read l ++ h := by
  induction h generalizing l with
  | nil => simp
  | cons e es ih =>
    simp only [List.foldl_cons]
    rw [ih, L.read_append, List.append_assoc, List.singleton_append]

/-- **Faithfulness of an append-only audit log.** Reading the committed log recovers the
exact true history with no alteration or omission. -/
theorem appendOnlyLog_faithful (L : AppendOnlyLog Sit A Log) (h : History Sit A) :
    L.read (L.replay h) = h := by
  unfold AppendOnlyLog.replay
  rw [replay_append_aux, L.read_empty, List.nil_append]

/-- **Prefix preservation.** Appending a new event strictly extends the audited history
without editing any prior entry. -/
theorem appendOnlyLog_prefix_preserved (L : AppendOnlyLog Sit A Log)
    (h : History Sit A) (e : Sit × A) :
    L.read (L.replay h) <+: L.read (L.replay (h ++ [e])) := by
  rw [appendOnlyLog_faithful, appendOnlyLog_faithful]
  exact List.prefix_append h [e]

/-- **Append-only audit log restores the honour bound.** When third-party reputation
evaluates `fun hist => L.read (L.replay hist)`, every dishonourable action is strictly
dominated by an honourable action whenever `temptation < repCost`, confining all
best-response actions back to `honourableActions code h s`. -/
theorem appendOnlyLog_restores_honour_bound [Fintype A] [DecidableEq A]
    (L : AppendOnlyLog Sit A Log) (code : HonourCode Sit A)
    (taskPayoff : Sit → A → ℝ) {repCost temptation : ℝ}
    (h : History Sit A) (s : Sit) {a0 aStar : A}
    (ha0 : a0 ∈ honourableActions code h s)
    (htempt : ∀ a, a ∉ honourableActions code h s → taskPayoff s a - taskPayoff s a0 ≤ temptation)
    (hrep : temptation < repCost)
    (hbest : ∀ a, agentPayoff code taskPayoff repCost (fun hist => L.read (L.replay hist)) h s a ≤
      agentPayoff code taskPayoff repCost (fun hist => L.read (L.replay hist)) h s aStar) :
    aStar ∈ honourableActions code h s := by
  have hobs : (fun hist => L.read (L.replay hist)) = id := funext (appendOnlyLog_faithful L)
  rw [hobs] at hbest
  exact best_response_mem_honourable code taskPayoff h s ha0 htempt hrep hbest

/-- **Append-only audit log restores the predictability ceiling.** Any action law supported
on best responses under an append-only audit log obeys `shannonEntropy p ≤ log |S|`. -/
theorem appendOnlyLog_restores_entropy_bound [Fintype A] [DecidableEq A]
    (L : AppendOnlyLog Sit A Log) (code : HonourCode Sit A)
    (taskPayoff : Sit → A → ℝ) {repCost temptation : ℝ}
    (h : History Sit A) (s : Sit) {a0 : A}
    (ha0 : a0 ∈ honourableActions code h s)
    (htempt : ∀ a, a ∉ honourableActions code h s → taskPayoff s a - taskPayoff s a0 ≤ temptation)
    (hrep : temptation < repCost)
    (p : ProbDist A)
    (hrat : ∀ a, p.prob a ≠ 0 →
      ∀ a', agentPayoff code taskPayoff repCost (fun hist => L.read (L.replay hist)) h s a' ≤
        agentPayoff code taskPayoff repCost (fun hist => L.read (L.replay hist)) h s a) :
    shannonEntropy p ≤ Real.log ((honourableActions code h s).card : ℝ) := by
  refine honour_entropy_le_log_admissible code h s p ?_
  intro a ha
  exact appendOnlyLog_restores_honour_bound L code taskPayoff h s ha0 htempt hrep (hrat a ha)

end ForgeryAndAuditLog

end

open Lean in
run_cmd do
  let declarations := (← getEnv).constants.foldStage2
    (fun names name _ => names.push name) (#[] : Array Name)
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut used : Array Name := #[]
  for name in declarations do
    let axioms ← collectAxioms name
    let unexpected := axioms.filter fun axiomName => !allowed.contains axiomName
    unless unexpected.isEmpty do
      throwError "collectAxioms {name}: unexpected axioms {unexpected.toList}"
    for axiomName in axioms do
      unless used.contains axiomName do
        used := used.push axiomName
  let found := allowed.filter used.contains
  logInfo m!"Lean.collectAxioms: {declarations.size} declarations, axioms {found.toList}, 0 unexpected"

end Unification.Anthro.Swarm.MissionCommand
