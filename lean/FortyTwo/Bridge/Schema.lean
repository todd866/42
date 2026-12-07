/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import FortyTwo.Primitives
import FortyTwo.Guardrails
import FortyTwo.PoliticalEconomy

/-!
# Shared Interface: A Whole with Readouts (`WholeWithReadouts`)

This module defines the single shared mathematical structure underlying the four domains of
the unification bridge:

1. **Quantum measurement** (`FortyTwo.Bridge.Quantum`)
2. **Aviation safety** (`FortyTwo.Bridge.Aviation`)
3. **Ethics and AI guardrails** (`FortyTwo.Bridge.Ethics`)
4. **Historiography and archives** (`FortyTwo.Bridge.Historiography`)

A `WholeWithReadouts` consists of:
* a high-dimensional state space `State` with an injective evaluation into `WholeVal`,
* a family of low-dimensional readouts `readout : ReadoutIdx → State → ReadoutVal`
  (cuts, measurement bases, checklists, statutory rules, or archival records),
* a high-dimensional override or judge `judge : State → Outcome` paired with an operating-point
  welfare functional `multilevelWelfare anchorBudget driftSensitivity θ a` trading off readout
  anchoring (`B - a`) against override agency (`a`), and
* a four-axis escalation structure `caseProfile : Case → EscalationProfile` governing when a
  hard lockout / mandatory escalation without override is justified.

## The Common Four-Part Theorem Schema

Stated **once** for every `W : WholeWithReadouts`:

* **(a) Cuts vs whole** (`schema_a_readouts_do_not_determine_whole`,
  `schema_a_finite_family_cannot_determine_whole`):
  no finite family of low-dimensional readouts determines the whole.
* **(b) Readout enforced as the whole without override**
  (`schema_b_strict_readout_loses_unseen`, `schema_b_strict_readout_collapses_welfare`,
  `schema_b_finite_strict_caps_complexity`):
  forcing behaviour through the readouts with override removed loses distinctions the readouts
  cannot see, errs on blind-spot pairs separated by the judge, caps complexity, and drives
  operating welfare strictly negative.
* **(c) Good / safe / true region is interior and moves**
  (`schema_c_good_region_interior_and_moves`):
  every positive-welfare operating point lies strictly in `(0, B)`, the unique interior optimum
  moves strictly with environmental condition `θ`, and any frozen anchor/rule incurs a positive
  quadratic drift gap and exits the good region once drift is large enough.
* **(d) Exact escalation characterization**
  (`schema_d_escalation_iff`, `schema_d_escalation_is_rare`,
  `schema_d_escalation_exPost_worthless`):
  hard escalation without override is justified *if and only if* the case is simultaneously
  silent, catastrophic, low-dimensional, and irreversible (`1 / 16` of the binary profile
  lattice, where ex-post accountability is worthless).
-/

namespace FortyTwo.Bridge

noncomputable section

open Finset
open FortyTwo.Primitives
open FortyTwo.Guardrails
open FortyTwo.PoliticalEconomy

/-! ## Core Structure: A Whole with Readouts -/

/-- A unified "whole with readouts" structure shared across quantum measurement, aviation
safety, ethics/guardrails, and historiography. -/
structure WholeWithReadouts where
  /-- Human-readable domain label. -/
  domainName : String
  /-- Underlying state space of the whole system. -/
  State : Type
  /-- High-dimensional value space of the whole (quantum state/algebra, flight safety whole,
  undefined moral good, or full historical past). -/
  WholeVal : Type
  /-- Injective evaluation identifying the whole (no distinct states have identical whole value). -/
  wholeEval : State → WholeVal
  wholeEval_inj : Function.Injective wholeEval
  /-- Index set of the low-dimensional readout family (cuts, bases, checklist items, rules,
  or archival channels). -/
  ReadoutIdx : Type
  /-- Codomain of each low-dimensional readout. -/
  ReadoutVal : Type
  /-- The family of low-dimensional readouts on the state space. -/
  readout : ReadoutIdx → State → ReadoutVal
  /-- Output / decision space for both strict readout policies and the high-D override/judge. -/
  Outcome : Type
  /-- High-dimensional override / judge with access to the full state. -/
  judge : State → Outcome
  /-- Witness that the readout family has a blind spot: two distinct states with identical
  readout profile that the high-dimensional judge distinguishes. -/
  blindSpot :
    ∃ x y : State,
      x ≠ y ∧
      (∀ i : ReadoutIdx, readout i x = readout i y) ∧
      judge x ≠ judge y
  /-- Total operating budget `B > 0` partitioned between override agency `a` and anchor/rule
  rigidity `B - a`. -/
  anchorBudget : ℝ
  anchorBudget_pos : 0 < anchorBudget
  /-- Alignment / drift sensitivity `k > 0` measuring penalty when a fixed anchor drifts from
  the moving condition `θ`. -/
  driftSensitivity : ℝ
  driftSensitivity_pos : 0 < driftSensitivity
  /-- Domain failure/intervention categories evaluated for hard escalation without override. -/
  Case : Type
  /-- Assignment of each domain case to its four-axis escalation profile. -/
  caseProfile : Case → EscalationProfile

namespace WholeWithReadouts

variable (W : WholeWithReadouts)

/-- Joint readout profile produced by the entire readout family on state `s`. -/
def profile (s : W.State) : W.ReadoutIdx → W.ReadoutVal :=
  fun i => W.readout i s

/-- View the whole evaluation directly as an `UndefinedGood` from `FortyTwo.Primitives`. -/
def toUndefinedGood : UndefinedGood W.State W.WholeVal where
  eval := W.wholeEval
  separates := W.wholeEval_inj

/-- Operating welfare at condition `θ` and override agency `a ∈ [0, B]`
(with readout/anchor rigidity `B - a`), reusing `FortyTwo.Primitives.multilevelWelfare`. -/
def operatingWelfare (θ a : ℝ) : ℝ :=
  multilevelWelfare W.anchorBudget W.driftSensitivity θ a

/-- Unique interior operating optimum at condition `θ`, reusing `FortyTwo.Primitives.goodOptimum`. -/
def operatingOptimum (θ : ℝ) : ℝ :=
  goodOptimum W.anchorBudget W.driftSensitivity θ

/-- Quadratic drift gap incurred when an anchor frozen at founding condition `θ₀` is applied
under drifted condition `θ`, reusing `FortyTwo.PoliticalEconomy.ruleDriftGap`. -/
def anchorDriftGap (θ₀ θ : ℝ) : ℝ :=
  ruleDriftGap W.anchorBudget W.driftSensitivity θ₀ θ

/-- A hard escalation (removing override on case `c`) is justified iff `c`'s profile satisfies
the four-axis `EscalationContract` (silent + catastrophic + low-dimensional + irreversible). -/
def IsJustifiedEscalation (c : W.Case) : Prop :=
  EscalationContract (W.caseProfile c)

instance (c : W.Case) : Decidable (W.IsJustifiedEscalation c) := by
  unfold IsJustifiedEscalation
  infer_instance

/-! ## Helper: Constructing a Blind-Spot Witness from Finite Cardinality -/

/-- Whenever a finite state space has strictly more states than joint readout profiles
(`|ReadoutVal| ^ |ReadoutIdx| < |State|`) and `judge` is injective, a blind-spot pair
automatically exists by pigeonhole. -/
theorem blindSpot_of_card_lt {State ReadoutIdx ReadoutVal Outcome : Type}
    [Fintype State] [Fintype ReadoutIdx] [DecidableEq ReadoutIdx] [Fintype ReadoutVal]
    (readout : ReadoutIdx → State → ReadoutVal)
    (judge : State → Outcome) (hjudge : Function.Injective judge)
    (hcard : Fintype.card ReadoutVal ^ Fintype.card ReadoutIdx < Fintype.card State) :
    ∃ x y : State,
      x ≠ y ∧
      (∀ i : ReadoutIdx, readout i x = readout i y) ∧
      judge x ≠ judge y := by
  have hlt : Fintype.card (ReadoutIdx → ReadoutVal) < Fintype.card State := by
    simpa [Fintype.card_fun] using hcard
  obtain ⟨x, y, hxy, hprof⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun s i => readout i s) hlt
  refine ⟨x, y, hxy, fun i => congrFun hprof i, fun hjeq => hxy (hjudge hjeq)⟩

/-! ## Common Theorem Schema (a)–(d) -/

/-- **Schema (a) — Cuts vs Whole:** the readout family does not determine the whole.
No decoder `f : (ReadoutIdx → ReadoutVal) → WholeVal` reconstructs `wholeEval` on all states. -/
theorem schema_a_readouts_do_not_determine_whole :
    ¬ ∃ f : (W.ReadoutIdx → W.ReadoutVal) → W.WholeVal,
        ∀ s : W.State, f (W.profile s) = W.wholeEval s := by
  rintro ⟨f, hf⟩
  obtain ⟨x, y, hxy, hread, _⟩ := W.blindSpot
  have hprof : W.profile x = W.profile y := funext hread
  have hval : W.wholeEval x = W.wholeEval y := by
    rw [← hf x, ← hf y, hprof]
  exact hxy (W.wholeEval_inj hval)

/-- **Schema (a') — No Finite Family of Low-Dimensional Readouts Determines a Finite Whole:**
on any finite state space with `k ^ m < |State|`, no `m`-element family of `k`-valued readouts
determines `W.wholeEval`. -/
theorem schema_a_finite_family_cannot_determine_whole [Fintype W.State] {m k : ℕ}
    (π : Fin m → W.State → Fin k) (hdim : k ^ m < Fintype.card W.State) :
    ¬ ∃ f : (Fin m → Fin k) → W.WholeVal,
        ∀ s : W.State, f (curriculumProfile π s) = W.wholeEval s :=
  finite_projections_cannot_equal_good π W.toUndefinedGood hdim

/-- **Schema (b) — Strict Readout Without Override Loses What Readouts Cannot See:**
any policy `strictPolicy` forced to factor through the readout family with override removed
merges the blind-spot pair `(x, y)` and therefore disagrees with the high-dimensional judge on
at least one of `{x, y}`. -/
theorem schema_b_strict_readout_loses_unseen
    (strictPolicy : (W.ReadoutIdx → W.ReadoutVal) → W.Outcome) :
    ∃ x y : W.State,
      x ≠ y ∧
      strictPolicy (W.profile x) = strictPolicy (W.profile y) ∧
      (strictPolicy (W.profile x) ≠ W.judge x ∨ strictPolicy (W.profile y) ≠ W.judge y) := by
  obtain ⟨x, y, hxy, hread, hjudge⟩ := W.blindSpot
  have hprof : W.profile x = W.profile y := funext hread
  have hsame : strictPolicy (W.profile x) = strictPolicy (W.profile y) := by rw [hprof]
  refine ⟨x, y, hxy, hsame, ?_⟩
  by_cases hx : strictPolicy (W.profile x) = W.judge x
  · right
    intro hy
    apply hjudge
    rw [← hx, hsame, hy]
  · left
    exact hx

/-- **Schema (b') — Enforcing a Readout Strictly with Override Removed (`a = 0`) Collapses
Operating Welfare:** for any `θ > 0`, removing override drives operating welfare strictly below
zero (`-(k * (θ * B)^2) < 0`), strictly below the interior optimum. -/
theorem schema_b_strict_readout_collapses_welfare {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    W.operatingWelfare θ 0 = -(W.driftSensitivity * (θ * W.anchorBudget) ^ 2) ∧
      W.operatingWelfare θ 0 < 0 ∧
      W.operatingWelfare θ 0 < W.operatingWelfare θ (W.operatingOptimum θ) := by
  have h0 : W.operatingWelfare θ 0 = -(W.driftSensitivity * (θ * W.anchorBudget) ^ 2) :=
    total_rule_collapses_welfare W.anchorBudget W.driftSensitivity θ
  have hneg : W.operatingWelfare θ 0 < 0 := by
    rw [h0]
    have hpos : 0 < W.driftSensitivity * (θ * W.anchorBudget) ^ 2 :=
      mul_pos W.driftSensitivity_pos (sq_pos_of_pos (mul_pos hθ0 W.anchorBudget_pos))
    linarith
  have hdiff := multilevelWelfare_diff_from_optimum
    (B := W.anchorBudget) (k := W.driftSensitivity) (θ := θ) (a := 0)
    (by linarith [W.driftSensitivity_pos])
  have hopt_pos : 0 < W.operatingOptimum θ := by
    unfold operatingOptimum goodOptimum
    have hden : 0 < 2 * (1 + W.driftSensitivity) := by linarith [W.driftSensitivity_pos]
    have hnum : 0 < W.anchorBudget * (1 + 2 * W.driftSensitivity * θ) :=
      mul_pos W.anchorBudget_pos (by nlinarith [W.driftSensitivity_pos])
    exact div_pos hnum hden
  have hsq_pos : 0 < (1 + W.driftSensitivity) * (0 - W.operatingOptimum θ) ^ 2 := by
    have h1k : 0 < 1 + W.driftSensitivity := by linarith [W.driftSensitivity_pos]
    have hne : 0 - W.operatingOptimum θ ≠ 0 := by linarith
    exact mul_pos h1k (sq_pos_of_ne_zero hne)
  have hlt : W.operatingWelfare θ 0 < W.operatingWelfare θ (W.operatingOptimum θ) := by
    unfold operatingWelfare operatingOptimum at *
    linarith
  exact ⟨h0, hneg, hlt⟩

/-- **Schema (b'') — Finite Strict Readout Without Override Caps Behavioural and Future
Complexity:** direct link to `Primitives.strict_rule_without_override_bounds_complexity`. -/
theorem schema_b_finite_strict_caps_complexity {k : ℕ}
    (R : FaithfulReadout W.State k) (hdim : k < Nat.card W.State) (n : ℕ) :
    Nat.card (Set.range R.behaviour) ≤ k ∧
      Nat.card (Set.range R.behaviour) < Nat.card W.State ∧
      Nat.card (Set.range fun x => R.future x n) ≤ k ∧
      Nat.card (Set.range fun x => R.future x n) < Nat.card W.State :=
  strict_rule_without_override_bounds_complexity R hdim n

/-- **Schema (c) — The Good / Safe / True Region Is Strictly Interior and Moves:**
1. Every positive-welfare operating point lies strictly inside `(0, B)`.
2. For `θ ∈ (0, 1)`, the unique optimum `a*(θ)` lies strictly inside `(0, B)` and achieves
   strictly positive welfare, strictly dominating both rigid lockout (`a = 0`) and unstructured
   abandonment (`a = B`).
3. The optimum moves strictly with conditions: `θ₁ < θ₂ → a*(θ₁) < a*(θ₂)`.
4. Any anchor frozen at `θ₀` suffers strictly positive quadratic drift gap
   `k^2 * B^2 * (θ - θ₀)^2 / (1 + k)` once `θ ≠ θ₀`, and exits the good region
   (`operatingWelfare θ a₀ < 0`) whenever drift mismatch exceeds `a₀ * (B - a₀)`. -/
theorem schema_c_good_region_interior_and_moves :
    (∀ θ a : ℝ, 0 < W.operatingWelfare θ a → 0 < a ∧ a < W.anchorBudget) ∧
    (∀ θ : ℝ, 0 < θ → θ < 1 →
      0 < W.operatingOptimum θ ∧
      W.operatingOptimum θ < W.anchorBudget ∧
      0 < W.operatingWelfare θ (W.operatingOptimum θ) ∧
      ∀ a : ℝ, W.operatingWelfare θ a ≤ W.operatingWelfare θ (W.operatingOptimum θ)) ∧
    (∀ θ₁ θ₂ : ℝ, θ₁ < θ₂ → W.operatingOptimum θ₁ < W.operatingOptimum θ₂) ∧
    (∀ θ₀ θ : ℝ, θ ≠ θ₀ → 0 < W.anchorDriftGap θ₀ θ) ∧
    (∀ θ a₀ : ℝ,
      a₀ * (W.anchorBudget - a₀) < W.driftSensitivity * (a₀ - θ * W.anchorBudget) ^ 2 →
      W.operatingWelfare θ a₀ < 0) := by
  have hB : 0 < W.anchorBudget := W.anchorBudget_pos
  have hk : 0 < W.driftSensitivity := W.driftSensitivity_pos
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro θ a hgood
    exact good_region_strictly_interior hB hk.le hgood
  · intro θ hθ0 hθ1
    have hden : 0 < 2 * (1 + W.driftSensitivity) := by linarith
    have hopt_pos : 0 < W.operatingOptimum θ := by
      unfold operatingOptimum goodOptimum
      exact div_pos (mul_pos hB (by nlinarith)) hden
    have hopt_lt : W.operatingOptimum θ < W.anchorBudget := by
      unfold operatingOptimum goodOptimum
      rw [div_lt_iff₀ hden]
      have hlt : 1 + 2 * W.driftSensitivity * θ < 2 * (1 + W.driftSensitivity) := by nlinarith
      exact mul_lt_mul_of_pos_left hlt hB
    have hmax : ∀ a : ℝ, W.operatingWelfare θ a ≤ W.operatingWelfare θ (W.operatingOptimum θ) := by
      intro a
      have hdiff := multilevelWelfare_diff_from_optimum
        (B := W.anchorBudget) (k := W.driftSensitivity) (θ := θ) (a := a) (by linarith)
      have hnn : 0 ≤ (1 + W.driftSensitivity) * (a - W.operatingOptimum θ) ^ 2 :=
        mul_nonneg (by linarith) (sq_nonneg _)
      unfold operatingWelfare operatingOptimum at *
      linarith
    have hw_pos : 0 < W.operatingWelfare θ (W.operatingOptimum θ) := by
      have hθB : 0 < W.operatingWelfare θ (θ * W.anchorBudget) := by
        unfold operatingWelfare multilevelWelfare
        have hsq : (θ * W.anchorBudget - θ * W.anchorBudget) ^ 2 = 0 := by ring
        rw [hsq, mul_zero, sub_zero]
        have h1 : 0 < θ * W.anchorBudget := mul_pos hθ0 hB
        have h2 : 0 < W.anchorBudget - θ * W.anchorBudget := by nlinarith
        exact mul_pos h1 h2
      exact lt_of_lt_of_le hθB (hmax (θ * W.anchorBudget))
    exact ⟨hopt_pos, hopt_lt, hw_pos, hmax⟩
  · intro θ₁ θ₂ hlt
    unfold operatingOptimum goodOptimum
    have hden : 0 < 2 * (1 + W.driftSensitivity) := by linarith
    apply div_lt_div_of_pos_right _ hden
    have h1 : 1 + 2 * W.driftSensitivity * θ₁ < 1 + 2 * W.driftSensitivity * θ₂ := by nlinarith
    exact mul_lt_mul_of_pos_left h1 hB
  · intro θ₀ θ hne
    unfold anchorDriftGap
    rw [ruleDriftGap_eq (by linarith)]
    have hsub : θ - θ₀ ≠ 0 := sub_ne_zero.mpr hne
    have hnum : 0 < W.driftSensitivity ^ 2 * W.anchorBudget ^ 2 * (θ - θ₀) ^ 2 :=
      mul_pos (mul_pos (sq_pos_of_pos hk) (sq_pos_of_pos hB)) (sq_pos_of_ne_zero hsub)
    exact div_pos hnum (by linarith)
  · intro θ a₀ hmismatch
    exact fixed_rule_exits_good_region hmismatch

/-- **Schema (d) — Exact Escalation Characterization:**
hard escalation without override on case `c` is justified *if and only if* `c` is
simultaneously silent, catastrophic, low-dimensional, and irreversible (equivalently, its
profile equals `canonicalEscalation`). -/
theorem schema_d_escalation_iff (c : W.Case) :
    W.IsJustifiedEscalation c ↔
      ((W.caseProfile c).silent = true ∧
       (W.caseProfile c).catastrophic = true ∧
       (W.caseProfile c).lowDimensional = true ∧
       (W.caseProfile c).irreversible = true) :=
  Iff.rfl

/-- **Schema (d') — Justified Escalations Are Small (1/16 of the Profile Lattice):**
exactly 1 of the 16 binary profiles satisfies the escalation contract, and on any finite case
domain containing at least one non-escalation case, justified escalations form a strict subset. -/
theorem schema_d_escalation_is_rare :
    (Finset.univ.filter fun p : EscalationProfile => EscalationContract p).card = 1 ∧
      Fintype.card EscalationProfile = 16 ∧
      (∀ [Fintype W.Case],
        (∃ c : W.Case,
          (W.caseProfile c).silent = false ∨
          (W.caseProfile c).catastrophic = false ∨
          (W.caseProfile c).lowDimensional = false ∨
          (W.caseProfile c).irreversible = false) →
        (Finset.univ.filter fun c : W.Case => W.IsJustifiedEscalation c).card <
          Fintype.card W.Case) := by
  refine ⟨justified_escalation_card_eq_one, escalation_profile_card_eq_sixteen, ?_⟩
  intro _ hfail
  exact justified_hard_stops_strict_subset W.caseProfile hfail

/-- **Schema (d'') — Ex-Post Accountability Is Worthless Under Quantitative Escalation:**
re-exported through the unified bridge interface so every domain inherits the exact
hard-stop dominance result. -/
theorem schema_d_exPost_worthless (h : HarmAccounting) (hesc : QuantitativeEscalation h) :
    exPostDeterrence h = 0 ∧
      uncompensatedHarm h = h.harm ∧
      h.restitutionCap < uncompensatedHarm h ∧
      h.hardStopBlockCost < uncompensatedHarm h :=
  exPost_worthless_under_escalation h hesc

/-! ## Bundled Unified Schema Theorem -/

/-- **Master Schema Theorem:** every `W : WholeWithReadouts` simultaneously satisfies all four
parts of the unified schema `(a)` cuts vs whole, `(b)` strict readout blind-spot & welfare
collapse without override, `(c)` interior moving good/safe/true region, and `(d)` exact
four-condition escalation characterization. -/
theorem satisfies_unified_schema :
    -- (a) Readouts do not determine the whole
    (¬ ∃ f : (W.ReadoutIdx → W.ReadoutVal) → W.WholeVal,
        ∀ s : W.State, f (W.profile s) = W.wholeEval s) ∧
    -- (b) Strict readout without override loses unseen distinctions and collapses at a = 0
    ((∀ strictPolicy : (W.ReadoutIdx → W.ReadoutVal) → W.Outcome,
        ∃ x y : W.State,
          x ≠ y ∧
          strictPolicy (W.profile x) = strictPolicy (W.profile y) ∧
          (strictPolicy (W.profile x) ≠ W.judge x ∨ strictPolicy (W.profile y) ≠ W.judge y)) ∧
      (∀ θ : ℝ, 0 < θ → θ < 1 → W.operatingWelfare θ 0 < 0)) ∧
    -- (c) Good/safe/true region is strictly interior and moves with condition θ
    ((∀ θ a : ℝ, 0 < W.operatingWelfare θ a → 0 < a ∧ a < W.anchorBudget) ∧
      (∀ θ₁ θ₂ : ℝ, θ₁ < θ₂ → W.operatingOptimum θ₁ < W.operatingOptimum θ₂) ∧
      (∀ θ₀ θ : ℝ, θ ≠ θ₀ → 0 < W.anchorDriftGap θ₀ θ)) ∧
    -- (d) Escalation is justified iff silent ∧ catastrophic ∧ low-dimensional ∧ irreversible
    ((∀ c : W.Case, W.IsJustifiedEscalation c ↔
        ((W.caseProfile c).silent = true ∧
         (W.caseProfile c).catastrophic = true ∧
         (W.caseProfile c).lowDimensional = true ∧
         (W.caseProfile c).irreversible = true)) ∧
      (Finset.univ.filter fun p : EscalationProfile => EscalationContract p).card = 1) := by
  have hc := W.schema_c_good_region_interior_and_moves
  refine ⟨W.schema_a_readouts_do_not_determine_whole,
    ⟨fun sp => W.schema_b_strict_readout_loses_unseen sp,
     fun θ h0 h1 => (W.schema_b_strict_readout_collapses_welfare h0 h1).2.1⟩,
    ⟨hc.1, hc.2.2.1, hc.2.2.2.1⟩,
    ⟨fun c => W.schema_d_escalation_iff c, justified_escalation_card_eq_one⟩⟩

end WholeWithReadouts

end

end FortyTwo.Bridge
