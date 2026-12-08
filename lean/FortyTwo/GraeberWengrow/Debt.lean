/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import FortyTwo.Primitives
import FortyTwo.DebtOverride
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Debt: Record Logics, Scalar Quantification, and Coercive Enforcement

Our formalisation of structural patterns discussed in David Graeber, *Debt: The First 5,000
Years* (Melville House, 2011). Ethnographic and historical cases in *Debt* are cited points of
reference, never empirical tests of the mathematics.

## Verified Conceptual Sources (Graeber 2011)

The book states these ideas qualitatively in prose; the mathematical structures below are our
formal models of them, not theorems stated in the book:

* **Three moral principles** (Ch. 5, pp. 94–95): *"there are three main moral principles on
  which economic relations can be founded, all of which occur in any human society, and which
  I will call communism, hierarchy, and exchange."*
* **Baseline communism** (Ch. 5, pp. 98–99): *"from each according to their abilities, to each
  according to their needs"* — no accounts kept, open-ended interdependence.
* **Exchange** (Ch. 5, p. 106): *"when gift is met with counter-gift or money changes hands
  and there is no further debt or obligation—each party is free to walk away."*
* **Hierarchy** (Ch. 5, pp. 109–112): *"In practice, hierarchy tends to work by a logic of
  precedent."* Repeated gifts to a superior harden into custom rather than cancelling.
* **Debt = quantified obligation + violence** (Ch. 1, pp. 13–14, 21): a creditor has the
  means to specify numerically how much is owed, backed by violence or the threat of violence
  turning human relations into mathematics.

## Declarations and Epistemic Roles

* **Record-logic definitions & illustrations**:
  * `communismStep`, `communismFold` (`DEFINITION`): modelling "no accounts" as `Unit` makes
    record invariance immediate by definition, so we record it as a definition rather than a
    theorem.
  * `ExchangeLedger`, `ExchangeLedger.exchange_closure_exists`,
    `ExchangeLedger.exchange_total_closure_exists`,
    `ExchangeLedger.exchange_memoryless_at_closure` (`DEFINITION` / `ILLUSTRATION`): skew-symmetric
    `ℤ`-valued accounts illustrating exact cancellation.
  * `HierarchyLedger`, `HierarchyLedger.addPrecedent`, `HierarchyLedger.IsCustomary`,
    `HierarchyLedger.hierarchy_precedent_monotone` (`DEFINITION` / `ILLUSTRATION`): monotone
    precedent counter illustrating non-cancelling custom accumulation.
* **Proved theorems**:
  * `exchange_and_hierarchy_record_logics_incompatible` (`PROVED`): no record algebra
    `(R, op, zero)` with a nonnegative weight can simultaneously satisfy universal
    right-cancellation and weight-monotonicity whenever a nonzero-weight element exists.
  * `quantification_merges_distinct_obligations` (`PROVED`): in our linear-functional model
    `quantifyDebt` over `d ≥ 2` obligation dimensions, every scalar pricing vector merges two
    distinct obligations.
  * `compounding_never_clears_positive_debt` (`PROVED`): in our multiplicative compounding
    model `compoundStep` with `r ≥ 0`, no finite iteration clears a strictly positive principal.
* **Named-premise coercive-debt model**:
  * `CoerciveDebtGame` (`NAMED PREMISE` / `DEFINITION`): two-stage sequential payoff model
    (debtor chooses `repay` vs `default`; on `default`, creditor chooses `enforce` vs
    `walkAway`).
  * `CoerciveDebtGame.debt_enforcement_is_negative_sum`,
    `CoerciveDebtGame.coercive_debt_spe_repayment`,
    `CoerciveDebtGame.without_coercion_debtor_prefers_default` (`CONDITIONAL` on
    `CoerciveDebtGame`): subgame-perfect equilibrium characterisation of repayment vs default
    and negative-sum enforcement.
-/

namespace FortyTwo.GraeberWengrow.Debt

noncomputable section

open Finset BigOperators
open FortyTwo.Primitives
open FortyTwo.DebtOverride

/-! ## Section 1: The Three Moral Principles as Three Record Structures -/

/-- A directed material or service transfer from `giver` to `receiver` with magnitude `amount`. -/
structure TransferEvent (α : Type*) where
  giver : α
  receiver : α
  amount : ℕ
  deriving DecidableEq, Repr

/-! ### 1A. Baseline Communism (Definition: No Accounting) -/

/-- **DEFINITION:** Baseline communism record code keeps no ledger (`Record = Unit`).
Because the record type is `Unit`, record invariance across arbitrary transfer histories is
immediate by definition rather than a derived theorem. -/
def communismStep {α : Type*} (_state : Unit) (_ev : TransferEvent α) : Unit :=
  ()

/-- **DEFINITION:** Folding any history of transfers under baseline communism into `Unit`. -/
def communismFold {α : Type*} (hist : List (TransferEvent α)) : Unit :=
  hist.foldl communismStep ()

/-! ### 1B. Exchange (Balanced Accounts That Cancel to Closure) -/

/-- **DEFINITION:** An exchange ledger over agents `α`: skew-symmetric net balances in `ℤ`
where `bal a b` is the net amount `a` is owed by `b` (and `bal b a = - bal a b`). -/
structure ExchangeLedger (α : Type*) where
  bal : α → α → ℤ
  skew : ∀ a b, bal a b = -bal b a
  diag_zero : ∀ a, bal a a = 0

namespace ExchangeLedger

variable {α : Type*}

/-- The zero ledger: no open balance between any pair of agents (walk-away state). -/
def zero : ExchangeLedger α where
  bal := fun _ _ => 0
  skew := fun _ _ => by simp
  diag_zero := fun _ => rfl

/-- Pointwise addition of two exchange ledgers. -/
def add (L₁ L₂ : ExchangeLedger α) : ExchangeLedger α where
  bal := fun a b => L₁.bal a b + L₂.bal a b
  skew := fun a b => by
    rw [L₁.skew a b, L₂.skew a b]
    ring
  diag_zero := fun a => by
    rw [L₁.diag_zero a, L₂.diag_zero a]
    ring

/-- Pointwise negation of an exchange ledger (exact counter-ledger). -/
def neg (L : ExchangeLedger α) : ExchangeLedger α where
  bal := fun a b => -L.bal a b
  skew := fun a b => by
    rw [L.skew a b]
  diag_zero := fun a => by
    rw [L.diag_zero a]
    ring

/-- Record a single directed exchange transfer of integer value `amt` from `a` to `b`
(for `a ≠ b`, increases `bal a b` by `amt` and decreases `bal b a` by `amt`). -/
def transfer [DecidableEq α] (L : ExchangeLedger α) (a b : α) (amt : ℤ) : ExchangeLedger α where
  bal := fun x y =>
    if a = b then L.bal x y
    else if x = a ∧ y = b then L.bal x y + amt
    else if x = b ∧ y = a then L.bal x y - amt
    else L.bal x y
  skew := fun x y => by
    by_cases hab : a = b
    · simp [hab, L.skew x y]
    · by_cases hxy : x = a ∧ y = b
      · rcases hxy with ⟨hx, hy⟩
        rw [hx, hy]
        have hba : b ≠ a := Ne.symm hab
        simp only [hab, hba, eq_self, ↓reduceIte, and_self]
        rw [L.skew a b]
        ring
      · by_cases hyx : x = b ∧ y = a
        · rcases hyx with ⟨hx, hy⟩
          rw [hx, hy]
          have hba : b ≠ a := Ne.symm hab
          simp only [hab, hba, eq_self, ↓reduceIte, and_self]
          rw [L.skew b a]
          ring
        · have hyx' : ¬ (y = a ∧ x = b) := fun h => hyx ⟨h.2, h.1⟩
          have hxy' : ¬ (y = b ∧ x = a) := fun h => hxy ⟨h.2, h.1⟩
          simp only [hab, ↓reduceIte, hxy, hyx, hyx', hxy']
          exact L.skew x y
  diag_zero := fun x => by
    by_cases hab : a = b
    · simp [hab, L.diag_zero x]
    · have h1 : ¬ (x = a ∧ x = b) := fun h => hab (h.1.symm.trans h.2)
      have h2 : ¬ (x = b ∧ x = a) := fun h => hab (h.2.symm.trans h.1)
      simp [hab, h1, h2, L.diag_zero x]

/-- **ILLUSTRATION (pairwise cancellation in `ExchangeLedger`):**
for any two distinct agents `a ≠ b` and any open balance `L.bal a b`, the counter-transfer
`δ = -L.bal a b` cancels the balance between `a` and `b` to `0` on both sides. -/
theorem exchange_closure_exists [DecidableEq α] (L : ExchangeLedger α) {a b : α} (hab : a ≠ b) :
    ∃ δ : ℤ, (L.transfer a b δ).bal a b = 0 ∧ (L.transfer a b δ).bal b a = 0 := by
  refine ⟨-L.bal a b, ?_, ?_⟩
  · simp [transfer, hab]
  · have hba : b ≠ a := Ne.symm hab
    simp only [transfer, hab, hba, eq_self, ↓reduceIte, and_self]
    rw [L.skew b a]
    ring

/-- **ILLUSTRATION (global cancellation in `ExchangeLedger`):**
every exchange ledger has an additive inverse `L.neg` cancelling every pair back to `zero`,
instantiating the universal-cancellation axiom in
`exchange_and_hierarchy_record_logics_incompatible`. -/
theorem exchange_total_closure_exists (L : ExchangeLedger α) :
    ∃ C : ExchangeLedger α, ∀ a b, (L.add C).bal a b = (ExchangeLedger.zero : ExchangeLedger α).bal a b := by
  refine ⟨L.neg, fun a b => ?_⟩
  simp [add, neg, zero]

/-- **ILLUSTRATION (memorylessness at closure in `ExchangeLedger`):**
a transfer `amt` followed by `-amt` restores every ledger entry to its pre-interaction value. -/
theorem exchange_memoryless_at_closure [DecidableEq α] (L : ExchangeLedger α)
    (a b : α) (amt : ℤ) (x y : α) :
    ((L.transfer a b amt).transfer a b (-amt)).bal x y = L.bal x y := by
  by_cases hab : a = b
  · simp [transfer, hab]
  · by_cases h1 : x = a ∧ y = b
    · rcases h1 with ⟨rfl, rfl⟩
      simp [transfer, hab]
    · by_cases h2 : x = b ∧ y = a
      · rcases h2 with ⟨hx, hy⟩
        rw [hx, hy]
        have hba : b ≠ a := Ne.symm hab
        simp only [transfer, hab, hba, eq_self, ↓reduceIte, and_self]
        ring
      · simp [transfer, hab, h1, h2]

end ExchangeLedger

/-! ### 1C. Hierarchy (Definition: Precedent Records That Do Not Cancel) -/

/-- **DEFINITION:** Our formal model of a hierarchy record structure over agents `α`:
* a status ranking `rank : α → ℕ`, and
* a cumulative precedent counter `precedents a b : ℕ` recording how many times an act from
  `a` to `b` has been entered as precedent. -/
structure HierarchyLedger (α : Type*) where
  rank : α → ℕ
  precedents : α → α → ℕ

namespace HierarchyLedger

variable {α : Type*}

/-- **DEFINITION:** Recording a hierarchical act from `a` to `b` increments `precedents a b`
by `1` while keeping `rank` fixed. Because `rank` is copied unchanged and `precedents` only
increments by `1`, status invariance and non-cancellation are built into this definition
rather than derived from independent dynamics. -/
def addPrecedent [DecidableEq α] (H : HierarchyLedger α) (a b : α) : HierarchyLedger α where
  rank := H.rank
  precedents := fun x y => if x = a ∧ y = b then H.precedents x y + 1 else H.precedents x y

/-- **DEFINITION:** An obligation from `a` to `b` has reached custom threshold `k`
(formal restatement of Graeber 2011, p. 110 on repeated acts becoming custom). -/
def IsCustomary (H : HierarchyLedger α) (k : ℕ) (a b : α) : Prop :=
  k ≤ H.precedents a b

/-- **ILLUSTRATION:** `addPrecedent` satisfies the weight-monotonicity axiom used in
`exchange_and_hierarchy_record_logics_incompatible`. -/
theorem hierarchy_precedent_monotone [DecidableEq α] (H : HierarchyLedger α)
    (a b x y : α) :
    H.precedents x y ≤ (H.addPrecedent a b).precedents x y := by
  dsimp [addPrecedent]
  split_ifs <;> omega

end HierarchyLedger

/-! ### 1D. Structural Incompatibility of Cancellation and Monotone Weight -/

/-- **PROVED (Algebraic incompatibility of cancellation and monotone weight):**
No record algebra `(R, op, zero)` equipped with a nonnegative weight `weight : R → ℕ` can
simultaneously satisfy:
1. universal right-cancellation (`∀ r, ∃ δ, op r δ = zero`) with `weight zero = 0`, and
2. weight monotonicity (`∀ r δ, weight r ≤ weight (op r δ)`)
whenever a nontrivial positive-weight record exists (`∃ r, 0 < weight r`).

This is our formalisation of the structural incompatibility between exchange cancellation
and monotone precedent accumulation (Graeber 2011, Ch. 5, pp. 106–112). -/
theorem exchange_and_hierarchy_record_logics_incompatible {R : Type*}
    (op : R → R → R) (zero : R) (weight : R → ℕ)
    (hzero : weight zero = 0)
    (hcancel : ∀ r : R, ∃ δ : R, op r δ = zero)
    (hmono : ∀ r δ : R, weight r ≤ weight (op r δ)) :
    ¬ ∃ r : R, 0 < weight r := by
  rintro ⟨r, hr⟩
  obtain ⟨δ, hδ⟩ := hcancel r
  have hle := hmono r δ
  rw [hδ, hzero] at hle
  omega

/-! ## Section 2: Scalar Quantification and Coercive Debt Enforcement -/

/-- **DEFINITION:** Our vector-space model of a `d`-dimensional open-ended obligation between
two parties. -/
abbrev OpenObligation (d : ℕ) := Fin d → ℝ

/-- **DEFINITION:** Linear scalar quantification of an open-ended obligation by a pricing
functional `price : Fin d → ℝ`. -/
def quantifyDebt {d : ℕ} (price : Fin d → ℝ) (x : OpenObligation d) : ℝ :=
  ∑ k : Fin d, price k * x k

/-- **PROVED (Lossiness of linear scalar quantification):**
for any dimension `d ≥ 2` and any pricing functional `price : Fin d → ℝ`, there exist two
distinct obligations `x ≠ y : OpenObligation d` assigned the exact same numerical debt.
This is our formalisation of the lossiness of converting multidimensional social obligations
into a single number (cf. Graeber 2011, Ch. 1, pp. 13–14). -/
theorem quantification_merges_distinct_obligations {d : ℕ} (hd : 2 ≤ d)
    (price : Fin d → ℝ) :
    ∃ x y : OpenObligation d, x ≠ y ∧ quantifyDebt price x = quantifyDebt price y := by
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  have hne : i0 ≠ i1 := by
    intro h
    have : (0 : ℕ) = 1 := congrArg Fin.val h
    omega
  let x : OpenObligation d := fun _ => 0
  by_cases hp0 : price i0 = 0
  · let y : OpenObligation d := fun k => if k = i0 then 1 else 0
    refine ⟨x, y, ?_, ?_⟩
    · intro hxy
      have h0 := congrFun hxy i0
      simp [x, y] at h0
    · unfold quantifyDebt
      have hx : ∑ k : Fin d, price k * x k = 0 := by simp [x]
      have hy : ∑ k : Fin d, price k * y k = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hk : k = i0
        · subst hk; simp [y, hp0]
        · simp [y, hk]
      rw [hx, hy]
  · let y : OpenObligation d := fun k =>
      if k = i0 then price i1 else if k = i1 then -price i0 else 0
    refine ⟨x, y, ?_, ?_⟩
    · intro hxy
      have h1 := congrFun hxy i1
      simp [x, y, hne.symm] at h1
      exact hp0 (by linarith)
    · unfold quantifyDebt
      have hx : ∑ k : Fin d, price k * x k = 0 := by simp [x]
      have hy : ∑ k : Fin d, price k * y k =
          price i0 * price i1 + price i1 * (-price i0) := by
        have hsplit : ∀ k : Fin d, price k * y k =
            (if k = i0 then price i0 * price i1 else 0) +
              (if k = i1 then price i1 * (-price i0) else 0) := by
          intro k
          by_cases hk0 : k = i0
          · subst hk0; simp [y, hne]
          · by_cases hk1 : k = i1
            · subst hk1; simp [y, hk0]
            · simp [y, hk0, hk1]
        simp_rw [hsplit]
        rw [Finset.sum_add_distrib]
        simp
      rw [hx, hy]
      ring

/-- **NAMED PREMISE (`CoerciveDebtGame`):** Our two-stage sequential game modelling Graeber's
qualitative discussion of violence-backed debt enforcement (Ch. 1, pp. 13–14, 21):
* Stage 1: Debtor chooses `repay` or `default`.
* Stage 2 (if `default`): Creditor chooses `enforce` or `walkAway` (yielding `(0, 0)`).

Parameters:
* `claim`: numerical debt demanded by the creditor,
* `recovery`: value seized by the creditor if force is executed,
* `enforceCost`: resource cost of coercion borne by the enforcer,
* `violenceHarm`: destruction/harm suffered by the debtor beyond seized recovery,
* `reputationBonus`: institutional credibility gain from carrying out the threat. -/
structure CoerciveDebtGame where
  claim : ℝ
  recovery : ℝ
  enforceCost : ℝ
  violenceHarm : ℝ
  reputationBonus : ℝ

namespace CoerciveDebtGame

/-- Debtor's Stage-1 action. -/
inductive DebtorMove : Type
  | repay
  | default
  deriving DecidableEq, Repr

/-- Creditor's Stage-2 response after `default`. -/
inductive CreditorResponse : Type
  | enforce
  | walkAway
  deriving DecidableEq, Repr

/-- Debtor's payoff given `(debtorMove, creditorResponse)`. -/
def debtorPayoff (g : CoerciveDebtGame) : DebtorMove → CreditorResponse → ℝ
  | .repay, _ => -g.claim
  | .default, .enforce => -(g.recovery + g.violenceHarm)
  | .default, .walkAway => 0

/-- Creditor's direct material payoff (excluding reputational externalities). -/
def creditorDirectPayoff (g : CoerciveDebtGame) : DebtorMove → CreditorResponse → ℝ
  | .repay, _ => g.claim
  | .default, .enforce => g.recovery - g.enforceCost
  | .default, .walkAway => 0

/-- Creditor's full strategic payoff (including reputational credibility value). -/
def creditorFullPayoff (g : CoerciveDebtGame) : DebtorMove → CreditorResponse → ℝ
  | .repay, _ => g.claim
  | .default, .enforce => g.recovery - g.enforceCost + g.reputationBonus
  | .default, .walkAway => 0

/-- Direct net social surplus change for a strategy profile (sum of debtor and direct creditor
payoffs; pure transfer `claim` or `recovery` cancels out). -/
def netSocialSurplus (g : CoerciveDebtGame) (d : DebtorMove) (c : CreditorResponse) : ℝ :=
  g.debtorPayoff d c + g.creditorDirectPayoff d c

/-- Subgame-perfect equilibrium condition for `(d, c)`:
1. In the Stage-2 subgame after `default`, `c` weakly dominates the alternative response for
   the creditor (`creditorFullPayoff .default c`).
2. Given `c`, `d` strictly or weakly maximises `debtorPayoff` at Stage 1. -/
def IsSPE (g : CoerciveDebtGame) (d : DebtorMove) (c : CreditorResponse) : Prop :=
  (∀ c' : CreditorResponse, g.creditorFullPayoff .default c' ≤ g.creditorFullPayoff .default c) ∧
    (∀ d' : DebtorMove, g.debtorPayoff d' c ≤ g.debtorPayoff d c)

/-- **CONDITIONAL (Executing debt enforcement is strictly negative-sum):**
under `CoerciveDebtGame`, the seized transfer `recovery` cancels out of `netSocialSurplus`,
so whenever `0 < enforceCost + violenceHarm`, executing coercion strictly destroys social
surplus relative to peaceful repayment (`netSocialSurplus .repay c = 0`). -/
theorem debt_enforcement_is_negative_sum (g : CoerciveDebtGame)
    (hpos : 0 < g.enforceCost + g.violenceHarm) (c : CreditorResponse) :
    g.netSocialSurplus .default .enforce < 0 ∧
      g.netSocialSurplus .default .enforce < g.netSocialSurplus .repay c := by
  unfold netSocialSurplus debtorPayoff creditorDirectPayoff
  constructor <;> linarith

/-- **CONDITIONAL (Unique SPE with repayment under a credible negative-sum threat):**
under `CoerciveDebtGame`, when `0 < recovery - enforceCost + reputationBonus` (creditor strictly
prefers enforcing on default), `claim < recovery + violenceHarm` (debtor strictly prefers repaying
to being enforced upon), and `0 < enforceCost + violenceHarm` (enforcement is negative-sum),
the unique subgame-perfect equilibrium is `(.repay, .enforce)` — peaceful repayment supported by
an off-path threat whose execution would strictly destroy net social surplus. -/
theorem coercive_debt_spe_repayment (g : CoerciveDebtGame)
    (hcred : 0 < g.recovery - g.enforceCost + g.reputationBonus)
    (hcompel : g.claim < g.recovery + g.violenceHarm)
    (hneg : 0 < g.enforceCost + g.violenceHarm) :
    (∀ d c, g.IsSPE d c ↔ d = .repay ∧ c = .enforce) ∧
      g.netSocialSurplus .default .enforce < g.netSocialSurplus .repay .enforce := by
  refine ⟨fun d c => ?_, (debt_enforcement_is_negative_sum g hneg .enforce).2⟩
  constructor
  · rintro ⟨hc, hd⟩
    have hc_en : c = .enforce := by
      cases c with
      | enforce => rfl
      | walkAway =>
        have h := hc .enforce
        simp [creditorFullPayoff] at h
        linarith
    subst hc_en
    have hd_rep : d = .repay := by
      cases d with
      | repay => rfl
      | default =>
        have h := hd .repay
        simp [debtorPayoff] at h
        linarith
    exact ⟨hd_rep, rfl⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨fun c' => ?_, fun d' => ?_⟩
    · cases c' with
      | enforce => exact le_rfl
      | walkAway =>
        simp only [creditorFullPayoff]
        linarith
    · cases d' with
      | repay => exact le_rfl
      | default =>
        simp only [debtorPayoff]
        linarith

/-- **CONDITIONAL (Without coercive recovery or harm, default is the unique SPE for a positive
claim):**
if `0 < claim` and enforcement imposes neither seizure nor harm (`recovery = 0`,
`violenceHarm = 0`), then for any Stage-2 creditor response `c`, `default` strictly dominates
`repay` for the debtor (note: this theorem concerns the payoff game `CoerciveDebtGame` and does
not invoke `quantifyDebt`). -/
theorem without_coercion_debtor_prefers_default (g : CoerciveDebtGame)
    (hclaim : 0 < g.claim) (hrec : g.recovery = 0) (hharm : g.violenceHarm = 0)
    (c : CreditorResponse) :
    g.debtorPayoff .repay c < g.debtorPayoff .default c := by
  cases c <;> simp [debtorPayoff, hrec, hharm] <;> linarith

end CoerciveDebtGame

/-! ## Section 3: Compounding Versus Clean-Slate Cancellation -/

/-- **DEFINITION:** Multiplicative compounding step for a debt `d` at interest rate `r`. -/
def compoundStep (r d : ℝ) : ℝ := (1 + r) * d

/-- **PROVED (Positive compounding never clears a positive debt):**
for any positive principal `d > 0`, nonnegative interest rate `r ≥ 0`, and any finite number
of compounding periods `n`, the compounded balance remains at least `d` and strictly positive.
(Our formalisation of positive-interest accumulation, paired with external reset in
`FortyTwo.DebtOverride.PeriodicDebtOverride`; Graeber Ch. 8 discusses historical *andurarum*
clean-slate cancellations qualitatively.) -/
theorem compounding_never_clears_positive_debt {r d : ℝ} (hr : 0 ≤ r) (hd : 0 < d) (n : ℕ) :
    d ≤ (compoundStep r)^[n] d ∧ 0 < (compoundStep r)^[n] d := by
  induction n with
  | zero => exact ⟨le_rfl, hd⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    unfold compoundStep
    have h1 : 1 ≤ 1 + r := by linarith
    have hge : (compoundStep r)^[k] d ≤ (1 + r) * (compoundStep r)^[k] d := by
      nlinarith [ih.2]
    exact ⟨le_trans ih.1 hge, lt_of_lt_of_le hd (le_trans ih.1 hge)⟩

/-! ## Epistemic Status Tags for Historical & Ethnographic Citations -/

/-- Identifying ethnographic/historical cases in Graeber (2011) — such as Tiv brass rods,
Mesopotamian *andurarum* decrees, or medieval tally sticks — with parameter points of
the structures above is an empirical/historical identification (`ClaimStatus.conjecture`),
not a theorem of pure mathematics. -/
def debtHistoricalIdentificationStatus : ClaimStatus := .conjecture

end

end FortyTwo.GraeberWengrow.Debt
