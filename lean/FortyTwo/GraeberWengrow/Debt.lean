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
# Debt: Three Moral Principles as Record Logics, Quantification, and Coercive Enforcement

Formalises the structural core of David Graeber, *Debt: The First 5,000 Years* (Melville House,
2011), as pure mathematics of social record structures. Ethnographic and historical cases in
*Debt* are cited points in this mathematical space, never empirical tests of the theorems.

## Verified Conceptual Sources (Graeber 2011)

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

## Main Proved Results

1. **Baseline Communism (`BaselineCommunismCode`)**:
   `communism_record_invariant`, `communism_all_histories_record_eq` — keeps a trivial `Unit`
   record; no imbalance between agents can be represented or tallied.
2. **Exchange (`ExchangeLedger`)**:
   `exchange_closure_exists`, `exchange_total_closure_exists`, `exchange_symmetric_zero`,
   `exchange_memoryless_at_closure` — skew-symmetric additive accounts where every balance
   admits an exact counter-transfer cancelling to `0`, restoring walk-away equivalence with
   non-interaction.
3. **Hierarchy (`HierarchyLedger`)**:
   `hierarchy_precedent_monotone`, `hierarchy_custom_ratchet`,
   `hierarchy_never_cancels_to_zero`, `hierarchy_status_invariant` — monotone precedent
   accumulation over asymmetric status ranks; repeated transfers harden into custom and never
   cancel back to zero or equality.
4. **Incompatibility of Exchange and Hierarchy Record Logics**:
   `exchange_and_hierarchy_record_logics_incompatible` — no single algebraic operation can
   simultaneously satisfy Exchange's universal cancellation and Hierarchy's monotone nonzero
   precedent ratchet.
5. **Quantified Debt and Negative-Sum Coercive Enforcement (`OpenObligation`, `CoerciveDebtGame`)**:
   `quantification_merges_distinct_obligations`, `debt_enforcement_is_negative_sum`,
   `credible_negative_sum_threat_compels_repayment`,
   `without_coercion_quantification_unenforceable`,
   `compounding_never_clears_positive_debt` — quantification projects many-dimensional
   obligations non-injectively onto a scalar; enforceable debt rests on a credible negative-sum
   threat; and positive compounding can never clear debt without an external reset override.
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

/-! ### 1A. Baseline Communism (No Accounting) -/

/-- Baseline communism record code: no ledger is maintained (`Record = Unit`). -/
def communismStep {α : Type*} (_state : Unit) (_ev : TransferEvent α) : Unit :=
  ()

/-- Folding any history of transfers under baseline communism. -/
def communismFold {α : Type*} (hist : List (TransferEvent α)) : Unit :=
  hist.foldl communismStep ()

/-- Every transfer leaves the baseline-communism record unchanged. -/
theorem communism_record_invariant {α : Type*} (s : Unit) (ev : TransferEvent α) :
    communismStep s ev = s := by
  cases s
  rfl

/-- Any two transfer histories (including empty vs heavily asymmetric giving) produce the
exact same baseline-communism record: imbalance is structurally unrepresentable. -/
theorem communism_all_histories_record_eq {α : Type*}
    (h₁ h₂ : List (TransferEvent α)) :
    communismFold h₁ = communismFold h₂ := by
  cases communismFold h₁
  cases communismFold h₂
  rfl

/-- No readout factoring through the baseline-communism record can distinguish any two
histories `h₁` and `h₂`. -/
theorem communism_cannot_represent_imbalance {α Val : Type*}
    (readout : Unit → Val) (h₁ h₂ : List (TransferEvent α)) :
    readout (communismFold h₁) = readout (communismFold h₂) := by
  rw [communism_all_histories_record_eq h₁ h₂]

/-! ### 1B. Exchange (Balanced Accounts That Cancel to Closure) -/

/-- An exchange ledger over agents `α`: skew-symmetric net balances in `ℤ` where `bal a b`
is the net amount `a` is owed by `b` (and `bal b a = - bal a b`). -/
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

/-- Symmetry of settled exchange: `a` is square with `b` iff `b` is square with `a`. -/
theorem exchange_symmetric_zero (L : ExchangeLedger α) (a b : α) :
    L.bal a b = 0 ↔ L.bal b a = 0 := by
  rw [L.skew a b]
  omega

/-- **Pairwise exchange cancellation (walk-away closure):**
for any two distinct agents `a ≠ b` and any open balance `L.bal a b`, there exists an exact
counter-transfer `δ` that cancels the balance between `a` and `b` to `0` on both sides. -/
theorem exchange_closure_exists [DecidableEq α] (L : ExchangeLedger α) {a b : α} (hab : a ≠ b) :
    ∃ δ : ℤ, (L.transfer a b δ).bal a b = 0 ∧ (L.transfer a b δ).bal b a = 0 := by
  refine ⟨-L.bal a b, ?_, ?_⟩
  · simp [transfer, hab]
  · have hba : b ≠ a := Ne.symm hab
    simp only [transfer, hab, hba, eq_self, ↓reduceIte, and_self]
    rw [L.skew b a]
    ring

/-- **Global exchange cancellation:** every exchange ledger admits an exact counter-ledger
cancelling every pair simultaneously back to `ExchangeLedger.zero`. -/
theorem exchange_total_closure_exists (L : ExchangeLedger α) :
    ∃ C : ExchangeLedger α, ∀ a b, (L.add C).bal a b = (ExchangeLedger.zero : ExchangeLedger α).bal a b := by
  refine ⟨L.neg, fun a b => ?_⟩
  simp [add, neg, zero]

/-- **Walk-away equivalence (memorylessness at closure):** once a transfer `amt` is met by
its exact counter-transfer `-amt`, the resulting ledger agrees entry-for-entry with the
pre-interaction ledger (and with `zero` when starting from `zero`). -/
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

/-! ### 1C. Hierarchy (Precedent Records That Fix Status and Never Cancel) -/

/-- A hierarchy record structure over agents `α`:
* a status ranking `rank : α → ℕ` (inducing an asymmetric superior/inferior relation), and
* a cumulative precedent counter `precedents a b : ℕ` recording how many times a transfer or
  act from `a` to `b` has established custom. -/
structure HierarchyLedger (α : Type*) where
  rank : α → ℕ
  precedents : α → α → ℕ

namespace HierarchyLedger

variable {α : Type*}

/-- In hierarchy, a transfer or gift from `a` to `b` adds a precedent to the web of custom
while leaving the underlying status ranking unchanged. -/
def addPrecedent [DecidableEq α] (H : HierarchyLedger α) (a b : α) : HierarchyLedger α where
  rank := H.rank
  precedents := fun x y => if x = a ∧ y = b then H.precedents x y + 1 else H.precedents x y

/-- Applying a finite sequence of hierarchical acts `(giver, receiver)`. -/
def applyActs [DecidableEq α] (H : HierarchyLedger α) (acts : List (α × α)) : HierarchyLedger α :=
  acts.foldl (fun acc p => acc.addPrecedent p.1 p.2) H

/-- An obligation from `a` to `b` has hardened into custom once repeated at least `k` times
(Graeber 2011, p. 110: *"repeated three or four times, may become a precedent and added to
the web of custom"*). -/
def IsCustomary (H : HierarchyLedger α) (k : ℕ) (a b : α) : Prop :=
  k ≤ H.precedents a b

/-- Every hierarchical act is monotone in precedent counts: precedents accumulate and never
cancel. -/
theorem hierarchy_precedent_monotone [DecidableEq α] (H : HierarchyLedger α)
    (a b x y : α) :
    H.precedents x y ≤ (H.addPrecedent a b).precedents x y := by
  dsimp [addPrecedent]
  split_ifs <;> omega

/-- Precedent monotonicity extends across any finite sequence of hierarchical acts. -/
theorem hierarchy_applyActs_monotone [DecidableEq α] (H : HierarchyLedger α)
    (acts : List (α × α)) (x y : α) :
    H.precedents x y ≤ (H.applyActs acts).precedents x y := by
  induction acts generalizing H with
  | nil => exact le_rfl
  | cons p ps ih =>
    exact le_trans (hierarchy_precedent_monotone H p.1 p.2 x y)
      (ih (H.addPrecedent p.1 p.2))

/-- **Custom ratchet:** once a duty from `a` to `b` has become customary (`IsCustomary H k a b`),
no finite sequence of subsequent hierarchical transfers can erase that custom. -/
theorem hierarchy_custom_ratchet [DecidableEq α] (H : HierarchyLedger α)
    {k : ℕ} {a b : α} (hcust : H.IsCustomary k a b) (acts : List (α × α)) :
    (H.applyActs acts).IsCustomary k a b :=
  le_trans hcust (hierarchy_applyActs_monotone H acts a b)

/-- **Hierarchy records never cancel to zero:** once a positive precedent exists (`0 < H.precedents a b`),
no finite sequence of hierarchical transfers can cancel it back to `0`. -/
theorem hierarchy_never_cancels_to_zero [DecidableEq α] (H : HierarchyLedger α)
    {a b : α} (hpos : 0 < H.precedents a b) :
    ¬ ∃ acts : List (α × α), (H.applyActs acts).precedents a b = 0 := by
  rintro ⟨acts, hzero⟩
  have hle := hierarchy_applyActs_monotone H acts a b
  omega

/-- **Status invariance under hierarchical transfers:** no sequence of hierarchical gifts or
tribute changes the strict rank asymmetry `H.rank inf < H.rank sup`. -/
theorem hierarchy_status_invariant [DecidableEq α] (H : HierarchyLedger α)
    (acts : List (α × α)) (x : α) :
    (H.applyActs acts).rank x = H.rank x := by
  induction acts generalizing H with
  | nil => rfl
  | cons p ps ih =>
    simpa [applyActs, addPrecedent] using ih (H.addPrecedent p.1 p.2)

/-- **Asymmetry of gifts in hierarchy:** a repeated gift from `inf` to `sup` strictly
increases the precedent binding `inf` to `sup` rather than reversing or clearing it. -/
theorem hierarchy_gift_reinforces_precedent [DecidableEq α] (H : HierarchyLedger α)
    (inf sup : α) :
    H.precedents inf sup < (H.addPrecedent inf sup).precedents inf sup := by
  simp [addPrecedent]

end HierarchyLedger

/-! ### 1D. Structural Incompatibility of Exchange and Hierarchy Record Logics -/

/-- **Structural separation of Exchange and Hierarchy:**
No record algebra `(R, op, zero)` can simultaneously satisfy:
1. Exchange's universal cancellation (`∀ r, ∃ δ, op r δ = zero`), and
2. Hierarchy's monotone precedent weight (`weight zero = 0` and `∀ r δ, weight r ≤ weight (op r δ)`)
whenever a nontrivial nonzero precedent record exists (`∃ r, 0 < weight r`). -/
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

/-! ## Section 2: Debt as Quantified Obligation Backed by Negative-Sum Violence -/

/-- An open-ended `d`-dimensional moral or social obligation between two parties
(incorporating context, care, timing, kin ties, and mutuality). -/
abbrev OpenObligation (d : ℕ) := Fin d → ℝ

/-- Converting an open-ended obligation into a single quantified numerical debt via a
scalar valuation vector `price : Fin d → ℝ`. -/
def quantifyDebt {d : ℕ} (price : Fin d → ℝ) (x : OpenObligation d) : ℝ :=
  ∑ k : Fin d, price k * x k

/-- **Quantification is a lossy cut (many-to-one projection):**
for any dimension `d ≥ 2` and any pricing functional `price : Fin d → ℝ`, there exist two
distinct open-ended obligations `x ≠ y` carrying the exact same numerical debt. -/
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

/-- A two-party coercive debt-enforcement game formalising Graeber's analysis of violence
backing quantified claims:
* `claim > 0`: numerical debt demanded by the creditor.
* `recovery ≥ 0`: value seized by the creditor if force is executed.
* `enforceCost ≥ 0`: resource cost of coercion borne by the enforcer.
* `violenceHarm ≥ 0`: destruction/harm suffered by the debtor beyond the seized recovery
  (seizure disruption, physical coercion, loss of liberty).
* `reputationBonus ≥ 0`: institutional or sovereign credibility gain from carrying out
  the threat so future claims remain enforceable. -/
structure CoerciveDebtGame where
  claim : ℝ
  recovery : ℝ
  enforceCost : ℝ
  violenceHarm : ℝ
  reputationBonus : ℝ

namespace CoerciveDebtGame

/-- Debtor's payoff upon repaying the quantified claim. -/
def debtorRepayPayoff (g : CoerciveDebtGame) : ℝ := -g.claim

/-- Creditor's payoff when the debtor repays peacefully. -/
def creditorRepayPayoff (g : CoerciveDebtGame) : ℝ := g.claim

/-- Debtor's payoff when refusing repayment and suffering coercive enforcement. -/
def debtorEnforcedPayoff (g : CoerciveDebtGame) : ℝ := -(g.recovery + g.violenceHarm)

/-- Creditor's payoff upon executing coercive enforcement (excluding reputational externalities). -/
def creditorEnforceDirectPayoff (g : CoerciveDebtGame) : ℝ := g.recovery - g.enforceCost

/-- Creditor's full strategic payoff upon executing enforcement (including credibility value). -/
def creditorEnforceFullPayoff (g : CoerciveDebtGame) : ℝ :=
  g.recovery - g.enforceCost + g.reputationBonus

/-- Direct net social surplus change from peaceful repayment (`0`, pure transfer). -/
def repayNetSocial (g : CoerciveDebtGame) : ℝ :=
  g.debtorRepayPayoff + g.creditorRepayPayoff

/-- Direct net social surplus change when coercive enforcement is executed. -/
def enforceNetSocial (g : CoerciveDebtGame) : ℝ :=
  g.debtorEnforcedPayoff + g.creditorEnforceDirectPayoff

/-- Legitimacy / enforceability as a credible threat: the enforcer prefers executing
enforcement over walking away with `0` if the debtor defaults. -/
def ThreatCredible (g : CoerciveDebtGame) : Prop :=
  0 < g.creditorEnforceFullPayoff

/-- **Executing debt violence is strictly negative-sum:**
whenever enforcement costs or violence harm are positive (both nonnegative, sum positive),
carrying out the threat destroys net social value (`enforceNetSocial < 0 = repayNetSocial`). -/
theorem debt_enforcement_is_negative_sum (g : CoerciveDebtGame)
    (hpos : 0 < g.enforceCost + g.violenceHarm) :
    g.enforceNetSocial < 0 ∧ g.enforceNetSocial < g.repayNetSocial := by
  unfold enforceNetSocial repayNetSocial debtorEnforcedPayoff creditorEnforceDirectPayoff
    debtorRepayPayoff creditorRepayPayoff
  constructor <;> linarith

/-- **Credible negative-sum threat compels repayment off the equilibrium path:**
when the threat is credible and `claim < recovery + violenceHarm`, repayment strictly
dominates default for the debtor, and peaceful repayment yields strictly higher joint
surplus than executing coercion — yet coercion's off-path credibility is what enforces
the quantified claim. -/
theorem credible_negative_sum_threat_compels_repayment (g : CoerciveDebtGame)
    (hcred : g.ThreatCredible)
    (hcompel : g.claim < g.recovery + g.violenceHarm)
    (hneg : 0 < g.enforceCost + g.violenceHarm) :
    g.ThreatCredible ∧
      g.debtorEnforcedPayoff < g.debtorRepayPayoff ∧
      g.enforceNetSocial < g.repayNetSocial := by
  refine ⟨hcred, ?_, (debt_enforcement_is_negative_sum g hneg).2⟩
  unfold debtorEnforcedPayoff debtorRepayPayoff
  linarith

/-- **Quantification without coercion is unenforceable against an opportunistic stranger:**
if both coercive recovery and violence harm are zero (`recovery = 0`, `violenceHarm = 0`)
and `claim > 0`, default strictly dominates repayment for the debtor. -/
theorem without_coercion_quantification_unenforceable (g : CoerciveDebtGame)
    (hclaim : 0 < g.claim) (hrec : g.recovery = 0) (hharm : g.violenceHarm = 0) :
    g.debtorRepayPayoff < g.debtorEnforcedPayoff := by
  unfold debtorRepayPayoff debtorEnforcedPayoff
  rw [hrec, hharm]
  linarith

end CoerciveDebtGame

/-! ## Section 3: Compounding Versus Clean-Slate Cancellation -/

/-- Compounding step for a quantified debt `d` at nonnegative interest rate `r ≥ 0`. -/
def compoundStep (r d : ℝ) : ℝ := (1 + r) * d

/-- **Compounding never clears a positive debt:**
for any positive principal `d > 0`, nonnegative interest rate `r ≥ 0`, and any finite number
of compounding periods `n`, the compounded debt remains strictly positive (`≥ d > 0`).
Hence clean-slate cancellation (`FortyTwo.DebtOverride.PeriodicDebtOverride`, resetting
debt to `0`) cannot be generated internally by compounding; it is an external re-partition. -/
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
