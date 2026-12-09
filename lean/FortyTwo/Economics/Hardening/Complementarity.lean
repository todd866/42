/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import FortyTwo.Economics.BankRuns
import FortyTwo.Economics.Hardening.Saturation
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hardening Complementarity and Loss of Cooperation

`n ≥ 2` persons (note holders and depositors — never banks or states) each choose between
`credit` (trusting the high-dimensional credit channel) and `specie` (hardening defences by
demanding immediate settlement in the simple, one-dimensional specie channel).

Each person's payoff from `credit` falls with the fraction `x` of other persons who harden,
through reserve drain and counterparty risk: `uC - d * x` with `d > 0`, while hardening pays
`uS`.

## Reuse and spine

* Imports `FortyTwo.Economics.BankRuns` (Diamond–Dybvig 1983) and proves the exact tipping
  fraction, strategic complementarity (strictly falling date-2 payoff in early withdrawals), and
  negative-sum total consumption loss of a bank run relative to the no-run equilibrium.
* Imports and reuses `FortyTwo.Economics.Hardening.Saturation` (transitive import into `whole`
  via `Anthro.PoliticalEconomy.ChannelSaturation`; this module does not apply theorems from
  `Unification.Landauer`) and links reserve-drain payoff erosion directly to
  `Saturation.minShortfall`.

## Main results

* `strategic_complements_strictMono`, `strategic_complements_profile`, `bestResponse_monotone`:
  choices are strategic complements (increasing differences in the number and fraction of other
  persons who harden).
* `allCredit_strictNash`, `allSpecie_strictNash`, `two_strict_equilibria`: both all-credit and
  all-specie are strict Nash equilibria whenever `uS < uC` and `uC - d < uS`.
* `allSpecie_pareto_dominated`, `allSpecie_negative_sum`,
  `any_hardener_strictly_pareto_dominated`, `allCredit_unique_welfare_maximizer`: all-specie is
  strictly Pareto-dominated by all-credit, so hardening is negative-sum with exact welfare loss
  `n * (uC - uS)`.
* `tippingFraction_mem_Ioo`, `specie_bestResponse_iff`, `specie_strictBestResponse_iff`,
  `credit_strictBestResponse_iff`: exact tipping fraction `(uC - uS) / d` above which hardening
  is the unique best response.
* `dd_late_strictAnti`, `dd_tipping_iff`, `dd_two_equilibria_and_negative_sum`: direct extension
  of `FortyTwo.Economics.BankRuns.Bank` (cf. Diamond and Dybvig 1983).
* `reserveDrain_payoff_strictAnti_above_reserve`: saturation-shortfall reserve drain link using
  `Saturation.minShortfall`.
-/

namespace FortyTwo.Economics.Hardening.Complementarity

noncomputable section

open Finset BigOperators
open FortyTwo.Economics.BankRuns
open FortyTwo.Economics.Hardening.Saturation

/-! ### 1. The `n`-person hardening game -/

/-- DEFINITION. Action chosen by a person (note holder or depositor): remain in the complex
credit channel (`credit`) or harden defences by demanding settlement in specie (`specie`). -/
inductive Action where
  | credit : Action
  | specie : Action
  deriving DecidableEq, Repr

/-- DEFINITION. Parameters of the `n`-person symmetric hardening game.
* `n ≥ 2`: number of persons (note holders / depositors).
* `uC`: baseline payoff from `credit` when no other person hardens.
* `uS`: payoff from hardening to `specie`.
* `d > 0`: reserve-drain and counterparty-risk loss on `credit` per unit fraction of other
  persons who harden. -/
structure HardeningGame where
  n : ℕ
  hn : 2 ≤ n
  uC : ℝ
  uS : ℝ
  d : ℝ
  hd : 0 < d

namespace HardeningGame

variable (G : HardeningGame)

/-- DEFINITION. Number of persons other than `i` who choose `specie` under profile `s`. -/
def otherHardeners (s : Fin G.n → Action) (i : Fin G.n) : ℕ :=
  ((Finset.univ.erase i).filter fun j => s j = .specie).card

/-- DEFINITION. Fraction of other persons (`n - 1` of them) who harden under profile `s`. -/
def otherHardenFrac (s : Fin G.n → Action) (i : Fin G.n) : ℝ :=
  (G.otherHardeners s i : ℝ) / ((G.n - 1 : ℕ) : ℝ)

/-- DEFINITION. Payoff to a person choosing action `a` when fraction `x` of others harden. -/
def actionPayoff (a : Action) (x : ℝ) : ℝ :=
  match a with
  | .credit => G.uC - G.d * x
  | .specie => G.uS

/-- DEFINITION. Payoff to person `i` under action profile `s`. -/
def personPayoff (s : Fin G.n → Action) (i : Fin G.n) : ℝ :=
  G.actionPayoff (s i) (G.otherHardenFrac s i)

/-- DEFINITION. Total welfare summed across all `n` persons. -/
def totalPayoff (s : Fin G.n → Action) : ℝ :=
  ∑ i : Fin G.n, G.personPayoff s i

/-- DEFINITION. The marginal gain to hardening over remaining in credit at fraction `x`:
`actionPayoff .specie x - actionPayoff .credit x`. -/
def hardeningGain (x : ℝ) : ℝ :=
  G.actionPayoff .specie x - G.actionPayoff .credit x

/-- DEFINITION. Exact tipping fraction `(uC - uS) / d`. -/
def tippingFraction : ℝ := (G.uC - G.uS) / G.d

/-- DEFINITION. Profile in which every person trusts the credit channel. -/
def allCredit : Fin G.n → Action := fun _ => .credit

/-- DEFINITION. Profile in which every person hardens to specie. -/
def allSpecie : Fin G.n → Action := fun _ => .specie

/-- DEFINITION. Pure-strategy Nash equilibrium: no person can strictly gain by unilaterally
switching action. -/
def IsNashEq (s : Fin G.n → Action) : Prop :=
  ∀ i : Fin G.n, ∀ a : Action, G.personPayoff (Function.update s i a) i ≤ G.personPayoff s i

/-- DEFINITION. Strict pure-strategy Nash equilibrium: every unilateral deviation strictly
lowers the deviating person's payoff. -/
def IsStrictNashEq (s : Fin G.n → Action) : Prop :=
  ∀ i : Fin G.n, ∀ a : Action, a ≠ s i →
    G.personPayoff (Function.update s i a) i < G.personPayoff s i

/-! ### 2. Basic helpers -/

/-- PROVED (helper). `n - 1` is strictly positive as a real number. -/
lemma denom_pos : (0 : ℝ) < ((G.n - 1 : ℕ) : ℝ) := by
  have h : 0 < G.n - 1 := by have := G.hn; omega
  exact_mod_cast h

/-- PROVED (helper). Changing person `i`'s own action does not change `otherHardeners s i`. -/
lemma otherHardeners_update_self (s : Fin G.n → Action) (i : Fin G.n) (a : Action) :
    G.otherHardeners (Function.update s i a) i = G.otherHardeners s i := by
  unfold otherHardeners
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_erase]
  constructor <;> rintro ⟨⟨hne, hmem⟩, hact⟩
  · refine ⟨⟨hne, hmem⟩, ?_⟩
    rwa [Function.update_of_ne hne] at hact
  · refine ⟨⟨hne, hmem⟩, ?_⟩
    rwa [Function.update_of_ne hne]

/-- PROVED (helper). Changing person `i`'s own action does not change `otherHardenFrac s i`. -/
lemma otherHardenFrac_update_self (s : Fin G.n → Action) (i : Fin G.n) (a : Action) :
    G.otherHardenFrac (Function.update s i a) i = G.otherHardenFrac s i := by
  unfold otherHardenFrac
  rw [G.otherHardeners_update_self]

/-- PROVED (helper). Person `i`'s payoff upon unilaterally switching to `a`. -/
lemma personPayoff_update_self (s : Fin G.n → Action) (i : Fin G.n) (a : Action) :
    G.personPayoff (Function.update s i a) i = G.actionPayoff a (G.otherHardenFrac s i) := by
  unfold personPayoff
  rw [Function.update_self, G.otherHardenFrac_update_self]

/-- PROVED (helper). At `allCredit`, `otherHardeners` is `0` and `otherHardenFrac` is `0`. -/
lemma otherHardenFrac_allCredit (i : Fin G.n) :
    G.otherHardenFrac G.allCredit i = 0 := by
  have hc : G.otherHardeners G.allCredit i = 0 := by
    unfold otherHardeners allCredit
    simp
  unfold otherHardenFrac
  rw [hc]
  simp

/-- PROVED (helper). At `allSpecie`, `otherHardeners` is `n - 1` and `otherHardenFrac` is `1`. -/
lemma otherHardenFrac_allSpecie (i : Fin G.n) :
    G.otherHardenFrac G.allSpecie i = 1 := by
  have hc : G.otherHardeners G.allSpecie i = G.n - 1 := by
    unfold otherHardeners allSpecie
    simp [Finset.card_erase_of_mem]
  unfold otherHardenFrac
  rw [hc, div_self G.denom_pos.ne']

/-- PROVED (helper). `otherHardenFrac` lies in `[0, 1]`. -/
lemma otherHardenFrac_mem_Icc (s : Fin G.n → Action) (i : Fin G.n) :
    0 ≤ G.otherHardenFrac s i ∧ G.otherHardenFrac s i ≤ 1 := by
  have hden := G.denom_pos
  have hle : G.otherHardeners s i ≤ G.n - 1 := by
    unfold otherHardeners
    calc ((Finset.univ.erase i).filter fun j => s j = .specie).card
        ≤ (Finset.univ.erase i).card := Finset.card_filter_le _ _
      _ = G.n - 1 := by simp [Finset.card_erase_of_mem]
  unfold otherHardenFrac
  refine ⟨div_nonneg (Nat.cast_nonneg _) hden.le, (div_le_one hden).mpr ?_⟩
  exact_mod_cast hle

/-- PROVED (helper). Every strict Nash equilibrium is a Nash equilibrium. -/
lemma IsStrictNashEq.toNashEq {s : Fin G.n → Action} (h : G.IsStrictNashEq s) :
    G.IsNashEq s := by
  intro i a
  by_cases ha : a = s i
  · rw [ha, Function.update_eq_self]
  · exact (h i a ha).le

/-! ### 3. Strategic complementarity -/

/-- PROVED. Exact formula for the hardening gain: `uS - uC + d * x`. -/
theorem hardeningGain_eq (x : ℝ) :
    G.hardeningGain x = G.uS - G.uC + G.d * x := by
  unfold hardeningGain actionPayoff
  ring

/-- PROVED. Strategic complementarity (increasing differences): the marginal gain from
hardening to `specie` over `credit` strictly increases with the fraction `x` of other persons
who harden. -/
theorem strategic_complements_strictMono {x₁ x₂ : ℝ} (hx : x₁ < x₂) :
    G.hardeningGain x₁ < G.hardeningGain x₂ := by
  rw [G.hardeningGain_eq, G.hardeningGain_eq]
  nlinarith [G.hd]

/-- PROVED. Strategic complementarity on discrete profiles: raising the count of other persons
who harden increases (strictly if strictly more harden) person `i`'s incentive to choose `specie`
over `credit`. -/
theorem strategic_complements_profile {s₁ s₂ : Fin G.n → Action} {i : Fin G.n} :
    (G.otherHardeners s₁ i ≤ G.otherHardeners s₂ i →
      G.hardeningGain (G.otherHardenFrac s₁ i) ≤ G.hardeningGain (G.otherHardenFrac s₂ i)) ∧
    (G.otherHardeners s₁ i < G.otherHardeners s₂ i →
      G.hardeningGain (G.otherHardenFrac s₁ i) < G.hardeningGain (G.otherHardenFrac s₂ i)) := by
  have hden := G.denom_pos
  constructor
  · intro hle
    have hfrac : G.otherHardenFrac s₁ i ≤ G.otherHardenFrac s₂ i :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr hle) hden.le
    rw [G.hardeningGain_eq, G.hardeningGain_eq]
    nlinarith [G.hd]
  · intro hlt
    have hfrac : G.otherHardenFrac s₁ i < G.otherHardenFrac s₂ i :=
      div_lt_div_of_pos_right (Nat.cast_lt.mpr hlt) hden
    exact G.strategic_complements_strictMono hfrac

/-- PROVED. Monotonicity of best responses: if hardening is a weak best response for person `i`
at profile `s₁`, it remains a weak (and if strictly more others harden, strict) best response at
profile `s₂`. -/
theorem bestResponse_monotone {s₁ s₂ : Fin G.n → Action} {i : Fin G.n}
    (hbr : G.personPayoff (Function.update s₁ i .credit) i ≤
      G.personPayoff (Function.update s₁ i .specie) i) :
    (G.otherHardeners s₁ i ≤ G.otherHardeners s₂ i →
      G.personPayoff (Function.update s₂ i .credit) i ≤
        G.personPayoff (Function.update s₂ i .specie) i) ∧
    (G.otherHardeners s₁ i < G.otherHardeners s₂ i →
      G.personPayoff (Function.update s₂ i .credit) i <
        G.personPayoff (Function.update s₂ i .specie) i) := by
  rw [G.personPayoff_update_self, G.personPayoff_update_self] at hbr
  have hg1 : 0 ≤ G.hardeningGain (G.otherHardenFrac s₁ i) := sub_nonneg.mpr hbr
  constructor
  · intro hle
    rw [G.personPayoff_update_self, G.personPayoff_update_self]
    have hmono := (G.strategic_complements_profile (s₁ := s₁) (s₂ := s₂) (i := i)).1 hle
    unfold hardeningGain at hg1 hmono
    linarith
  · intro hlt
    rw [G.personPayoff_update_self, G.personPayoff_update_self]
    have hmono := (G.strategic_complements_profile (s₁ := s₁) (s₂ := s₂) (i := i)).2 hlt
    unfold hardeningGain at hg1 hmono
    linarith

/-! ### 4. Multiple equilibria: all-credit and all-specie -/

/-- PROVED. When `uS < uC`, `allCredit` is a strict Nash equilibrium. -/
theorem allCredit_strictNash (hC : G.uS < G.uC) :
    G.IsStrictNashEq G.allCredit := by
  intro i a ha
  cases a with
  | credit => exact absurd rfl ha
  | specie =>
    rw [G.personPayoff_update_self]
    unfold personPayoff
    rw [G.otherHardenFrac_allCredit]
    exact by simpa [allCredit, actionPayoff] using hC

/-- PROVED. When `uC - d < uS`, `allSpecie` is a strict Nash equilibrium. -/
theorem allSpecie_strictNash (hS : G.uC - G.d < G.uS) :
    G.IsStrictNashEq G.allSpecie := by
  intro i a ha
  cases a with
  | specie => exact absurd rfl ha
  | credit =>
    rw [G.personPayoff_update_self]
    unfold personPayoff
    rw [G.otherHardenFrac_allSpecie]
    simpa [allSpecie, actionPayoff] using hS

/-- PROVED. For stated parameters `uS < uC` and `uC - d < uS`, both `allCredit` and `allSpecie`
are strict Nash equilibria (hence Nash equilibria). -/
theorem two_strict_equilibria (hC : G.uS < G.uC) (hS : G.uC - G.d < G.uS) :
    G.IsStrictNashEq G.allCredit ∧ G.IsStrictNashEq G.allSpecie ∧
      G.IsNashEq G.allCredit ∧ G.IsNashEq G.allSpecie :=
  ⟨G.allCredit_strictNash hC, G.allSpecie_strictNash hS,
    (G.allCredit_strictNash hC).toNashEq, (G.allSpecie_strictNash hS).toNashEq⟩

/-! ### 5. Pareto dominance and negative-sum cooperation loss -/

/-- PROVED. Payoff of every person at `allCredit` is `uC` and at `allSpecie` is `uS`. -/
theorem equilibrium_personPayoffs (i : Fin G.n) :
    G.personPayoff G.allCredit i = G.uC ∧ G.personPayoff G.allSpecie i = G.uS := by
  constructor
  · unfold personPayoff
    rw [G.otherHardenFrac_allCredit]
    simp [allCredit, actionPayoff]
  · rfl

/-- PROVED. When `uS < uC`, `allSpecie` is strictly Pareto-dominated by `allCredit`: every
person receives strictly less under `allSpecie`. -/
theorem allSpecie_pareto_dominated (hC : G.uS < G.uC) :
    ∀ i : Fin G.n, G.personPayoff G.allSpecie i < G.personPayoff G.allCredit i := by
  intro i
  rw [(G.equilibrium_personPayoffs i).1, (G.equilibrium_personPayoffs i).2]
  exact hC

/-- PROVED. Total welfare at `allSpecie` is strictly negative-sum relative to `allCredit`,
with exact aggregate cooperation loss `n * (uC - uS) > 0`. -/
theorem allSpecie_negative_sum (hC : G.uS < G.uC) :
    G.totalPayoff G.allCredit - G.totalPayoff G.allSpecie = (G.n : ℝ) * (G.uC - G.uS) ∧
      G.totalPayoff G.allSpecie < G.totalPayoff G.allCredit := by
  have h1 : G.totalPayoff G.allCredit = (G.n : ℝ) * G.uC := by
    unfold totalPayoff
    simp [fun i => (G.equilibrium_personPayoffs i).1]
  have h2 : G.totalPayoff G.allSpecie = (G.n : ℝ) * G.uS := by
    unfold totalPayoff
    simp [fun i => (G.equilibrium_personPayoffs i).2]
  have hnPos : (0 : ℝ) < G.n := by
    have : 0 < G.n := by have := G.hn; omega
    exact_mod_cast this
  rw [h1, h2]
  exact ⟨by ring, by nlinarith⟩

/-- PROVED. Even a single hardener strictly harms every person relative to `allCredit`: if
`uS < uC` and some person `j` chooses `specie`, then every person `i` gets strictly less than
`uC = personPayoff allCredit i`. -/
theorem any_hardener_strictly_pareto_dominated (hC : G.uS < G.uC)
    {s : Fin G.n → Action} (hex : ∃ j : Fin G.n, s j = .specie) :
    ∀ i : Fin G.n, G.personPayoff s i < G.personPayoff G.allCredit i := by
  obtain ⟨j, hj⟩ := hex
  intro i
  rw [(G.equilibrium_personPayoffs i).1]
  cases hsi : s i with
  | specie =>
    unfold personPayoff
    rw [hsi]
    exact hC
  | credit =>
    have hne : j ≠ i := by
      intro heq
      subst heq
      rw [hsi] at hj
      exact Action.noConfusion hj
    have hmem : j ∈ (Finset.univ.erase i).filter (fun k => s k = .specie) := by
      simp [hne, hj]
    have hcard : 0 < G.otherHardeners s i := Finset.card_pos.mpr ⟨j, hmem⟩
    have hfrac : 0 < G.otherHardenFrac s i := div_pos (Nat.cast_pos.mpr hcard) G.denom_pos
    unfold personPayoff
    rw [hsi]
    unfold actionPayoff
    nlinarith [G.hd]

/-- PROVED. Under `uS < uC`, `allCredit` is the unique strict maximiser of total welfare across
all action profiles. -/
theorem allCredit_unique_welfare_maximizer (hC : G.uS < G.uC)
    {s : Fin G.n → Action} (hne : s ≠ G.allCredit) :
    G.totalPayoff s < G.totalPayoff G.allCredit := by
  have hex : ∃ j : Fin G.n, s j = .specie := by
    by_contra hall
    push Not at hall
    apply hne
    funext j
    cases h : s j with
    | credit => rfl
    | specie => exact absurd h (hall j)
  have hnonempty : (Finset.univ : Finset (Fin G.n)).Nonempty := by
    have : 0 < G.n := by have := G.hn; omega
    exact ⟨⟨0, this⟩, Finset.mem_univ _⟩
  exact Finset.sum_lt_sum_of_nonempty hnonempty fun i _ =>
    G.any_hardener_strictly_pareto_dominated hC hex i

/-! ### 6. Exact tipping fraction -/

/-- PROVED. Under the multiple-equilibrium parameters (`uS < uC` and `uC - d < uS`), the
exact tipping fraction `(uC - uS) / d` lies strictly in `(0, 1)`. -/
theorem tippingFraction_mem_Ioo (hC : G.uS < G.uC) (hS : G.uC - G.d < G.uS) :
    0 < G.tippingFraction ∧ G.tippingFraction < 1 := by
  unfold tippingFraction
  exact ⟨div_pos (by linarith) G.hd, (div_lt_one G.hd).mpr (by linarith)⟩

/-- PROVED. Hardening to `specie` is a weak best response for person `i` iff the fraction of
other persons hardening is at least `tippingFraction G`. -/
theorem specie_bestResponse_iff (s : Fin G.n → Action) (i : Fin G.n) :
    G.personPayoff (Function.update s i .credit) i ≤
      G.personPayoff (Function.update s i .specie) i ↔
      G.tippingFraction ≤ G.otherHardenFrac s i := by
  rw [G.personPayoff_update_self, G.personPayoff_update_self]
  unfold actionPayoff tippingFraction
  rw [div_le_iff₀ G.hd]
  constructor <;> intro h <;> nlinarith

/-- PROVED. Hardening to `specie` is the unique strict best response for person `i` iff the
fraction of other persons hardening strictly exceeds `tippingFraction G`. -/
theorem specie_strictBestResponse_iff (s : Fin G.n → Action) (i : Fin G.n) :
    G.personPayoff (Function.update s i .credit) i <
      G.personPayoff (Function.update s i .specie) i ↔
      G.tippingFraction < G.otherHardenFrac s i := by
  rw [G.personPayoff_update_self, G.personPayoff_update_self]
  unfold actionPayoff tippingFraction
  rw [div_lt_iff₀ G.hd]
  constructor <;> intro h <;> nlinarith

/-- PROVED. Trusting `credit` is the unique strict best response for person `i` iff the
fraction of other persons hardening is strictly below `tippingFraction G`. -/
theorem credit_strictBestResponse_iff (s : Fin G.n → Action) (i : Fin G.n) :
    G.personPayoff (Function.update s i .specie) i <
      G.personPayoff (Function.update s i .credit) i ↔
      G.otherHardenFrac s i < G.tippingFraction := by
  rw [G.personPayoff_update_self, G.personPayoff_update_self]
  unfold actionPayoff tippingFraction
  rw [lt_div_iff₀ G.hd]
  constructor <;> intro h <;> nlinarith

end HardeningGame

/-! ### 7. Bridge to Diamond–Dybvig (`FortyTwo.Economics.BankRuns`) -/

/-- DEFINITION. Exact Diamond–Dybvig tipping fraction `(R - r₁) / (r₁ * (R - 1))` at which a
patient depositor is indifferent between waiting and withdrawing early (before assets run out). -/
def ddTippingFraction (B : Bank) : ℝ :=
  (B.R - B.r₁) / (B.r₁ * (B.R - 1))

/-- PROVED (extension of `FortyTwo.Economics.BankRuns`, cf. Diamond and Dybvig 1983). When
`r₁ > 1`, the date-2 waiting payoff `B.late f` is strictly decreasing in the fraction `f` of
depositors withdrawing early on the solvent region `f * r₁ ≤ 1` (`f₂ < 1`), while `B.early f = r₁`
is constant — strategic complementarity in Diamond and Dybvig (1983). -/
theorem dd_late_strictAnti (B : Bank) (hr : 1 < B.r₁) {f₁ f₂ : ℝ}
    (hf12 : f₁ < f₂) (hf2 : f₂ * B.r₁ ≤ 1) (hf2_lt : f₂ < 1) :
    B.late f₂ < B.late f₁ ∧ B.early f₁ = B.r₁ ∧ B.early f₂ = B.r₁ := by
  have hf1 : f₁ * B.r₁ ≤ 1 := by nlinarith [B.r₁_pos]
  have h1f1 : 0 < 1 - f₁ := by linarith
  have h1f2 : 0 < 1 - f₂ := by linarith
  refine ⟨?_, by simp [Bank.early, hf1], by simp [Bank.early, hf2]⟩
  simp only [Bank.late, ite_eq_left hf1, ite_eq_left hf2]
  rw [div_lt_div_iff₀ h1f2 h1f1]
  have hprod : 0 < B.R * (B.r₁ - 1) * (f₂ - f₁) :=
    mul_pos (mul_pos (by linarith [B.R_gt_one]) (by linarith)) (by linarith)
  linarith

/-- PROVED (extension of `FortyTwo.Economics.BankRuns`, cf. Diamond and Dybvig 1983). On the
solvent region `f * r₁ ≤ 1` with `f < 1`, withdrawing early is a weak best response iff
`ddTippingFraction B ≤ f`, and a strict best response iff `ddTippingFraction B < f`. -/
theorem dd_tipping_iff (B : Bank) {f : ℝ} (hf : f * B.r₁ ≤ 1) (hf1 : f < 1) :
    (B.late f ≤ B.early f ↔ ddTippingFraction B ≤ f) ∧
      (B.late f < B.early f ↔ ddTippingFraction B < f) := by
  have h1f : 0 < 1 - f := by linarith
  have hden : 0 < B.r₁ * (B.R - 1) := mul_pos B.r₁_pos (by linarith [B.R_gt_one])
  simp only [Bank.early, Bank.late, ite_eq_left hf, ddTippingFraction]
  constructor
  · rw [div_le_iff₀ h1f, div_le_iff₀ hden]
    constructor <;> intro h <;> nlinarith
  · rw [div_lt_iff₀ h1f, div_lt_iff₀ hden]
    constructor <;> intro h <;> nlinarith

/-- PROVED (extension of `FortyTwo.Economics.BankRuns`, cf. Diamond and Dybvig 1983). Under the
Diamond–Dybvig multiplicity parameters (`1 < r₁ ≤ R / (1 + λ (R - 1))`) together with the strict
solvency hypothesis `λ r₁ < 1`:
1. Both `B.NoRunEq` and `B.RunEq` hold (via `Bank.two_equilibria`);
2. The exact tipping fraction satisfies `λ ≤ ddTippingFraction B < 1 / r₁`;
3. Aggregate consumption at the no-run equilibrium strictly exceeds full-liquidation
   consumption `1` by `(R - 1) * (1 - λ r₁) > 0` (the run is negative-sum). -/
theorem dd_two_equilibria_and_negative_sum (B : Bank)
    (hr : 1 < B.r₁) (hR : B.r₁ ≤ B.R / (1 + B.lam * (B.R - 1))) (hl : B.lam * B.r₁ < 1) :
    (B.NoRunEq ∧ B.RunEq) ∧
      (B.lam ≤ ddTippingFraction B ∧ ddTippingFraction B < 1 / B.r₁) ∧
      B.lam * B.r₁ + (1 - B.lam) * B.lateStar - 1 = (B.R - 1) * (1 - B.lam * B.r₁) ∧
      1 < B.lam * B.r₁ + (1 - B.lam) * B.lateStar := by
  have h1lam : 0 < 1 - B.lam := by linarith [B.lam_lt_one]
  have hden : 0 < B.r₁ * (B.R - 1) := mul_pos B.r₁_pos (by linarith [B.R_gt_one])
  have hdenomR : 0 < 1 + B.lam * (B.R - 1) := by nlinarith [B.lam_pos, B.R_gt_one]
  have hRmul : B.r₁ * (1 + B.lam * (B.R - 1)) ≤ B.R := (le_div_iff₀ hdenomR).mp hR
  have hlam_le : B.lam ≤ ddTippingFraction B := by
    unfold ddTippingFraction
    rw [le_div_iff₀ hden]
    nlinarith
  have hlt_inv : ddTippingFraction B < 1 / B.r₁ := by
    unfold ddTippingFraction
    rw [div_lt_div_iff₀ hden B.r₁_pos]
    nlinarith [B.r₁_pos]
  have hcons : B.lam * B.r₁ + (1 - B.lam) * B.lateStar - 1 =
      (B.R - 1) * (1 - B.lam * B.r₁) := by
    unfold Bank.lateStar
    field_simp [h1lam.ne']
    ring
  have hpos : 0 < (B.R - 1) * (1 - B.lam * B.r₁) :=
    mul_pos (by linarith [B.R_gt_one]) (by linarith)
  exact ⟨B.two_equilibria hr hR, ⟨hlam_le, hlt_inv⟩, hcons, by linarith⟩

/-! ### 8. Spine link to `Saturation`: reserve drain past specie capacity -/

/-- DEFINITION. Credit-channel payoff when hardening demand `D` erodes payoff proportionally to
the saturation shortfall `minShortfall D C` past specie reserve `C`:
`uC - α * minShortfall D C`. -/
def reserveDrainCreditPayoff (uC α C D : ℝ) : ℝ :=
  uC - α * minShortfall D C

/-- PROVED (reuse link to `Hardening.Saturation`).
At `D = C` the credit payoff equals `uC`; once hardening demand exceeds specie reserve
(`C < D₁ < D₂`) with sensitivity `α > 0`, credit payoff falls strictly linearly in `D` with slope
`-α`. -/
theorem reserveDrain_payoff_strictAnti_above_reserve {uC α C D₁ D₂ : ℝ}
    (hα : 0 < α) (hC : C < D₁) (hD : D₁ < D₂) :
    reserveDrainCreditPayoff uC α C C = uC ∧
      reserveDrainCreditPayoff uC α C D₂ < reserveDrainCreditPayoff uC α C D₁ ∧
      reserveDrainCreditPayoff uC α C D₁ - reserveDrainCreditPayoff uC α C D₂ = α * (D₂ - D₁) := by
  have h0 : minShortfall C C = 0 := minShortfall_zero_of_le le_rfl
  have h1 := (minShortfall_pos_of_gt hC).1
  have h2 := (minShortfall_pos_of_gt (lt_trans hC hD)).1
  unfold reserveDrainCreditPayoff
  rw [h0, h1, h2]
  exact ⟨by ring, by nlinarith, by ring⟩

end

end FortyTwo.Economics.Hardening.Complementarity

#print axioms FortyTwo.Economics.Hardening.Complementarity.HardeningGame.strategic_complements_strictMono
#print axioms FortyTwo.Economics.Hardening.Complementarity.HardeningGame.strategic_complements_profile
#print axioms FortyTwo.Economics.Hardening.Complementarity.HardeningGame.bestResponse_monotone
#print axioms FortyTwo.Economics.Hardening.Complementarity.HardeningGame.two_strict_equilibria
#print axioms FortyTwo.Economics.Hardening.Complementarity.HardeningGame.allSpecie_pareto_dominated
#print axioms FortyTwo.Economics.Hardening.Complementarity.HardeningGame.allSpecie_negative_sum
#print axioms FortyTwo.Economics.Hardening.Complementarity.HardeningGame.any_hardener_strictly_pareto_dominated
#print axioms FortyTwo.Economics.Hardening.Complementarity.HardeningGame.allCredit_unique_welfare_maximizer
#print axioms FortyTwo.Economics.Hardening.Complementarity.HardeningGame.specie_bestResponse_iff
#print axioms FortyTwo.Economics.Hardening.Complementarity.HardeningGame.specie_strictBestResponse_iff
#print axioms FortyTwo.Economics.Hardening.Complementarity.dd_late_strictAnti
#print axioms FortyTwo.Economics.Hardening.Complementarity.dd_tipping_iff
#print axioms FortyTwo.Economics.Hardening.Complementarity.dd_two_equilibria_and_negative_sum
#print axioms FortyTwo.Economics.Hardening.Complementarity.reserveDrain_payoff_strictAnti_above_reserve
