/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Gift and counter-gift (stylised)

M. Mauss (1925), "Essai sur le don: forme et raison de l'échange dans les sociétés archaïques",
*L'Année sociologique*, n.s. 1:30–186 [verify]. Only the incentive structure is modelled.

Two persons take turns giving. A gift costs the giver `c ≥ 0` and is worth `g` to the
receiver. Each period one of them gives; the receiver owes a counter-gift in the next period
(the window); if it is not made, the relationship ends. Payoffs are discounted by `δ ∈ [0, 1)`
per period.

## Results

* `debtor_stream_hasSum`: a person who has just received and honours every obligation gets
  `-c` now, `g` next period, and so on, worth exactly `(δ·g - c)/(1 - δ²)`.
* `reciprocity_sustained_iff`: honouring the obligation (rather than walking away with `0`) is
  optimal iff `δ·g ≥ c`; strictly iff `δ·g > c`.
* `gift_balance_ne_zero`: under alternating gifts of value `g ≠ 0`, after every gift someone owes
  someone: the running balance is `±g`, never `0`. `market_balance_zero`: with immediate
  equivalent return the balance is `0` after every exchange.
* `stake_ne_zero_iff`: a creditor's stake in a particular partner, `δ·B` for open balance `B`,
  is nonzero iff the account is open. `gift_stake_open`: under gift exchange it is nonzero after
  every gift; `market_no_stake`: under market exchange it is always `0`.
* `gift_stake`: in gift exchange the person who is owed values the next period's return at
  `δ·g`, and the debtor's stake in the relationship is `(δ·g - c)/(1 - δ²)`; both vanish only if
  the debt is cleared.

The reading that "a gift is a debt that keeps the relationship alive" is THESIS; the precise
sense proved here: an open balance exists after every gift exchange and never after a market
exchange, and only an open balance gives the parties a stake in meeting again.
-/

namespace Unification.Anthro.Gifts.GiftExchange

noncomputable section

/-- Value to a person who has just received, from honouring every obligation forever: pairs of
periods `(-c, g)` discounted by `δ²`. -/
theorem debtor_stream_hasSum {δ c g : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) :
    HasSum (fun k : ℕ => (δ ^ 2) ^ k * (-c + δ * g)) ((δ * g - c) / (1 - δ ^ 2)) := by
  have hq0 : 0 ≤ δ ^ 2 := sq_nonneg δ
  have hq1 : δ ^ 2 < 1 := by nlinarith
  have := (hasSum_geometric_of_lt_one hq0 hq1).mul_right (-c + δ * g)
  convert this using 1
  have : (1 - δ ^ 2) ≠ 0 := by linarith
  field_simp
  ring

/-- Value of honouring. -/
def honourValue (δ c g : ℝ) : ℝ := (δ * g - c) / (1 - δ ^ 2)

/-- **Delayed reciprocity is sustained iff `δ·g ≥ c`.** -/
theorem reciprocity_sustained_iff {δ c g : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) :
    0 ≤ honourValue δ c g ↔ c ≤ δ * g := by
  unfold honourValue
  have : 0 < 1 - δ ^ 2 := by nlinarith
  rw [div_nonneg_iff]
  constructor
  · rintro (⟨h, _⟩ | ⟨_, h⟩)
    · linarith
    · linarith
  · intro h; exact Or.inl ⟨by linarith, this.le⟩

theorem reciprocity_strict_iff {δ c g : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) :
    0 < honourValue δ c g ↔ c < δ * g := by
  unfold honourValue
  have : 0 < 1 - δ ^ 2 := by nlinarith
  rw [div_pos_iff_of_pos_right this, sub_pos]

/-- Running balance (what person 2 owes person 1) after `n` alternating gifts of value `g`,
person 1 giving first. -/
def giftBalance (g : ℝ) (n : ℕ) : ℝ := if n % 2 = 1 then g else if n = 0 then 0 else -g

/-- **After every gift someone owes someone.** -/
theorem gift_balance_ne_zero {g : ℝ} (hg : g ≠ 0) {n : ℕ} (hn : 1 ≤ n) : giftBalance g n ≠ 0 := by
  unfold giftBalance
  split_ifs with h1 h2
  · exact hg
  · omega
  · exact neg_ne_zero.2 hg

/-- Balance after `n` market exchanges (each an immediate equivalent return). -/
def marketBalance (_g : ℝ) (_n : ℕ) : ℝ := 0

/-- **Market exchange closes every account.** -/
theorem market_balance_zero (g : ℝ) (n : ℕ) : marketBalance g n = 0 := rfl

/-- What a creditor holding balance `B` expects from this partner next period. -/
def creditorStake (δ B : ℝ) : ℝ := δ * B

/-- **A stake in the partner exists iff an account is open** (`δ > 0`). -/
theorem stake_ne_zero_iff {δ B : ℝ} (hδ : 0 < δ) : creditorStake δ B ≠ 0 ↔ B ≠ 0 := by
  unfold creditorStake
  exact ⟨fun h hB => h (by rw [hB, mul_zero]), fun h => mul_ne_zero hδ.ne' h⟩

/-- **Gift exchange: after every gift someone has a stake in the partner.** -/
theorem gift_stake_open {δ g : ℝ} (hδ : 0 < δ) (hg : g ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    creditorStake δ |giftBalance g n| ≠ 0 :=
  (stake_ne_zero_iff hδ).2 (abs_ne_zero.2 (gift_balance_ne_zero hg hn))

/-- **Market exchange: no one ever has a stake in the particular partner.** -/
theorem market_no_stake (δ g : ℝ) (n : ℕ) : creditorStake δ (marketBalance g n) = 0 := by
  simp [creditorStake, marketBalance]

/-- **The stakes in an open account**: the creditor expects `δ·g` next period; the debtor's
stake is `honourValue`, positive iff `δ·g > c`. -/
theorem gift_stake {δ c g : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) (hg : 0 < g) (hδ : 0 < δ) :
    0 < δ * g ∧ (0 < honourValue δ c g ↔ c < δ * g) :=
  ⟨mul_pos hδ hg, reciprocity_strict_iff h0 h1⟩

end

end Unification.Anthro.Gifts.GiftExchange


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
