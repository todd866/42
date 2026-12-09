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
* `balance`: running balance owed to person 1, the sum of net transfers.
* `escalating_open`, `escalating_ne_zero`: if each gift is positive and exceeds the one before
  (each return is larger than what was received), the balance is nonzero after every gift, its
  sign alternating: someone always owes someone.
* `equal_returns_close`: if every return equals the gift, the account closes every second period.
* `market_balance_zero`: with immediate equivalent return in every period the balance is always
  `0`.
* `stake_ne_zero_iff`: a creditor's stake in a particular partner, `δ·|B|` for balance `B`, is
  nonzero iff the account is open; `gift_stake_open` (escalating gifts: nonzero after every gift),
  `market_no_stake` (market exchange: always `0`).

The reading that "a gift is a debt that keeps the relationship alive" is THESIS; the precise
sense proved here: with escalating returns an open balance exists after every gift, with equal
returns it closes every second period, under market exchange it never opens, and only an open
balance gives a stake in meeting that particular partner again.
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

/-- Running balance owed to person 1 after `n` periods, when person 1 gives `x k` and person 2
gives `y k` in period `k`. -/
def balance (x y : ℕ → ℝ) (n : ℕ) : ℝ := ∑ k ∈ Finset.range n, (x k - y k)

/-- Alternating gifts: the `k`-th gift is worth `v k`, person 1 giving in even periods. -/
def alt1 (v : ℕ → ℝ) (k : ℕ) : ℝ := if k % 2 = 0 then v k else 0

/-- Person 2 gives in odd periods. -/
def alt2 (v : ℕ → ℝ) (k : ℕ) : ℝ := if k % 2 = 0 then 0 else v k

theorem alt_step (v : ℕ → ℝ) (k : ℕ) : alt1 v k - alt2 v k = (-1) ^ k * v k := by
  unfold alt1 alt2
  rcases Nat.even_or_odd k with h | h
  · simp only [h.neg_one_pow, Nat.even_iff.1 h, ↓reduceIte]; ring
  · have h' : ¬ k % 2 = 0 := by have := Nat.odd_iff.1 h; omega
    simp only [h.neg_one_pow, h', ↓reduceIte]; ring

/-- **Escalating returns keep the account open.** If every gift is positive and each exceeds the
one before (each person returns more than they received), then after every gift the balance is
nonzero, with sign alternating: `(-1)^m · balance (m+1)` lies in `(0, v m]`. -/
theorem escalating_open {v : ℕ → ℝ} (hpos : ∀ k, 0 < v k) (hmono : StrictMono v) (m : ℕ) :
    0 < (-1) ^ m * balance (alt1 v) (alt2 v) (m + 1) ∧
      (-1) ^ m * balance (alt1 v) (alt2 v) (m + 1) ≤ v m := by
  induction m with
  | zero => simp [balance, alt_step, hpos 0]
  | succ m ih =>
    have hsq : ((-1 : ℝ) ^ (m + 1)) * (-1) ^ (m + 1) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    have e : (-1 : ℝ) ^ (m + 1) * balance (alt1 v) (alt2 v) (m + 1 + 1) =
        -((-1) ^ m * balance (alt1 v) (alt2 v) (m + 1)) + v (m + 1) := by
      rw [balance, Finset.sum_range_succ, ← balance, alt_step, pow_succ]
      rw [pow_succ] at hsq
      linear_combination (v (m + 1)) * hsq
    have hlt := hmono (Nat.lt_succ_self m)
    rw [e]
    constructor <;> linarith [ih.1, ih.2]

theorem escalating_ne_zero {v : ℕ → ℝ} (hpos : ∀ k, 0 < v k) (hmono : StrictMono v) {n : ℕ}
    (hn : 1 ≤ n) : balance (alt1 v) (alt2 v) n ≠ 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  intro h
  have := (escalating_open hpos hmono m).1
  rw [h, mul_zero] at this
  exact lt_irrefl 0 this

/-- **Equal returns close the account every second period.** -/
theorem equal_returns_close (a : ℝ) (m : ℕ) :
    balance (alt1 fun _ => a) (alt2 fun _ => a) (2 * m) = 0 := by
  induction m with
  | zero => simp [balance]
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, balance, Finset.sum_range_succ,
      Finset.sum_range_succ, ← balance, ih, alt_step, alt_step, pow_succ, pow_mul]
    norm_num

/-- **Immediate equivalent return (market exchange) closes every account**: if in every period
each person's transfer is matched by an equal one, the balance is always `0`. -/
theorem market_balance_zero {x y : ℕ → ℝ} (h : ∀ k, x k = y k) (n : ℕ) : balance x y n = 0 :=
  Finset.sum_eq_zero fun k _ => by rw [h k, sub_self]

/-- What a creditor holding balance `B` expects from this partner next period. -/
def creditorStake (δ B : ℝ) : ℝ := δ * B

/-- **A stake in the partner exists iff an account is open** (`δ > 0`). -/
theorem stake_ne_zero_iff {δ B : ℝ} (hδ : 0 < δ) : creditorStake δ B ≠ 0 ↔ B ≠ 0 := by
  unfold creditorStake
  exact ⟨fun h hB => h (by rw [hB, mul_zero]), fun h => mul_ne_zero hδ.ne' h⟩

/-- **Escalating gift exchange: after every gift someone has a stake in the partner.** -/
theorem gift_stake_open {δ : ℝ} {v : ℕ → ℝ} (hδ : 0 < δ) (hpos : ∀ k, 0 < v k)
    (hmono : StrictMono v) {n : ℕ} (hn : 1 ≤ n) :
    creditorStake δ |balance (alt1 v) (alt2 v) n| ≠ 0 :=
  (stake_ne_zero_iff hδ).2 (abs_ne_zero.2 (escalating_ne_zero hpos hmono hn))

/-- **Market exchange: no one ever has a stake in the particular partner.** -/
theorem market_no_stake (δ : ℝ) {x y : ℕ → ℝ} (h : ∀ k, x k = y k) (n : ℕ) :
    creditorStake δ |balance x y n| = 0 := by
  rw [market_balance_zero h, abs_zero, creditorStake, mul_zero]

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
