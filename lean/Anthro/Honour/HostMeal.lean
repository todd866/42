/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Anthro.Ritual.CostlyRitual

/-!
# The host-pays meal as a status code (stylised, generic)

A host pays for a meal. Each guest orders a price level `x ∈ [0, X]` from the menu (`X > 0` is
the dearest item). A guest's private value of spending the host's money is `v` per unit:
`v_C` for a considerate guest, `v_E` for an exploitative one (`0 < v_C`, `0 < v_E`). If the host
infers that a guest is considerate, she treats them well later, worth `V ≥ 0` to the guest;
otherwise not. No real persons or events are modelled.

## 1. Restraint as a separating signal

A guest who keeps the considerate reputation orders at most the threshold `x̄` (and, valuing
spending, orders exactly `x̄`); one who gives it up orders `X`. So the considerate type separates
iff `v_C·x̄ + V ≥ v_C·X` and the exploitative type iff `v_E·X ≥ v_E·x̄ + V`.

* `separates_iff`: separation at `x̄` iff `v_C·(X - x̄) ≤ V ≤ v_E·(X - x̄)`: the form
  `c_H ≤ B ≤ c_L` of `CostlyRitual.separation_iff` (imported and used), with benefit `V` and
  restraint costs `v_C·(X - x̄)`, `v_E·(X - x̄)`.
* `separates_iff_threshold`: equivalently `X - V/v_C ≤ x̄ ≤ X - V/v_E`.
* `equilibrium_iff`: with the payoff `v·x + (V if x ≤ x̄)`, these inequalities are exactly the
  conditions that `x̄` is the considerate guest's best order and `X` the exploitative guest's.
* `separating_exists_iff`: some `x̄ ∈ [0, X)` separates iff `0 < V ≤ v_E·X` and `v_C ≤ v_E`
  (single crossing: the considerate guest values the host's money less). The separating
  thresholds form an interval whose upper end is `xbarStar = X - V/v_E` (`xbarStar_separates`).
* `cheapest_norm_iff`, `pooling_at_cheapest_iff`: the "order the cheapest" norm is the limit
  `x̄* = 0`, i.e. `V = v_E·X`; for `V ≥ v_E·X` both types pool at the cheapest item.

## 2. Order as a function of rank

Guests are indexed by `k : ℕ`, a larger `k` lying further below the payer (the payer is not an
index); guest `k` has continuation value `V k`. NAMED PREMISE (deference): a guest further below the payer depends more on her favour, so
`V` is monotone in rank. Then `xbarStar` is antitone in rank (`order_antitone_rank`), and
strictly so if `V` is strictly monotone, in which case distinct ranks have distinct thresholds
(`rank_legible`). Reading rank off actual orders further needs `V k ∈ [0, v_E·X)` and considerate
guests ordering `x̄*`; that reading is THESIS. Compare `Anthro/Legibility/TaxCode.lean`, where a code makes some coordinates
visible: here the menu makes the hierarchy visible.

## 3. The excluded party

A person outside the reciprocity relation (no future dealings with the host's circle, paid for
their role) has `V = 0`. `no_stake_no_restraint`: then the only separating threshold in
`[0, X]` is `x̄ = X`: restraint has no value, and ordering `X` is optimal whatever the type
(`no_stake_best_order`, for every threshold the host might use). So deference cannot be expected of them in equilibrium.

## 4. Two audiences, two codes

A public complaint by the host about `m > 0` spent by a guest of need `ν ≥ 0` is scored by
audience A (an elite code rewarding the enforcement of restraint) at `+a·m` and by audience B (a
need-based code rewarding giving to the poorest) at `-b·ν·m` (`a, b > 0`). With weights
`w_A, w_B ≥ 0`:

* `complaint_scores`: the changes are exactly `+a·m` under A and `-b·ν·m` under B.
* `complaint_net_negative_iff`: the weighted net effect is negative iff `w_B·b·ν > w_A·a`, i.e.
  (for `w_A > 0`, `b·ν > 0`) iff `w_B/w_A > a/(b·ν)` (`complaint_net_negative_iff_ratio`).

The generic reading, that one act can be scored by colliding codes, is THESIS.
-/

namespace Unification.Anthro.Honour.HostMeal

open Unification.Anthro.Ritual

noncomputable section

/-! ## 1. Restraint as a separating signal -/

/-- Separation at threshold `x̄`: considerate guests keep the reputation, exploitative ones
do not. -/
def SeparatesAt (vC vE V X xbar : ℝ) : Prop :=
  vC * X ≤ vC * xbar + V ∧ vE * xbar + V ≤ vE * X

/-- DEFINITION (rearranged). **Separation in the costly-signal form**, via
`CostlyRitual.separation_iff`. -/
theorem separates_iff (vC vE V X xbar : ℝ) :
    SeparatesAt vC vE V X xbar ↔ vC * (X - xbar) ≤ V ∧ V ≤ vE * (X - xbar) := by
  rw [← CostlyRitual.separation_iff, CostlyRitual.Separates, SeparatesAt]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- **The separating thresholds.** -/
theorem separates_iff_threshold {vC vE V X xbar : ℝ} (hC : 0 < vC) (hE : 0 < vE) :
    SeparatesAt vC vE V X xbar ↔ X - V / vC ≤ xbar ∧ xbar ≤ X - V / vE := by
  rw [separates_iff]
  rw [sub_le_comm, le_div_iff₀ hC, le_sub_comm, div_le_iff₀ hE]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> nlinarith

/-- A guest's payoff from ordering `x` when the host treats orders `≤ x̄` as considerate. -/
def payoff (v V xbar x : ℝ) : ℝ := v * x + if x ≤ xbar then V else 0

/-- Equilibrium at threshold `x̄`: the considerate guest's best order on `[0, X]` is `x̄`, the
exploitative guest's is `X`. -/
def Equilibrium (vC vE V X xbar : ℝ) : Prop :=
  (∀ x, 0 ≤ x → x ≤ X → payoff vC V xbar x ≤ payoff vC V xbar xbar) ∧
    (∀ x, 0 ≤ x → x ≤ X → payoff vE V xbar x ≤ payoff vE V xbar X)

/-- **The separation inequalities are exactly the equilibrium conditions** (`0 ≤ x̄ < X`,
`v_C, v_E > 0`). -/
theorem equilibrium_iff {vC vE V X xbar : ℝ} (hC : 0 < vC) (hE : 0 < vE) (h0 : 0 ≤ xbar)
    (hX : xbar < X) : Equilibrium vC vE V X xbar ↔ SeparatesAt vC vE V X xbar := by
  have hnX : ¬ X ≤ xbar := not_le.2 hX
  constructor
  · rintro ⟨hc, he⟩
    have h1 := hc X (by linarith) le_rfl
    have h2 := he xbar h0 hX.le
    simp only [payoff, hnX, le_refl, ↓reduceIte, add_zero] at h1 h2
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun x hx0 hxX => ?_, fun x hx0 hxX => ?_⟩
    · simp only [payoff, le_refl, ↓reduceIte]
      split_ifs with hx
      · nlinarith
      · nlinarith
    · simp only [payoff, hnX, ↓reduceIte, add_zero]
      split_ifs with hx
      · nlinarith
      · nlinarith

/-- The most generous separating threshold. -/
def xbarStar (vE V X : ℝ) : ℝ := X - V / vE

/-- **Existence of a genuinely separating threshold** (`0 ≤ x̄ < X`, so the two types order
differently): iff `0 < V ≤ v_E·X` and `v_C ≤ v_E` (single crossing). -/
theorem separating_exists_iff {vC vE V X : ℝ} (hC : 0 < vC) (hE : 0 < vE) :
    (∃ xbar, 0 ≤ xbar ∧ xbar < X ∧ SeparatesAt vC vE V X xbar) ↔
      0 < V ∧ V ≤ vE * X ∧ vC ≤ vE := by
  constructor
  · rintro ⟨xbar, h0, hX, h⟩
    rw [separates_iff] at h
    have hd : 0 < X - xbar := by linarith
    have hV : 0 < V := lt_of_lt_of_le (mul_pos hC hd) h.1
    refine ⟨hV, by nlinarith [h.2], ?_⟩
    by_contra hc; push Not at hc
    nlinarith [h.1, h.2, mul_lt_mul_of_pos_right hc hd]
  · rintro ⟨hV, hVX, hCE⟩
    refine ⟨X - V / vE, ?_, ?_, ?_⟩
    · rw [sub_nonneg, div_le_iff₀ hE]; linarith
    · have : 0 < V / vE := div_pos hV hE
      linarith
    · rw [separates_iff_threshold hC hE]
      refine ⟨?_, le_rfl⟩
      have : V / vE ≤ V / vC := div_le_div_of_nonneg_left hV.le hC hCE
      linarith

/-- `xbarStar` separates, and every separating threshold is at most it. -/
theorem xbarStar_separates {vC vE V X : ℝ} (hC : 0 < vC) (hE : 0 < vE) (hV : 0 ≤ V)
    (h : vC ≤ vE) :
    SeparatesAt vC vE V X (xbarStar vE V X) ∧
      ∀ xbar, SeparatesAt vC vE V X xbar → xbar ≤ xbarStar vE V X := by
  refine ⟨(separates_iff_threshold hC hE).2 ⟨?_, le_rfl⟩, fun xbar hx =>
    ((separates_iff_threshold hC hE).1 hx).2⟩
  unfold xbarStar
  have : V / vE ≤ V / vC := div_le_div_of_nonneg_left hV hC h
  linarith

/-- **The "order the cheapest" norm is the limit case** `V = v_E·X`. -/
theorem cheapest_norm_iff {vE V X : ℝ} (hE : 0 < vE) : xbarStar vE V X = 0 ↔ V = vE * X := by
  unfold xbarStar
  rw [sub_eq_zero, eq_div_iff hE.ne']
  constructor <;> intro h <;> linarith

/-- Pooling at the cheapest item: for both types, ordering `0` (and keeping the reputation)
is a best order on `[0, X]`. -/
def PoolsAtCheapest (vC vE V X : ℝ) : Prop :=
  (∀ x, 0 ≤ x → x ≤ X → payoff vC V 0 x ≤ payoff vC V 0 0) ∧
    (∀ x, 0 ≤ x → x ≤ X → payoff vE V 0 x ≤ payoff vE V 0 0)

/-- **When the "order the cheapest" norm arises**: both types pool at the cheapest item iff
`V ≥ v_E·X` (`0 < v_C ≤ v_E`, `X ≥ 0`, `V ≥ 0`). It meets the separating range at
`V = v_E·X`, where `x̄* = 0`. -/
theorem pooling_at_cheapest_iff {vC vE V X : ℝ} (hC : 0 < vC) (hCE : vC ≤ vE) (hX : 0 ≤ X)
    (hV : 0 ≤ V) : PoolsAtCheapest vC vE V X ↔ vE * X ≤ V := by
  constructor
  · rintro ⟨_, he⟩
    rcases eq_or_lt_of_le hX with h | h
    · subst h; simpa using hV
    · have := he X hX le_rfl
      simp only [payoff, not_le.2 h, le_refl, ↓reduceIte, add_zero, mul_zero, zero_add] at this
      exact this
  · intro hVX
    have hE : 0 < vE := lt_of_lt_of_le hC hCE
    refine ⟨fun x hx0 hxX => ?_, fun x hx0 hxX => ?_⟩
    · simp only [payoff, le_refl, ↓reduceIte, mul_zero, zero_add]
      split_ifs <;> nlinarith
    · simp only [payoff, le_refl, ↓reduceIte, mul_zero, zero_add]
      split_ifs <;> nlinarith

/-! ## 2. Order as a function of rank -/

/-- **Lower rank, lower order** (NAMED PREMISE: `V` monotone in rank). -/
theorem order_antitone_rank {vE X : ℝ} (hE : 0 < vE) {V : ℕ → ℝ} (hV : Monotone V) :
    Antitone fun k => xbarStar vE (V k) X := by
  intro k l hkl
  unfold xbarStar
  have := div_le_div_of_nonneg_right (hV hkl) hE.le
  linarith

/-- The threshold stays on the menu: `0 ≤ x̄* ≤ X` when `v_E > 0` and `0 ≤ V ≤ v_E·X`. Pooling at
the cheapest item is `pooling_at_cheapest_iff` (`V ≥ v_E·X`). -/
theorem xbarStar_on_menu {vE V X : ℝ} (hE : 0 < vE) (hV : 0 ≤ V) (hVX : V ≤ vE * X) :
    0 ≤ xbarStar vE V X ∧ xbarStar vE V X ≤ X := by
  unfold xbarStar
  refine ⟨?_, by linarith [div_nonneg hV hE.le]⟩
  rw [sub_nonneg, div_le_iff₀ hE]; linarith

/-- **The menu makes rank legible**: with `V` strictly monotone, distinct ranks give distinct
thresholds `x̄*(V k)`. -/
theorem rank_legible {vE X : ℝ} (hE : 0 < vE) {V : ℕ → ℝ} (hV : StrictMono V) :
    Function.Injective fun k => xbarStar vE (V k) X := by
  intro k l h
  simp only [xbarStar, sub_right_inj] at h
  rw [div_left_inj₀ hE.ne'] at h
  exact hV.injective h

/-! ## 3. The excluded party -/

/-- **No stake, no restraint**: with `V = 0` the only separating threshold in `[0, X]` is `X`. -/
theorem no_stake_no_restraint {vC vE X xbar : ℝ} (hC : 0 < vC) (hx : xbar ≤ X)
    (h : SeparatesAt vC vE 0 X xbar) : xbar = X := by
  have := h.1
  nlinarith

/-- **With no stake, ordering the dearest is optimal whatever the type and whatever threshold
the host uses** (`v > 0`, `V = 0`). -/
theorem no_stake_best_order {v X : ℝ} (hv : 0 < v) (xbar : ℝ) {x : ℝ} (hx : x ≤ X) :
    payoff v 0 xbar x ≤ payoff v 0 xbar X := by
  simp only [payoff, ite_self, add_zero]
  nlinarith

/-! ## 4. Two audiences, two codes -/

/-- Change in standing under audience A (restraint code). -/
def scoreA (a m : ℝ) : ℝ := a * m

/-- Change in standing under audience B (need code). -/
def scoreB (b ν m : ℝ) : ℝ := -(b * ν * m)

/-- **Exact score changes**: positive under A, negative under B (`a, b, ν, m > 0`). -/
theorem complaint_scores {a b ν m : ℝ} (ha : 0 < a) (hb : 0 < b) (hν : 0 < ν) (hm : 0 < m) :
    0 < scoreA a m ∧ scoreB b ν m < 0 := by
  unfold scoreA scoreB
  exact ⟨mul_pos ha hm, neg_neg_of_pos (mul_pos (mul_pos hb hν) hm)⟩

/-- **Net effect negative iff B's weight is large enough**: `w_B·b·ν > w_A·a` (`m > 0`). -/
theorem complaint_net_negative_iff {a b ν m wA wB : ℝ} (hm : 0 < m) :
    wA * scoreA a m + wB * scoreB b ν m < 0 ↔ wA * a < wB * b * ν := by
  unfold scoreA scoreB
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

/-- The ratio form (`w_A > 0`, `b·ν > 0`): `w_B / w_A > a/(b·ν)`. -/
theorem complaint_net_negative_iff_ratio {a b ν m wA wB : ℝ} (hm : 0 < m) (hA : 0 < wA)
    (hbν : 0 < b * ν) :
    wA * scoreA a m + wB * scoreB b ν m < 0 ↔ a / (b * ν) < wB / wA := by
  rw [complaint_net_negative_iff hm, div_lt_div_iff₀ hbν hA]
  constructor <;> intro h <;> linarith

end

end Unification.Anthro.Honour.HostMeal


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
