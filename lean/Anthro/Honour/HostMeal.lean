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
* `separating_exists_iff`: some `x̄ ∈ [0, X]` separates iff `V ≤ v_E·X` and (`V = 0` or
  `v_C ≤ v_E`): single crossing (the considerate guest values the host's money less).
  `xbarStar = X - V/v_E` is the most generous separating threshold (`xbarStar_separates`).
* `cheapest_norm_iff`: the "order the cheapest" norm (`x̄ = 0`) is the limit case
  `V = v_E·X`; when `V ≥ v_E·X` even an exploitative guest prefers ordering the cheapest item
  with the reputation to the dearest without it (`pooling_at_cheapest`).

## 2. Order as a function of rank

Guests of rank `k` (the payer is rank `0` here, guests `1, 2, …` below) have continuation values
`V k`. NAMED PREMISE (deference): a guest further below the payer depends more on her favour, so
`V` is monotone in rank. Then `xbarStar` is antitone in rank (`order_antitone_rank`), and
strictly so if `V` is strictly monotone, in which case rank can be read off the orders
(`rank_legible`). Compare `Anthro/Legibility/TaxCode.lean`, where a code makes some coordinates
visible: here the menu makes the hierarchy visible.

## 3. The excluded party

A person outside the reciprocity relation (no future dealings with the host's circle, paid for
their role) has `V = 0`. `no_stake_no_restraint`: then the only separating threshold in
`[0, X]` is `x̄ = X`: restraint has no value, and ordering `X` is optimal whatever the type
(`no_stake_best_order`). So deference cannot be expected of them in equilibrium.

## 4. Two audiences, two codes

A public complaint by the host about `m > 0` spent by a guest of need `ν ≥ 0` is scored by
audience A (an elite code rewarding the enforcement of restraint) at `+a·m` and by audience B (a
need-based code rewarding giving to the poorest) at `-b·ν·m` (`a, b > 0`). With weights
`w_A, w_B ≥ 0`:

* `complaint_scores`: the changes are exactly `+a·m` under A and `-b·ν·m` under B.
* `complaint_net_negative_iff`: the weighted net effect is negative iff `w_B·b·ν > w_A·a`, i.e.
  (for `w_A > 0`, `ν > 0`) iff `w_B/w_A > a/(b·ν)`.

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

/-- **Separation in the costly-signal form**, via `CostlyRitual.separation_iff`. -/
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

/-- The most generous separating threshold. -/
def xbarStar (vE V X : ℝ) : ℝ := X - V / vE

/-- **Existence of a separating threshold in `[0, X]`** (`V ≥ 0`). -/
theorem separating_exists_iff {vC vE V X : ℝ} (hC : 0 < vC) (hE : 0 < vE) (hV : 0 ≤ V) :
    (∃ xbar, 0 ≤ xbar ∧ xbar ≤ X ∧ SeparatesAt vC vE V X xbar) ↔
      V ≤ vE * X ∧ (V = 0 ∨ vC ≤ vE) := by
  simp_rw [separates_iff_threshold hC hE]
  constructor
  · rintro ⟨xbar, h0, _, h1, h2⟩
    refine ⟨?_, ?_⟩
    · have : V / vE ≤ X := by linarith
      rwa [div_le_iff₀ hE, mul_comm] at this
    · rcases eq_or_lt_of_le hV with h | h
      · exact Or.inl h.symm
      · right
        have : V / vE ≤ V / vC := by linarith
        rw [div_le_div_iff₀ hE hC] at this
        nlinarith
  · rintro ⟨h1, h2⟩
    refine ⟨X - V / vE, ?_, ?_, ?_, le_rfl⟩
    · rw [sub_nonneg, div_le_iff₀ hE]; linarith
    · linarith [div_nonneg hV hE.le]
    · rcases h2 with h | h
      · subst h; simp
      · have : V / vE ≤ V / vC := div_le_div_of_nonneg_left hV hC h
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

/-- **Pooling at the cheapest item**: if `V ≥ v_E·X`, an exploitative guest prefers ordering the
cheapest item with the reputation to the dearest without it. -/
theorem pooling_at_cheapest {vE V X : ℝ} (h : vE * X ≤ V) : vE * X ≤ vE * 0 + V := by
  linarith

/-! ## 2. Order as a function of rank -/

/-- **Lower rank, lower order** (NAMED PREMISE: `V` monotone in rank). -/
theorem order_antitone_rank {vE X : ℝ} (hE : 0 < vE) {V : ℕ → ℝ} (hV : Monotone V) :
    Antitone fun k => xbarStar vE (V k) X := by
  intro k l hkl
  unfold xbarStar
  have := div_le_div_of_nonneg_right (hV hkl) hE.le
  linarith

/-- **The menu makes rank legible**: with `V` strictly monotone, distinct ranks give distinct
orders. -/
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

/-- **With no stake, ordering the dearest is optimal whatever the type** (`v > 0`). -/
theorem no_stake_best_order {v X x : ℝ} (hv : 0 < v) (hx : x ≤ X) : v * x + 0 ≤ v * X + 0 := by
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
