/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# A reputation for fighting: adverse selection, lock-in and deterrence

Extends `FortyTwo.Law.Enforcement.Holdup`. A principal known to underpay by `D` after the work is
done gains the discount, but loses the better contractors, and once the reputation exists it is
hard to shed. That such a reputation, once established, is a stable locked-in strategy in general
is a THESIS.

## 1. Adverse selection of contractors (supply-side lemons)

A contractor with outside option `u` accepts iff the expected net pay `w` from this principal is
at least `u` (DEFINITION). Better contractors have better alternatives: quality is increasing in
`u`.

* `pool_avg_mono`, `pool_avg_strictMono` (finite population, any increasing quality): the pool
  accepting `w' ≤ w` has weakly lower average quality, strictly lower if some contractor has
  `w' < u ≤ w` and quality is strictly increasing.
* `uniform_pool_quality` (quality `q₀ + κ·u`, outside options spread uniformly): the average
  quality of contractors with outside option in `[0, w]` is `q₀ + κ·w/2`.
* `underpay_profitable_iff` (ILLUSTRATION, algebra): valuing quality at `θ` per unit and hiring
  from the pool (NAMED PREMISE: a contractor is always found), being known to underpay by `D` pays
  iff `D > θ·(Q(P) - Q(P - D))`; in the uniform–linear case iff `θ·κ < 2` (`uniform_underpay_iff`).

## 2. Two regimes, hysteresis and lock-in

Per-period payoffs: fair regime `πN = θ·Q(P) - P` (full pool); fighter regime
`πF = θ·Q(P - D) - (P - D)` (residual pool of contractors who expect to be underpaid and price it
in). Contractors' beliefs lag the principal's policy. Let `G = πN - πF`. The deviations considered
are **permanent switches of policy**: a fighter who starts paying in full (facing the residual pool
at full pay, `πF - D`, until beliefs catch up), or a fair payer who starts underpaying (facing the
full pool at reduced pay, `πN + D`, until beliefs catch up). A regime is *stable* if no permanent
switch pays.

* `switch_value_fixed`, `switch_pays_iff_fixed`: if the old reputation lasts exactly `T` periods,
  a fighter's switch pays iff `δ^T (G + D) > D`; `fixed_absorbing`: for `D > 0` there is `T₀`
  beyond which it never pays.
* `switch_value_rate`, `switch_pays_iff_rate`: if beliefs update with probability `ρ` each period,
  a fighter's switch pays iff `δ·ρ·G > (1 - δ)·D`; `rate_absorbing_low_reach`,
  `rate_absorbing_low_patience`: absorbing for `ρ ≤ (1 - δ)D/(δG)` or `δ ≤ D/(D + ρG)`.
* `fair_to_fighter_pays_iff_rate`, `fair_to_fighter_pays_iff_fixed`: the mirror switch pays iff
  `δ·ρ·G < (1 - δ)·D` (resp. `δ^T (G + D) < D`).
* `symmetric_no_hysteresis`: with one updating rate for losing and regaining a name, both regimes
  are stable only on the knife edge `δ·ρ·G = (1 - δ)·D`; `symmetric_exactly_one`: off it, exactly
  one regime is stable. This is the result for symmetric updating; it is not lock-in.
* `two_regimes_iff_rate`, `two_regimes_iff_fixed`: with a rate `ρL` (or lag `TL`) at which a fair
  name is lost and `ρR` (or `TR`) at which a fighter's name is shed, both regimes are stable iff
  `δ·ρR·G ≤ (1 - δ)·D ≤ δ·ρL·G` (resp. `δ^TR (G + D) ≤ D ≤ δ^TL (G + D)`). For `G > 0` and
  `δ > 0` the set of `D` meeting the rate condition is nonempty only if `ρR ≤ ρL`, and has
  positive length iff `ρR < ρL` (`Trust.width_pos_iff`).

## 3. Deterrence benefit in bargaining

* `nash_settlement`: in symmetric Nash bargaining over a transfer `t` with disagreement payoffs
  `dO` (the counterparty) and `dP` (the principal) and `dO + dP ≤ 0`, the transfer
  `t⋆ = (dO - dP)/2` maximises the Nash product.
* `fight_reputation_gain`: if the counterparty's disagreement payoff is `π·X - L₀` and a known
  readiness to fight adds `a` to their cost, the settlement falls by exactly `a/2`.
* `netValue`, `net_value_uniform`: per period, the reputation is worth `m·a/2 - G` net (with `m` disputes a
  period): deterrence minus the net loss from the residual pool.
-/

namespace FortyTwo.Law.Enforcement.Lockin

open Finset

noncomputable section

/-! ### 1. Adverse selection -/

section Finite

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- DEFINITION. The contractors who accept expected net pay `w`. -/
def pool (u : ι → ℝ) (w : ℝ) : Finset ι := univ.filter fun i => u i ≤ w

/-- DEFINITION. Average quality of a set of contractors. -/
def avgQ (q : ι → ℝ) (S : Finset ι) : ℝ := (∑ i ∈ S, q i) / S.card

omit [Fintype ι] in
/-- PROVED (lemma). Adding members whose quality is at least everyone's already there does not
lower the average. -/
lemma avg_le_of_superset {q : ι → ℝ} {S T : Finset ι} (hST : S ⊆ T) (hS : S.Nonempty)
    (hq : ∀ x ∈ S, ∀ y ∈ T \ S, q x ≤ q y) : avgQ q S ≤ avgQ q T := by
  have hSc : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have hTc : (0 : ℝ) < T.card := by exact_mod_cast (hS.mono hST).card_pos
  set a := avgQ q S
  have hya : ∀ y ∈ T \ S, a ≤ q y := by
    intro y hy
    show (∑ i ∈ S, q i) / S.card ≤ q y
    rw [div_le_iff₀ hSc]
    calc ∑ i ∈ S, q i ≤ ∑ _i ∈ S, q y := sum_le_sum fun x hx => hq x hx y hy
      _ = q y * S.card := by simp [mul_comm]
  have hsum : ∑ i ∈ T, q i = ∑ i ∈ S, q i + ∑ i ∈ T \ S, q i := by
    rw [← sum_sdiff hST, add_comm]
  have hcard : (T.card : ℝ) = S.card + (T \ S).card := by
    rw [← Nat.cast_add, ← card_sdiff_add_card_eq_card hST, add_comm]
  have hSa : ∑ i ∈ S, q i = a * S.card := by
    show _ = (∑ i ∈ S, q i) / S.card * S.card
    field_simp
  have hrest : a * (T \ S).card ≤ ∑ i ∈ T \ S, q i := by
    calc a * (T \ S).card = ∑ _i ∈ T \ S, a := by simp [mul_comm]
      _ ≤ _ := sum_le_sum hya
  show a ≤ (∑ i ∈ T, q i) / T.card
  rw [le_div_iff₀ hTc, hsum, hcard, hSa]
  nlinarith

omit [Fintype ι] in
/-- PROVED (lemma). Strict version: if moreover some added member is strictly above everyone in
`S`, the average strictly rises. -/
lemma avg_lt_of_superset {q : ι → ℝ} {S T : Finset ι} (hST : S ⊆ T) (hS : S.Nonempty)
    (hq : ∀ x ∈ S, ∀ y ∈ T \ S, q x ≤ q y) {j : ι} (hj : j ∈ T \ S) (hjs : ∀ x ∈ S, q x < q j) :
    avgQ q S < avgQ q T := by
  have hSc : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have hTc : (0 : ℝ) < T.card := by exact_mod_cast (hS.mono hST).card_pos
  set a := avgQ q S
  have hSa : ∑ i ∈ S, q i = a * S.card := by
    show _ = (∑ i ∈ S, q i) / S.card * S.card
    field_simp
  have hya : ∀ y ∈ T \ S, a ≤ q y := by
    intro y hy
    show (∑ i ∈ S, q i) / S.card ≤ q y
    rw [div_le_iff₀ hSc]
    calc ∑ i ∈ S, q i ≤ ∑ _i ∈ S, q y := sum_le_sum fun x hx => hq x hx y hy
      _ = q y * S.card := by simp [mul_comm]
  have hja : a < q j := by
    show (∑ i ∈ S, q i) / S.card < q j
    rw [div_lt_iff₀ hSc]
    calc ∑ i ∈ S, q i < ∑ _i ∈ S, q j := sum_lt_sum_of_nonempty hS fun x hx => hjs x hx
      _ = q j * S.card := by simp [mul_comm]
  have hsum : ∑ i ∈ T, q i = ∑ i ∈ S, q i + ∑ i ∈ T \ S, q i := by
    rw [← sum_sdiff hST, add_comm]
  have hcard : (T.card : ℝ) = S.card + (T \ S).card := by
    rw [← Nat.cast_add, ← card_sdiff_add_card_eq_card hST, add_comm]
  have hrest : a * (T \ S).card < ∑ i ∈ T \ S, q i := by
    calc a * (T \ S).card = ∑ _i ∈ T \ S, a := by simp [mul_comm]
      _ < _ := sum_lt_sum hya ⟨j, hj, hja⟩
  show a < (∑ i ∈ T, q i) / T.card
  rw [lt_div_iff₀ hTc, hsum, hcard, hSa]
  nlinarith

/-- **PROVED. A known underpayer's pool has lower average quality.** If quality is an increasing
function `Q` of the outside option and `w' ≤ w` with someone accepting `w'`, then the pool at `w'`
has average quality at most that of the pool at `w`. -/
theorem pool_avg_mono {u : ι → ℝ} {Q : ℝ → ℝ} (hQ : Monotone Q) {w w' : ℝ} (hw : w' ≤ w)
    (hne : (pool u w').Nonempty) :
    avgQ (fun i => Q (u i)) (pool u w') ≤ avgQ (fun i => Q (u i)) (pool u w) := by
  apply avg_le_of_superset _ hne
  · intro x hx y hy
    simp only [pool, mem_sdiff, mem_filter, mem_univ, true_and, not_le] at hx hy
    exact hQ (hx.trans hy.2.le)
  · intro x hx
    simp only [pool, mem_filter, mem_univ, true_and] at hx ⊢
    exact hx.trans hw

/-- **PROVED. Strictly lower when quality is strictly increasing and a contractor is lost.** If
some contractor `j` has `w' < u j ≤ w`, the pool at `w'` has strictly lower average quality. -/
theorem pool_avg_strictMono {u : ι → ℝ} {Q : ℝ → ℝ} (hQ : StrictMono Q) {w w' : ℝ}
    (hne : (pool u w').Nonempty) {j : ι} (hj1 : w' < u j) (hj2 : u j ≤ w) :
    avgQ (fun i => Q (u i)) (pool u w') < avgQ (fun i => Q (u i)) (pool u w) := by
  have hsub : pool u w' ⊆ pool u w := by
    intro x hx
    simp only [pool, mem_filter, mem_univ, true_and] at hx ⊢
    exact hx.trans (hj1.le.trans hj2)
  refine avg_lt_of_superset (j := j) hsub hne ?_ ?_ ?_
  · intro x hx y hy
    simp only [pool, mem_sdiff, mem_filter, mem_univ, true_and, not_le] at hx hy
    exact hQ.monotone (hx.trans hy.2.le)
  · simp only [pool, mem_sdiff, mem_filter, mem_univ, true_and, not_le]
    exact ⟨hj2, hj1⟩
  · intro x hx
    simp only [pool, mem_filter, mem_univ, true_and] at hx
    exact hQ (hx.trans_lt hj1)

end Finite

/-- DEFINITION. Average quality of the pool `[0, w]` when quality is `q₀ + κ·u` and outside options
are uniform. -/
def uniformQ (q₀ κ w : ℝ) : ℝ := (1 / w) * ∫ u in (0 : ℝ)..w, (q₀ + κ * u)

/-- **PROVED. The exact pool quality.** For `w > 0`, the average quality of contractors with
outside option in `[0, w]` is `q₀ + κ·w/2`. -/
theorem uniform_pool_quality {q₀ κ w : ℝ} (hw : 0 < w) : uniformQ q₀ κ w = q₀ + κ * w / 2 := by
  have hc : IntervalIntegrable (fun _ : ℝ => q₀) MeasureTheory.volume 0 w :=
    continuous_const.intervalIntegrable _ _
  have hl : IntervalIntegrable (fun u : ℝ => κ * u) MeasureTheory.volume 0 w :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  rw [uniformQ, intervalIntegral.integral_add hc hl, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_id]
  field_simp
  simp
  ring

/-- **ILLUSTRATION (algebra). Being a known underpayer pays iff the discount exceeds the quality loss.**
Per hire the principal gets `θ·Q(w) - w`. -/
theorem underpay_profitable_iff (Q : ℝ → ℝ) (θ P D : ℝ) :
    θ * Q P - P < θ * Q (P - D) - (P - D) ↔ θ * (Q P - Q (P - D)) < D := by
  constructor <;> intro h <;> linarith

/-- **PROVED. In the uniform–linear case, being a known underpayer pays iff `θ·κ < 2`,** for any
discount `0 < D < P`, whatever its size. -/
theorem uniform_underpay_iff {q₀ κ θ P D : ℝ} (hD : 0 < D) (hDP : D < P) :
    θ * uniformQ q₀ κ P - P < θ * uniformQ q₀ κ (P - D) - (P - D) ↔ θ * κ < 2 := by
  rw [underpay_profitable_iff, uniform_pool_quality (by linarith),
    uniform_pool_quality (by linarith)]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

/-! ### 2. Two regimes and lock-in -/

/-- DEFINITION. Discounted value of a payoff stream. -/
def dval (δ : ℝ) (x : ℕ → ℝ) : ℝ := ∑' t, δ ^ t * x t

/-- DEFINITION. Switching with the old reputation lasting exactly `T` periods. -/
def switchFixed (πN πF D : ℝ) (T : ℕ) : ℕ → ℝ := fun t => if t < T then πF - D else πN

lemma dval_const {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (c : ℝ) :
    dval δ (fun _ => c) = c / (1 - δ) := by
  rw [dval, tsum_mul_right, tsum_geometric_of_lt_one hδ0 hδ1, div_eq_inv_mul]

/-- **PROVED. Value of switching when the old reputation lasts `T` periods:**
`πN/(1 - δ) - (πN - πF + D)(1 - δ^T)/(1 - δ)`. -/
theorem switch_value_fixed {πN πF D δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (T : ℕ) :
    dval δ (switchFixed πN πF D T) = πN / (1 - δ) - (πN - πF + D) * (1 - δ ^ T) / (1 - δ) := by
  set c := πN - πF + D
  have hsplit : (fun t => δ ^ t * switchFixed πN πF D T t) =
      fun t => δ ^ t * πN - (if t < T then c * δ ^ t else 0) := by
    funext t
    unfold switchFixed
    split_ifs <;> ring
  have hfin : ∀ t ∉ range T, (if t < T then c * δ ^ t else 0) = 0 := by
    intro t ht
    simp only [mem_range] at ht
    simp [ht]
  have hs1 : Summable fun t : ℕ => δ ^ t * πN :=
    (summable_geometric_of_lt_one hδ0 hδ1).mul_right πN
  have hs2 : Summable fun t : ℕ => if t < T then c * δ ^ t else 0 :=
    summable_of_ne_finset_zero hfin
  rw [dval, hsplit, hs1.tsum_sub hs2, tsum_eq_sum hfin, tsum_mul_right,
    tsum_geometric_of_lt_one hδ0 hδ1]
  have hsum : ∑ t ∈ range T, (if t < T then c * δ ^ t else 0) = c * ∑ t ∈ range T, δ ^ t := by
    rw [mul_sum]
    exact sum_congr rfl fun t ht => by simp [mem_range.1 ht]
  rw [hsum, geom_sum_eq (by linarith : δ ≠ 1)]
  have h1 : (1 : ℝ) - δ ≠ 0 := by linarith
  have h2 : δ - 1 ≠ 0 := by linarith
  field_simp
  ring

/-- **PROVED. With a `T`-period memory, a fighter's permanent switch to full pay
pays iff `δ^T (G + D) > D`,** where
`G = πN - πF`. -/
theorem switch_pays_iff_fixed {πN πF D δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (T : ℕ) :
    dval δ (fun _ => πF) < dval δ (switchFixed πN πF D T) ↔ D < δ ^ T * (πN - πF + D) := by
  rw [switch_value_fixed hδ0 hδ1, dval_const hδ0 hδ1, div_sub_div_same,
    div_lt_div_iff_of_pos_right (by linarith)]
  constructor <;> intro h <;> linarith

/-- **PROVED. Long memory locks the fighter in.** For `D > 0` and `0 ≤ δ < 1` there is `T₀` such
that, whenever the old reputation lasts `T ≥ T₀` periods, switching does not pay. -/
theorem fixed_absorbing {πN πF D δ : ℝ} (hD : 0 < D) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    ∃ T₀ : ℕ, ∀ T, T₀ ≤ T → ¬ dval δ (fun _ => πF) < dval δ (switchFixed πN πF D T) := by
  set c := πN - πF + D
  rcases le_or_gt c 0 with hc | hc
  · refine ⟨0, fun T _ => ?_⟩
    rw [switch_pays_iff_fixed hδ0 hδ1, not_lt]
    have : δ ^ T * c ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hδ0 T) hc
    linarith
  · obtain ⟨T₀, hT₀⟩ := exists_pow_lt_of_lt_one (div_pos hD hc) hδ1
    refine ⟨T₀, fun T hT => ?_⟩
    rw [switch_pays_iff_fixed hδ0 hδ1, not_lt]
    have : δ ^ T ≤ δ ^ T₀ := pow_le_pow_of_le_one hδ0 hδ1.le hT
    have : δ ^ T < D / c := this.trans_lt hT₀
    rw [lt_div_iff₀ hc] at this
    linarith

/-- DEFINITION. Switching when beliefs update with probability `ρ` each period: expected payoff
in period `t` (old beliefs still held with probability `(1 - ρ)^t`). -/
def switchRate (πN πF D ρ : ℝ) : ℕ → ℝ :=
  fun t => (1 - ρ) ^ t * (πF - D) + (1 - (1 - ρ) ^ t) * πN

/-- **PROVED. Value of switching under belief updating at rate `ρ`:**
`πN/(1 - δ) - (πN - πF + D)/(1 - δ(1 - ρ))`. -/
theorem switch_value_rate {πN πF D ρ δ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hδ0 : 0 ≤ δ)
    (hδ1 : δ < 1) :
    dval δ (switchRate πN πF D ρ) = πN / (1 - δ) - (πN - πF + D) / (1 - δ * (1 - ρ)) := by
  have hq0 : 0 ≤ δ * (1 - ρ) := mul_nonneg hδ0 (by linarith)
  have hq1 : δ * (1 - ρ) < 1 := by nlinarith
  have hsplit : (fun t => δ ^ t * switchRate πN πF D ρ t) =
      fun t => δ ^ t * πN - (πN - πF + D) * (δ * (1 - ρ)) ^ t := by
    funext t
    unfold switchRate
    rw [mul_pow]
    ring
  have hs1 : Summable fun t : ℕ => δ ^ t * πN :=
    (summable_geometric_of_lt_one hδ0 hδ1).mul_right πN
  have hs2 : Summable fun t : ℕ => (πN - πF + D) * (δ * (1 - ρ)) ^ t :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left _
  rw [dval, hsplit, hs1.tsum_sub hs2, tsum_mul_right, tsum_mul_left,
    tsum_geometric_of_lt_one hδ0 hδ1, tsum_geometric_of_lt_one hq0 hq1]
  rw [div_eq_inv_mul, div_eq_mul_inv]

/-- **PROVED. With belief updating at rate `ρ`, a fighter's permanent switch to full pay
pays iff `δ·ρ·G > (1 - δ)·D`,** where
`G = πN - πF`. -/
theorem switch_pays_iff_rate {πN πF D ρ δ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hδ0 : 0 ≤ δ)
    (hδ1 : δ < 1) :
    dval δ (fun _ => πF) < dval δ (switchRate πN πF D ρ) ↔ (1 - δ) * D < δ * ρ * (πN - πF) := by
  rw [switch_value_rate hρ0 hρ1 hδ0 hδ1, dval_const hδ0 hδ1]
  have h1 : 0 < 1 - δ := by linarith
  have h2 : 0 < 1 - δ * (1 - ρ) := by nlinarith
  rw [lt_sub_iff_add_lt, ← lt_sub_iff_add_lt', div_sub_div_same, div_lt_div_iff₀ h2 h1]
  constructor <;> intro h <;> nlinarith

/-- **PROVED. Lock-in at low reach.** With `G = πN - πF > 0` (the fair regime is better in the
long run), `D ≥ 0`, `0 < δ < 1`, `0 ≤ ρ ≤ (1 - δ)D/(δG)`: switching does not pay. -/
theorem rate_absorbing_low_reach {πN πF D ρ δ : ℝ} (hG : 0 < πN - πF) (hρ0 : 0 ≤ ρ)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hρ : ρ ≤ (1 - δ) * D / (δ * (πN - πF))) (hρ1 : ρ ≤ 1) :
    ¬ dval δ (fun _ => πF) < dval δ (switchRate πN πF D ρ) := by
  rw [switch_pays_iff_rate hρ0 hρ1 hδ0.le hδ1, not_lt]
  rw [le_div_iff₀ (by positivity)] at hρ
  linarith

/-- **PROVED. Lock-in at low patience.** With `D ≥ 0`, `0 ≤ ρ ≤ 1`, `πN - πF ≥ 0`,
`D + ρ(πN - πF) > 0` and `0 ≤ δ ≤ D/(D + ρ(πN - πF))`: switching does not pay. -/
theorem rate_absorbing_low_patience {πN πF D ρ δ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hδ0 : 0 ≤ δ)
    (hδ1 : δ < 1) (hpos : 0 < D + ρ * (πN - πF)) (hδ : δ ≤ D / (D + ρ * (πN - πF))) :
    ¬ dval δ (fun _ => πF) < dval δ (switchRate πN πF D ρ) := by
  rw [switch_pays_iff_rate hρ0 hρ1 hδ0 hδ1, not_lt]
  rw [le_div_iff₀ hpos] at hδ
  linarith

/-- **PROVED. The mirror switch, fixed lag.** A fair payer who switches permanently to
underpaying, while contractors keep believing them fair for `T` periods (full pool at pay
`P - D`, payoff `πN + D`), gains iff `δ^T (G + D) < D`. -/
theorem fair_to_fighter_pays_iff_fixed {πN πF D δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (T : ℕ) :
    dval δ (fun _ => πN) < dval δ (switchFixed πF πN (-D) T) ↔ δ ^ T * (πN - πF + D) < D := by
  rw [switch_pays_iff_fixed hδ0 hδ1]
  have e : δ ^ T * (πF - πN + -D) = -(δ ^ T * (πN - πF + D)) := by ring
  rw [e]
  constructor <;> intro h <;> linarith

/-- **PROVED. The mirror switch, updating at rate `ρ`.** A fair payer's permanent switch to
underpaying gains iff `δ·ρ·G < (1 - δ)·D`. -/
theorem fair_to_fighter_pays_iff_rate {πN πF D ρ δ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    dval δ (fun _ => πN) < dval δ (switchRate πF πN (-D) ρ) ↔
      δ * ρ * (πN - πF) < (1 - δ) * D := by
  rw [switch_pays_iff_rate hρ0 hρ1 hδ0 hδ1]
  have e : δ * ρ * (πF - πN) = -(δ * ρ * (πN - πF)) := by ring
  rw [e]
  constructor <;> intro h <;> linarith

/-- **PROVED. With symmetric updating there is no hysteresis.** If a fair name is lost and a
fighter's name is shed at the same rate `ρ`, both regimes are stable (no permanent switch pays from
either) iff `δ·ρ·G = (1 - δ)·D`. Off that knife edge exactly one is stable:
`symmetric_exactly_one`. -/
theorem symmetric_no_hysteresis {πN πF D ρ δ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hδ0 : 0 ≤ δ)
    (hδ1 : δ < 1) :
    (¬ dval δ (fun _ => πN) < dval δ (switchRate πF πN (-D) ρ) ∧
        ¬ dval δ (fun _ => πF) < dval δ (switchRate πN πF D ρ)) ↔
      δ * ρ * (πN - πF) = (1 - δ) * D := by
  rw [fair_to_fighter_pays_iff_rate hρ0 hρ1 hδ0 hδ1, switch_pays_iff_rate hρ0 hρ1 hδ0 hδ1,
    not_lt, not_lt]
  constructor
  · rintro ⟨h1, h2⟩; linarith
  · intro h; exact ⟨h.ge, h.le⟩

/-- **PROVED. Off the knife edge exactly one regime is stable.** With symmetric updating at rate
`ρ` and `δ·ρ·G ≠ (1 - δ)·D`, the fair regime is stable (no permanent switch to underpaying pays)
iff the fighter regime is not (a fighter's permanent switch to full pay pays). -/
theorem symmetric_exactly_one {πN πF D ρ δ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hδ0 : 0 ≤ δ)
    (hδ1 : δ < 1) (hne : δ * ρ * (πN - πF) ≠ (1 - δ) * D) :
    ¬ dval δ (fun _ => πN) < dval δ (switchRate πF πN (-D) ρ) ↔
      dval δ (fun _ => πF) < dval δ (switchRate πN πF D ρ) := by
  rw [fair_to_fighter_pays_iff_rate hρ0 hρ1 hδ0 hδ1, switch_pays_iff_rate hρ0 hρ1 hδ0 hδ1, not_lt]
  constructor
  · intro h; exact lt_of_le_of_ne h (Ne.symm hne)
  · intro h; exact h.le

/-- **PROVED. When both regimes are stable, with separate rates for losing and shedding a name.**
With a rate `ρL` at which a fair payer who starts underpaying loses the fair name and a rate `ρR` at which a
fighter who starts paying sheds the fighter's name, both regimes are stable iff
`δ·ρR·G ≤ (1 - δ)·D ≤ δ·ρL·G`. -/
theorem two_regimes_iff_rate {πN πF D ρL ρR δ : ℝ} (hL0 : 0 ≤ ρL) (hL1 : ρL ≤ 1) (hR0 : 0 ≤ ρR)
    (hR1 : ρR ≤ 1) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    (¬ dval δ (fun _ => πN) < dval δ (switchRate πF πN (-D) ρL) ∧
        ¬ dval δ (fun _ => πF) < dval δ (switchRate πN πF D ρR)) ↔
      δ * ρR * (πN - πF) ≤ (1 - δ) * D ∧ (1 - δ) * D ≤ δ * ρL * (πN - πF) := by
  rw [fair_to_fighter_pays_iff_rate hL0 hL1 hδ0 hδ1, switch_pays_iff_rate hR0 hR1 hδ0 hδ1,
    not_lt, not_lt]
  exact and_comm

/-- **PROVED. Two stable regimes with fixed lags.** With a lag `TL` before a fair name is lost and
`TR` before a fighter's name is shed, both regimes are stable iff
`δ^TR (G + D) ≤ D ≤ δ^TL (G + D)`. -/
theorem two_regimes_iff_fixed {πN πF D δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (TL TR : ℕ) :
    (¬ dval δ (fun _ => πN) < dval δ (switchFixed πF πN (-D) TL) ∧
        ¬ dval δ (fun _ => πF) < dval δ (switchFixed πN πF D TR)) ↔
      δ ^ TR * (πN - πF + D) ≤ D ∧ D ≤ δ ^ TL * (πN - πF + D) := by
  rw [fair_to_fighter_pays_iff_fixed hδ0 hδ1, switch_pays_iff_fixed hδ0 hδ1, not_lt, not_lt]
  exact and_comm

/-! ### 3. Deterrence benefit in bargaining -/

/-- **PROVED. Symmetric Nash bargaining.** With disagreement payoffs `dO` (counterparty, who
receives the transfer `t`) and `dP` (principal, who pays it), and `dO + dP ≤ 0` (agreement saves
the cost of a fight), `t⋆ = (dO - dP)/2` is individually rational for both and maximises the Nash
product `(t - dO)(-t - dP)`. -/
theorem nash_settlement {dO dP : ℝ} (hgain : dO + dP ≤ 0) :
    dO ≤ (dO - dP) / 2 ∧ dP ≤ -((dO - dP) / 2) ∧
      ∀ t, (t - dO) * (-t - dP) ≤ ((dO - dP) / 2 - dO) * (-((dO - dP) / 2) - dP) := by
  refine ⟨by linarith, by linarith, fun t => ?_⟩
  nlinarith [sq_nonneg (t - (dO - dP) / 2)]

/-- **ILLUSTRATION (algebra). What a reputation for fighting gains in each dispute.** If the counterparty's
disagreement payoff is `π·X - L₀` and a known readiness to fight adds `a` to their cost, the Nash
settlement falls by exactly `a/2`. -/
theorem fight_reputation_gain (π X L₀ dP a : ℝ) :
    ((π * X - L₀) - dP) / 2 - ((π * X - (L₀ + a)) - dP) / 2 = a / 2 := by ring

/-- DEFINITION. Net per-period value of the reputation: deterrence over `m` disputes minus the net
loss `G = πN - πF` from facing the residual pool. -/
def netValue (m a πN πF : ℝ) : ℝ := m * (a / 2) - (πN - πF)

/-- **PROVED. Net value in the uniform–linear case:** `m·a/2 + D·(1 - θκ/2)`. -/
theorem net_value_uniform {q₀ κ θ P D m a : ℝ} (hD : 0 ≤ D) (hDP : D < P) :
    netValue m a (θ * uniformQ q₀ κ P - P) (θ * uniformQ q₀ κ (P - D) - (P - D)) =
      m * (a / 2) + D * (1 - θ * κ / 2) := by
  rw [netValue, uniform_pool_quality (by linarith), uniform_pool_quality (by linarith)]
  ring

end

end FortyTwo.Law.Enforcement.Lockin
