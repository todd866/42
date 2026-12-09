/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Anthro.Power.ReverseDominance
import Mathlib.Tactic

/-!
# The bachelor-threat hypothesis: one-male units aggregate into bands

The hypothesis (see `docs/MULTILEVEL.md` for sources): the heads of one-male units (OMUs)
gain by forming a band because they defend one another's units against groups of unattached
men (bachelor groups); the price is feeding competition among the aggregated units. Every actor
below is an individual person, a unit head; a band is a set of units, not an agent. The
hypothesis comes from studies of non-human primates; its premises are not shown to hold for any
human society (THESIS).
The hypothesis (see `docs/MULTILEVEL.md` for sources): leader males of one-male units (OMUs)
gain by forming a band because leaders defend one another's units against all-male bachelor
groups; the price is feeding competition among the aggregated units. Every actor below is an
individual leader male; a band is a set of units, not an agent.

## Model A: diluted takeover risk (DEFINITION, a stated model)

A leader values his unit at `V`. Bachelor pressure `ρ` is the per-season takeover probability
of a lone unit; in a band of `k` units collective defence and dilution cut it to `ρ / k`.
Each additional unit in the band costs every leader `c` in feeding competition. His payoff in a
band of `k` units is `leaderPayoff V ρ c k = V (1 - ρ/k) - c (k - 1)`.

* `aggregation_gain_iff_general` (DEFINITION, restated): for any risk schedule `r`, the band of
  `k` beats the lone unit iff the risk reduction `V (r 1 - r k)` exceeds the feeding cost
  `c (k - 1)`. This is the verbal hypothesis written as an inequality.
* `aggregation_gain_iff` (PROVED): in Model A, for `k ≥ 2`, the band of `k` beats the lone
  unit iff `c k < V ρ`.
* `optimal_band_size_iff` (PROVED): for `V ρ ≥ 0`, `c > 0`, a band size `k ≥ 1` maximises the
  leader's payoff over all band sizes `m ≥ 1` iff `c (k-1) k ≤ V ρ ≤ c k (k+1)`.
* `optSize_isOptimal` (PROVED): `optSize (V ρ / c)`, the least `k ≥ 1` with
  `V ρ / c ≤ k (k+1)`, is such a maximiser; `optSize_mono` (PROVED): the optimal band size is
  weakly increasing in bachelor pressure `ρ` and unit value `V` and weakly decreasing in
  feeding cost `c` (`optimal_band_size_mono_pressure`, `optimal_band_size_antitone_cost`).

The integer optimum is the one proved; the continuous approximation `√(Vρ/c)` is not used.

## Model B: coalitional defence (uses `Anthro.Power.ReverseDominance`)

A bachelor group of strength `E ≥ 0` attacks; each leader has strength `e > 0`; strengths add.
The band repels the attack iff `ReverseDominance.Winning E e k`, i.e. iff
`ReverseDominance.kmin E e ≤ k` (`ReverseDominance.additive_winning_iff`). A repelled attack
keeps the unit (`V`), a successful one loses it.

* `coalition_aggregation_iff` (PROVED): if a lone leader loses (`e ≤ E`), a band of `k ≥ 1`
  beats the lone unit iff `kmin E e ≤ k` and `c (k-1) < V`.
* `coalition_optimal_size` (PROVED): if `c (kmin - 1) < V` then `kmin E e` is an optimal band
  size; `kmin_mono_bachelor_strength` (PROVED): the minimal protective band grows weakly with
  bachelor strength.

Whether real leader males face either schedule is THESIS; the comparative prediction is in
`docs/MULTILEVEL.md`.
-/

namespace Anthro.Multilevel.BachelorThreat

noncomputable section

open Unification.Anthro.Power.ReverseDominance

/-! ## A benefit diluted over `k` against a linear cost: the integer optimum -/

/-- DEFINITION. The size-dependent part of the cost of a band of `k`: a benefit `B` diluted
as `B / k` plus a linear cost `c k`. Minimising it maximises `const - dilutionCost`. -/
def dilutionCost (B c : ℝ) (k : ℕ) : ℝ := B / k + c * k

/-- PROVED (identity). For positive sizes, `f m - f k = (m - k)(c m k - B) / (m k)`. -/
theorem dilutionCost_sub (B c : ℝ) {k m : ℕ} (hk : 0 < k) (hm : 0 < m) :
    dilutionCost B c m - dilutionCost B c k =
      ((m : ℝ) - k) * (c * m * k - B) / (m * k) := by
  unfold dilutionCost
  have hk' : (k : ℝ) ≠ 0 := by positivity
  have hm' : (m : ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-- DEFINITION. `k ≥ 1` minimises `dilutionCost B c` over all sizes `m ≥ 1`. -/
def IsOptimal (B c : ℝ) (k : ℕ) : Prop :=
  1 ≤ k ∧ ∀ m : ℕ, 1 ≤ m → dilutionCost B c k ≤ dilutionCost B c m

/-- PROVED. **Integer optimum.** For `B ≥ 0` and `c ≥ 0`, a size `k ≥ 1` is optimal iff
`c (k-1) k ≤ B ≤ c k (k+1)`. -/
theorem isOptimal_iff {B c : ℝ} (hB : 0 ≤ B) (hc : 0 ≤ c) {k : ℕ} (hk : 1 ≤ k) :
    IsOptimal B c k ↔ c * ((k : ℝ) - 1) * k ≤ B ∧ B ≤ c * k * (k + 1) := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  constructor
  · rintro ⟨-, hopt⟩
    constructor
    · rcases Nat.lt_or_ge 1 k with h2 | h1
      · have hm := hopt (k - 1) (by omega)
        have hsub := dilutionCost_sub B c (k := k - 1) (m := k) (by omega) (by omega)
        have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        rw [hcast] at hsub
        have hden : (0 : ℝ) < k * ((k : ℝ) - 1) := by
          have : (1 : ℝ) < k := by exact_mod_cast h2
          nlinarith
        have hnum : ((k : ℝ) - ((k : ℝ) - 1)) * (c * k * ((k : ℝ) - 1) - B) ≤ 0 := by
          have h0 : dilutionCost B c k - dilutionCost B c (k - 1) ≤ 0 := by linarith
          rw [hsub] at h0
          by_contra hneg
          push Not at hneg
          linarith [div_pos hneg hden]
        have hone : (k : ℝ) - ((k : ℝ) - 1) = 1 := by ring
        rw [hone, one_mul] at hnum
        linarith
      · have : k = 1 := le_antisymm h1 hk
        subst this
        simp [hB]
    · have hm := hopt (k + 1) (by omega)
      have hsub := dilutionCost_sub B c (k := k) (m := k + 1) (by omega) (by omega)
      push_cast at hsub
      have hden : (0 : ℝ) < ((k : ℝ) + 1) * k := by positivity
      have h0 : 0 ≤ dilutionCost B c (k + 1) - dilutionCost B c k := by linarith
      rw [hsub] at h0
      have hnum : 0 ≤ ((k : ℝ) + 1 - k) * (c * ((k : ℝ) + 1) * k - B) := by
        by_contra hneg
        push Not at hneg
        linarith [div_neg_of_neg_of_pos hneg hden]
      nlinarith
  · rintro ⟨hlo, hhi⟩
    refine ⟨hk, fun m hm => ?_⟩
    have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
    have hsub := dilutionCost_sub B c (k := k) (m := m) (by omega) (by omega)
    suffices 0 ≤ dilutionCost B c m - dilutionCost B c k by linarith
    rw [hsub]
    apply div_nonneg _ (by positivity)
    rcases lt_trichotomy m k with hlt | heq | hgt
    · have hmk : (m : ℝ) ≤ (k : ℝ) - 1 := by
        have : ((m + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.succ_le_of_lt hlt
        push_cast at this
        linarith
      have h1 : (m : ℝ) - k ≤ 0 := by linarith
      have h2 : c * m * k - B ≤ 0 := by
        have : c * m * k ≤ c * ((k : ℝ) - 1) * k := by
          apply mul_le_mul_of_nonneg_right _ hkpos.le
          exact mul_le_mul_of_nonneg_left hmk hc
        linarith
      exact mul_nonneg_of_nonpos_of_nonpos h1 h2
    · subst heq; simp
    · have hmk : (k : ℝ) + 1 ≤ m := by
        have : ((k + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.succ_le_of_lt hgt
        push_cast at this
        exact this
      have h1 : 0 ≤ (m : ℝ) - k := by linarith
      have h2 : 0 ≤ c * m * k - B := by
        have : c * k * (k + 1) ≤ c * m * k := by
          have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmk hc) hkpos.le
          nlinarith [h3]
        linarith
      exact mul_nonneg h1 h2

lemma exists_bracket (R : ℝ) : ∃ k : ℕ, 1 ≤ k ∧ R ≤ (k : ℝ) * (k + 1) := by
  refine ⟨⌈R⌉₊ + 1, by omega, ?_⟩
  have h1 : R ≤ (⌈R⌉₊ : ℝ) := Nat.le_ceil R
  have h0 : (0 : ℝ) ≤ ⌈R⌉₊ := by positivity
  push_cast
  nlinarith

open Classical in
/-- DEFINITION. The least `k ≥ 1` with `R ≤ k (k+1)`; with `R = B / c` it is the optimal size. -/
def optSize (R : ℝ) : ℕ := Nat.find (exists_bracket R)

theorem optSize_spec (R : ℝ) : 1 ≤ optSize R ∧ R ≤ (optSize R : ℝ) * (optSize R + 1) := by
  classical
  unfold optSize
  exact Nat.find_spec (exists_bracket R)

theorem optSize_lower (R : ℝ) (h : 2 ≤ optSize R) :
    ((optSize R : ℝ) - 1) * optSize R < R := by
  classical
  have hmin := Nat.find_min (exists_bracket R) (m := optSize R - 1)
    (by unfold optSize at h ⊢; omega)
  push Not at hmin
  have hcast : ((optSize R - 1 : ℕ) : ℝ) = (optSize R : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have := hmin (by omega)
  rw [hcast] at this
  linarith

/-- PROVED. `optSize` is monotone: a larger benefit-to-cost ratio never lowers the optimum. -/
theorem optSize_mono {R R' : ℝ} (h : R ≤ R') : optSize R ≤ optSize R' := by
  classical
  unfold optSize
  exact Nat.find_mono fun k hk => ⟨hk.1, h.trans hk.2⟩

/-- PROVED. For `B ≥ 0`, `c > 0`, `optSize (B / c)` minimises `dilutionCost B c`. -/
theorem optSize_isOptimal {B c : ℝ} (hB : 0 ≤ B) (hc : 0 < c) :
    IsOptimal B c (optSize (B / c)) := by
  obtain ⟨h1, hhi⟩ := optSize_spec (B / c)
  rw [isOptimal_iff hB hc.le h1]
  set k := optSize (B / c)
  constructor
  · rcases Nat.lt_or_ge 1 k with h2 | h1'
    · have := optSize_lower (B / c) h2
      rw [lt_div_iff₀ hc] at this
      nlinarith
    · have : k = 1 := le_antisymm h1' h1
      rw [this]; simp [hB]
  · rw [div_le_iff₀ hc] at hhi
    nlinarith

/-! ## Model A: diluted takeover risk -/

/-- DEFINITION. Payoff of a leader male in a band of `k` units: unit value `V`, takeover risk
`ρ / k`, feeding cost `c` per other unit. -/
def leaderPayoff (V ρ c : ℝ) (k : ℕ) : ℝ := V * (1 - ρ / k) - c * ((k : ℝ) - 1)

/-- PROVED (identity). The payoff is a constant minus `dilutionCost (V ρ) c`. -/
theorem leaderPayoff_eq (V ρ c : ℝ) (k : ℕ) :
    leaderPayoff V ρ c k = V + c - dilutionCost (V * ρ) c k := by
  unfold leaderPayoff dilutionCost
  ring

/-- DEFINITION (the verbal hypothesis restated). For any takeover-risk schedule `r`, a band of
`k` beats the lone unit iff the risk reduction `V (r 1 - r k)` exceeds `c (k - 1)`. -/
theorem aggregation_gain_iff_general (V c : ℝ) (r : ℕ → ℝ) (k : ℕ) :
    V * (1 - r 1) < V * (1 - r k) - c * ((k : ℝ) - 1) ↔
      c * ((k : ℝ) - 1) < V * (r 1 - r k) := by
  constructor <;> intro h <;> linarith

/-- PROVED. **Bachelor threat, exact condition.** In Model A, for `k ≥ 2`, leaders gain by
aggregating into a band of `k` units iff `c k < V ρ`. -/
theorem aggregation_gain_iff {V ρ c : ℝ} {k : ℕ} (hk : 2 ≤ k) :
    leaderPayoff V ρ c 1 < leaderPayoff V ρ c k ↔ c * k < V * ρ := by
  have hkpos : (0 : ℝ) < k := by positivity
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hdiff : leaderPayoff V ρ c k - leaderPayoff V ρ c 1 =
      ((k : ℝ) - 1) * (V * ρ - c * k) / k := by
    have hk0 : (k : ℝ) ≠ 0 := hkpos.ne'
    unfold leaderPayoff
    push_cast
    field_simp
    ring
  rw [← sub_pos, hdiff, div_pos_iff_of_pos_right hkpos, mul_pos_iff_of_pos_left hk1, sub_pos]

/-- PROVED. **Optimal band size, exact bracket.** With `V ρ ≥ 0` and `c > 0`, `k ≥ 1`
maximises the leader's payoff over all band sizes iff `c (k-1) k ≤ V ρ ≤ c k (k+1)`. -/
theorem optimal_band_size_iff {V ρ c : ℝ} (hVρ : 0 ≤ V * ρ) (hc : 0 < c) {k : ℕ} (hk : 1 ≤ k) :
    (∀ m : ℕ, 1 ≤ m → leaderPayoff V ρ c m ≤ leaderPayoff V ρ c k) ↔
      c * ((k : ℝ) - 1) * k ≤ V * ρ ∧ V * ρ ≤ c * k * (k + 1) := by
  rw [← isOptimal_iff hVρ hc.le hk]
  simp only [IsOptimal, hk, true_and, leaderPayoff_eq]
  exact forall₂_congr fun m _ => by constructor <;> intro h <;> linarith

/-- PROVED. `optSize (V ρ / c)` is an optimal band size. -/
theorem optimal_band_size {V ρ c : ℝ} (hVρ : 0 ≤ V * ρ) (hc : 0 < c) (m : ℕ) (hm : 1 ≤ m) :
    leaderPayoff V ρ c m ≤ leaderPayoff V ρ c (optSize (V * ρ / c)) := by
  have := (optSize_isOptimal hVρ hc).2 m hm
  rw [leaderPayoff_eq, leaderPayoff_eq]
  linarith

/-- PROVED. The optimal band size rises weakly with bachelor pressure. -/
theorem optimal_band_size_mono_pressure {V ρ ρ' c : ℝ} (hV : 0 ≤ V) (hc : 0 < c)
    (hρ : ρ ≤ ρ') : optSize (V * ρ / c) ≤ optSize (V * ρ' / c) :=
  optSize_mono (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hρ hV) hc.le)

/-- PROVED. The optimal band size falls weakly with feeding competition. -/
theorem optimal_band_size_antitone_cost {V ρ c c' : ℝ} (hVρ : 0 ≤ V * ρ) (hc : 0 < c)
    (hcc : c ≤ c') : optSize (V * ρ / c') ≤ optSize (V * ρ / c) :=
  optSize_mono (div_le_div_of_nonneg_left hVρ hc hcc)

/-! ## Model B: coalitional defence against a bachelor group -/

open Classical in
/-- DEFINITION. Payoff of a leader in a band of `k` that faces a bachelor group of strength
`E`, leaders of strength `e`: the unit is kept iff the band wins (`Winning E e k`). -/
def coalitionPayoff (E e V c : ℝ) (k : ℕ) : ℝ :=
  (if Winning E e k then V else 0) - c * ((k : ℝ) - 1)

/-- PROVED. If a lone leader loses to the bachelor group (`e ≤ E`), a band of `k ≥ 1` beats the
lone unit iff it reaches the minimal winning size `kmin E e` and the feeding cost of the band is
below the unit's value. -/
theorem coalition_aggregation_iff {E e V c : ℝ} (hE : 0 ≤ E) (he : 0 < e) (hlone : e ≤ E)
    (hc : 0 ≤ c) {k : ℕ} (hk : 1 ≤ k) :
    coalitionPayoff E e V c 1 < coalitionPayoff E e V c k ↔
      kmin E e ≤ k ∧ c * ((k : ℝ) - 1) < V := by
  have hnot1 : ¬ Winning E e 1 := by unfold Winning; rw [not_lt]; push_cast; linarith
  have hk1 : (0 : ℝ) ≤ (k : ℝ) - 1 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  unfold coalitionPayoff
  rw [if_neg hnot1, ← additive_winning_iff hE he]
  by_cases hw : Winning E e k
  · rw [if_pos hw]
    simp only [Nat.cast_one, sub_self, mul_zero]
    constructor
    · intro h; exact ⟨hw, by linarith⟩
    · rintro ⟨-, h⟩; linarith
  · rw [if_neg hw]
    simp only [Nat.cast_one, sub_self, mul_zero]
    constructor
    · intro h; exfalso; nlinarith [mul_nonneg hc hk1]
    · rintro ⟨h, -⟩; exact absurd h hw

/-- PROVED. If the minimal winning band pays (`c (kmin - 1) < V`), the minimal winning size is an
optimal band size: no band size `k ≥ 1` does better. -/
theorem coalition_optimal_size {E e V c : ℝ} (hE : 0 ≤ E) (he : 0 < e) (hc : 0 ≤ c)
    (hpay : c * ((kmin E e : ℝ) - 1) < V) (k : ℕ) (hk : 1 ≤ k) :
    coalitionPayoff E e V c k ≤ coalitionPayoff E e V c (kmin E e) := by
  have hwin : Winning E e (kmin E e) := (additive_winning_iff hE he _).2 le_rfl
  unfold coalitionPayoff
  rw [if_pos hwin]
  by_cases hw : Winning E e k
  · rw [if_pos hw]
    have hle : kmin E e ≤ k := (additive_winning_iff hE he _).1 hw
    have : (kmin E e : ℝ) ≤ k := by exact_mod_cast hle
    nlinarith [mul_le_mul_of_nonneg_left this hc]
  · rw [if_neg hw]
    have hk1 : (0 : ℝ) ≤ (k : ℝ) - 1 := by
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    nlinarith

/-- PROVED. The minimal protective band grows weakly with the bachelor group's strength. -/
theorem kmin_mono_bachelor_strength {E E' e : ℝ} (he : 0 < e) (hEE : E ≤ E') :
    kmin E e ≤ kmin E' e := by
  unfold kmin
  have := Nat.floor_mono (div_le_div_of_nonneg_right hEE he.le)
  omega

end

end Anthro.Multilevel.BachelorThreat
