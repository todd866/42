/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option linter.unusedSectionVars false

/-!
# Costly signalling: Spence's separating interval and a Grafen-style handicap condition

## Spence, two types
A worker of low or high productivity `y_L < y_H` chooses education `e ≥ 0` at cost `c_t · e`
(marginal cost `c_L` or `c_H`, both positive). The wage schedule `w(e)` lies between `y_L` and
`y_H` (the expected productivity under some belief). A separating equilibrium
(`IsSeparatingEq`) is a pair of education levels and a wage schedule with on-path wages
`w(e_L) = y_L`, `w(e_H) = y_H`, such that neither type gains by any education level.

* `separating_low_zero`: in every separating equilibrium the low type chooses `e_L = 0`.
* `spence_separating_iff`: with `Δ = y_H - y_L`, a separating equilibrium in which the high
  type chooses `e_H` exists iff `Δ / c_L ≤ e_H ≤ Δ / c_H`.
* `spence_exists_iff`: some separating equilibrium exists iff `c_H ≤ c_L` (single crossing in
  the weak form).
* `riley_least_cost`: among separating equilibria the least education for the high type is
  `Δ / c_L`, and it gives the high type its highest separating payoff. (The Riley outcome; the
  refinement argument that selects it, e.g. the Intuitive Criterion, is not formalised.)

## Grafen-style handicap, `k + 1` qualities
Qualities `0 < 1 < … < k` with benefits `w` strictly increasing in quality and marginal signal
costs `c > 0`. A sender of quality `q` chooses a signal `s ≥ 0` at cost `c q · s`; the receiver's
response `r(s)` lies between the lowest and highest benefit. An honest (fully revealing)
equilibrium (`IsHonestEq`) has `r(s q) = w q` for every quality and no profitable deviation
to any signal.

* `honest_exists_iff`: an honest equilibrium exists iff marginal cost is weakly decreasing in
  quality (`Antitone c`).

What is proved is this exact statement: linear costs, benefits depending only on the revealed
quality, and the weak inequality. Grafen's model has general cost and benefit functions and
states the condition for marginal rates; that generality is not formalised.

## References
* M. Spence, *Job market signaling*, Q. J. Econ. 87 (1973), 355–374.
* J. G. Riley, *Informational equilibrium*, Econometrica 47 (1979), 331–359. [verify]
* A. Grafen, *Biological signals as handicaps*, J. Theor. Biol. 144 (1990), 517–546.
* I.-K. Cho & D. M. Kreps, *Signaling games and stable equilibria*, Q. J. Econ. 102 (1987),
  179–221 (Intuitive Criterion; not formalised).
-/

open Finset
open scoped BigOperators

namespace Unification.Signalling.GameTheory.CostlySignals

noncomputable section

/-! ### Spence, two types -/

/-- DEFINITION. A separating equilibrium of the two-type Spence model. -/
def IsSeparatingEq (yL yH cL cH eL eH : ℝ) (w : ℝ → ℝ) : Prop :=
  0 ≤ eL ∧ 0 ≤ eH ∧ (∀ e, yL ≤ w e ∧ w e ≤ yH) ∧ w eL = yL ∧ w eH = yH ∧
    (∀ e, 0 ≤ e → w e - cL * e ≤ yL - cL * eL) ∧
    (∀ e, 0 ≤ e → w e - cH * e ≤ yH - cH * eH)

/-- BRIDGE. In every separating equilibrium the low type gets no education. -/
theorem separating_low_zero {yL yH cL cH eL eH : ℝ} {w : ℝ → ℝ} (hcL : 0 < cL)
    (h : IsSeparatingEq yL yH cL cH eL eH w) : eL = 0 := by
  obtain ⟨heL, -, hrange, -, -, hICL, -⟩ := h
  have := hICL 0 le_rfl
  have := (hrange 0).1
  nlinarith

/-- BRIDGE. With `y_L < y_H` and positive marginal costs, a separating equilibrium with high
education `e_H` exists iff `(y_H - y_L)/c_L ≤ e_H ≤ (y_H - y_L)/c_H`. -/
theorem spence_separating_iff {yL yH cL cH : ℝ} (hy : yL < yH) (hcL : 0 < cL) (hcH : 0 < cH)
    (eH : ℝ) :
    (∃ eL w, IsSeparatingEq yL yH cL cH eL eH w) ↔
      (yH - yL) / cL ≤ eH ∧ eH ≤ (yH - yL) / cH := by
  constructor
  · rintro ⟨eL, w, h⟩
    have h0 := separating_low_zero hcL h
    obtain ⟨-, heH, -, hwL, hwH, hICL, hICH⟩ := h
    subst h0
    have h1 := hICL eH heH
    have h2 := hICH 0 le_rfl
    rw [hwH] at h1
    rw [hwL] at h2
    constructor
    · rw [div_le_iff₀ hcL]; linarith
    · rw [le_div_iff₀ hcH]; linarith
  · rintro ⟨hlo, hhi⟩
    have hlo' : yH - yL ≤ cL * eH := by rw [div_le_iff₀ hcL] at hlo; linarith
    have hhi' : cH * eH ≤ yH - yL := by rw [le_div_iff₀ hcH] at hhi; linarith
    have heH : 0 ≤ eH := le_trans (div_nonneg (by linarith) hcL.le) hlo
    refine ⟨0, fun e => if e = eH then yH else yL, le_rfl, heH, fun e => ?_, ?_, by simp,
      fun e he => ?_, fun e he => ?_⟩
    · dsimp only
      split_ifs <;> constructor <;> linarith
    · have : (0 : ℝ) ≠ eH ∨ eH = 0 := by tauto
      rcases this with hne | h0
      · simp [hne]
      · exfalso
        rw [h0] at hlo'
        linarith
    · dsimp only
      split_ifs with h
      · subst h; linarith
      · nlinarith
    · dsimp only
      split_ifs with h
      · subst h; linarith
      · nlinarith

/-- BRIDGE. Some separating equilibrium exists iff `c_H ≤ c_L`. -/
theorem spence_exists_iff {yL yH cL cH : ℝ} (hy : yL < yH) (hcL : 0 < cL) (hcH : 0 < cH) :
    (∃ eL eH w, IsSeparatingEq yL yH cL cH eL eH w) ↔ cH ≤ cL := by
  constructor
  · rintro ⟨eL, eH, w, h⟩
    obtain ⟨hlo, hhi⟩ := (spence_separating_iff hy hcL hcH eH).mp ⟨eL, w, h⟩
    have := hlo.trans hhi
    rw [div_le_div_iff₀ hcL hcH] at this
    nlinarith
  · intro hc
    obtain ⟨eL, w, h⟩ := (spence_separating_iff hy hcL hcH ((yH - yL) / cL)).mpr ⟨le_rfl,
      div_le_div_of_nonneg_left (by linarith) hcH hc⟩
    exact ⟨eL, _, w, h⟩

/-- BRIDGE. The least-cost (Riley) separating equilibrium: every separating equilibrium has
`e_H ≥ (y_H - y_L)/c_L`, the bound is attained when `c_H ≤ c_L`, and the high type's payoff
`y_H - c_H e_H` is highest there. -/
theorem riley_least_cost {yL yH cL cH : ℝ} (hy : yL < yH) (hcL : 0 < cL) (hcH : 0 < cH)
    (hc : cH ≤ cL) :
    (∃ eL w, IsSeparatingEq yL yH cL cH eL ((yH - yL) / cL) w) ∧
      ∀ eL eH w, IsSeparatingEq yL yH cL cH eL eH w →
        (yH - yL) / cL ≤ eH ∧ yH - cH * eH ≤ yH - cH * ((yH - yL) / cL) := by
  refine ⟨(spence_separating_iff hy hcL hcH _).mpr ⟨le_rfl,
    div_le_div_of_nonneg_left (by linarith) hcH hc⟩, fun eL eH w h => ?_⟩
  have hlo := ((spence_separating_iff hy hcL hcH eH).mp ⟨eL, w, h⟩).1
  exact ⟨hlo, by nlinarith⟩

/-! ### Grafen-style handicap with `k + 1` qualities -/

variable {k : ℕ}

/-- DEFINITION. An honest (fully revealing) equilibrium: nonnegative signals, receiver
response within the range of benefits, on-path response equal to the sender's benefit, and no
quality gains by any signal. -/
def IsHonestEq (w c : Fin (k + 1) → ℝ) (s : Fin (k + 1) → ℝ) (r : ℝ → ℝ) : Prop :=
  (∀ q, 0 ≤ s q) ∧ (∀ x, w 0 ≤ r x ∧ r x ≤ w (Fin.last k)) ∧ (∀ q, r (s q) = w q) ∧
    ∀ q x, 0 ≤ x → r x - c q * x ≤ w q - c q * s q

/-- PROVED. Necessity: if an honest equilibrium exists, marginal cost is weakly decreasing in
quality. -/
theorem antitone_of_honest {w c : Fin (k + 1) → ℝ} (hw : StrictMono w) (hc : ∀ q, 0 < c q)
    {s : Fin (k + 1) → ℝ} {r : ℝ → ℝ} (h : IsHonestEq w c s r) : Antitone c := by
  obtain ⟨hs, -, hon, hIC⟩ := h
  intro i j hij
  rcases hij.lt_or_eq with hlt | rfl
  · have hwij := hw hlt
    have h1 := hIC i (s j) (hs j)
    have h2 := hIC j (s i) (hs i)
    rw [hon] at h1 h2
    have hD : 0 < s j - s i := by
      by_contra hD
      push Not at hD
      nlinarith [hc i]
    nlinarith
  · exact le_rfl

/-- Clamp a natural number into `Fin (k + 1)`. -/
def idx (k m : ℕ) : Fin (k + 1) := ⟨min m k, by omega⟩

/-- Cumulative least-cost signal: `S m = ∑_{l < m} (W (l+1) - W l) / C l`. -/
def S (w c : Fin (k + 1) → ℝ) (m : ℕ) : ℝ :=
  ∑ l ∈ range m, (w (idx k (l + 1)) - w (idx k l)) / c (idx k l)

/-- ILLUSTRATION (unpacks `idx`). Clamping is monotone. -/
theorem idx_mono {m m' : ℕ} (h : m ≤ m') : idx k m ≤ idx k m' := by
  simp only [idx, Fin.mk_le_mk]; omega

/-- ILLUSTRATION (unpacks `idx`). Clamping is the identity below `k`. -/
theorem idx_val {m : ℕ} (h : m ≤ k) : idx k m = ⟨m, by omega⟩ := by
  simp [idx, min_eq_left h]

/-- PROVED. With `w` monotone, `c > 0` and `c` antitone, the two bounds on the cumulative
signal (at clamped indices `idx k ·`) that make every local and global incentive constraint
hold: for `i ≤ j`, `C i (S j - S i) ≥ W j - W i` and `C j (S j - S i) ≤ W j - W i`. -/
theorem S_bounds {w c : Fin (k + 1) → ℝ} (hw : Monotone w) (hc : ∀ q, 0 < c q)
    (hanti : Antitone c) (i : ℕ) :
    ∀ j, i ≤ j →
      w (idx k j) - w (idx k i) ≤ c (idx k i) * (S w c j - S w c i) ∧
        c (idx k j) * (S w c j - S w c i) ≤ w (idx k j) - w (idx k i) := by
  intro j hij
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    obtain ⟨ha, hb⟩ := ih
    have hstep : S w c (j + 1) - S w c i =
        (S w c j - S w c i) + (w (idx k (j + 1)) - w (idx k j)) / c (idx k j) := by
      simp only [S, Finset.sum_range_succ]; ring
    have hΔ : 0 ≤ w (idx k (j + 1)) - w (idx k j) := sub_nonneg.mpr (hw (idx_mono (by omega)))
    have hcj := hc (idx k j)
    have hci := hc (idx k i)
    have hcj1 := hc (idx k (j + 1))
    have hcij : c (idx k j) ≤ c (idx k i) := hanti (idx_mono hij)
    have hcj1j : c (idx k (j + 1)) ≤ c (idx k j) := hanti (idx_mono (by omega))
    have hWij : 0 ≤ w (idx k j) - w (idx k i) := sub_nonneg.mpr (hw (idx_mono hij))
    have hSnn : 0 ≤ S w c j - S w c i := by
      by_contra hneg
      push Not at hneg
      nlinarith
    set Δ := w (idx k (j + 1)) - w (idx k j)
    have hq : Δ ≤ c (idx k i) * (Δ / c (idx k j)) := by
      rw [mul_div_assoc', le_div_iff₀ hcj]; nlinarith
    have hq' : c (idx k (j + 1)) * (Δ / c (idx k j)) ≤ Δ := by
      rw [mul_div_assoc', div_le_iff₀ hcj]; nlinarith
    rw [hstep]
    constructor
    · have : w (idx k (j + 1)) - w (idx k i) = (w (idx k j) - w (idx k i)) + Δ := by
        simp only [Δ]; ring
      rw [this, mul_add]
      linarith
    · have : w (idx k (j + 1)) - w (idx k i) = (w (idx k j) - w (idx k i)) + Δ := by
        simp only [Δ]; ring
      rw [this, mul_add]
      have : c (idx k (j + 1)) * (S w c j - S w c i) ≤ c (idx k j) * (S w c j - S w c i) :=
        mul_le_mul_of_nonneg_right hcj1j hSnn
      linarith

/-- PROVED. With benefits strictly increasing and marginal costs positive, an honest
(fully revealing) equilibrium exists iff marginal cost is weakly decreasing in quality. -/
theorem honest_exists_iff {w c : Fin (k + 1) → ℝ} (hw : StrictMono w) (hc : ∀ q, 0 < c q) :
    (∃ s r, IsHonestEq w c s r) ↔ Antitone c := by
  constructor
  · rintro ⟨s, r, h⟩
    exact antitone_of_honest hw hc h
  · intro hanti
    classical
    set s : Fin (k + 1) → ℝ := fun q => S w c q.val with hs_def
    have hidx : ∀ q : Fin (k + 1), idx k q.val = q := fun q => by
      rw [idx_val (Nat.lt_succ_iff.mp q.isLt)]
    -- Pairwise incentive constraints on the path.
    have hpair : ∀ q q' : Fin (k + 1), w q' - c q * s q' ≤ w q - c q * s q := by
      intro q q'
      rcases le_total q.val q'.val with hle | hle
      · have := (S_bounds hw.monotone hc hanti q.val q'.val hle).1
        rw [hidx, hidx] at this
        simp only [hs_def]
        nlinarith
      · have := (S_bounds hw.monotone hc hanti q'.val q.val hle).2
        rw [hidx, hidx] at this
        simp only [hs_def]
        nlinarith
    have hsinj : Function.Injective s := by
      intro q q' heq
      by_contra hne
      have h1 := hpair q q'
      have h2 := hpair q' q
      rw [heq] at h1 h2
      have : w q = w q' := by linarith
      exact hne (hw.injective this)
    have hS0 : s 0 = 0 := by simp [hs_def, S]
    have hsnn : ∀ q, 0 ≤ s q := by
      intro q
      have := (S_bounds hw.monotone hc hanti 0 q.val (Nat.zero_le _)).1
      rw [hidx] at this
      have h0 : idx k 0 = 0 := by simp [idx]
      rw [h0] at this
      have hwq : w 0 ≤ w q := hw.monotone (Fin.zero_le q)
      have hS : S w c 0 = 0 := by simp [S]
      rw [hS] at this
      by_contra hneg
      push Not at hneg
      nlinarith [hc 0]
    let r : ℝ → ℝ := fun x => if h : ∃ q, s q = x then w (Classical.choose h) else w 0
    have hron : ∀ q, r (s q) = w q := by
      intro q
      have hex : ∃ q', s q' = s q := ⟨q, rfl⟩
      simp only [r, hex, ↓reduceDIte]
      rw [hsinj (Classical.choose_spec hex)]
    refine ⟨s, r, hsnn, fun x => ?_, hron, fun q x hx => ?_⟩
    · simp only [r]
      split_ifs
      · exact ⟨hw.monotone (Fin.zero_le _), hw.monotone (Fin.le_last _)⟩
      · exact ⟨le_rfl, hw.monotone (Fin.zero_le _)⟩
    · by_cases hex : ∃ q', s q' = x
      · obtain ⟨q', rfl⟩ := hex
        rw [hron]
        exact hpair q q'
      · simp only [r, hex, ↓reduceDIte]
        have := hpair q 0
        rw [hS0] at this
        nlinarith [hc q]

end

end Unification.Signalling.GameTheory.CostlySignals

#print axioms Unification.Signalling.GameTheory.CostlySignals.separating_low_zero
#print axioms Unification.Signalling.GameTheory.CostlySignals.spence_separating_iff
#print axioms Unification.Signalling.GameTheory.CostlySignals.spence_exists_iff
#print axioms Unification.Signalling.GameTheory.CostlySignals.riley_least_cost
#print axioms Unification.Signalling.GameTheory.CostlySignals.antitone_of_honest
#print axioms Unification.Signalling.GameTheory.CostlySignals.S_bounds
#print axioms Unification.Signalling.GameTheory.CostlySignals.honest_exists_iff
