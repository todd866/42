/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.LinearCombination

set_option linter.unusedSectionVars false

/-!
# Reputations under imperfect monitoring are temporary unless maintained

A long-run player's action is not seen; each period a public signal, good (`true`) or bad
(`false`), is drawn. The commitment type produces a good signal with probability `ρs`; the normal
type, after public history `h`, with probability `ρ h`: its strategy may depend on the history in
any way. The opponents' belief in the commitment type starts at `μ₀ ∈ (0, 1)` and is updated by
Bayes' rule on the signals; it is `μ₀ L / (μ₀ L + 1 − μ₀)` (`post`), where `L` is the likelihood
ratio of the signals observed, commitment type to normal type (`post_step` checks that this is
the one-step Bayes update).

All probabilities below are under the **normal** type's play. `Pr μ₀ ρs ρ δ n h L` is the
probability that, after `n` more signals from history `h` with current likelihood ratio `L`, the
belief is at least `δ`; `S` is the expected square root of the final likelihood ratio. A signal
that has probability `0` under the normal type carries weight `0`, whatever ratio Lean then
assigns it.

* `bhatt_le`: the Bhattacharyya coefficient `√(x y) + √((1 − x)(1 − y))` of two signal
  distributions is at most `1 − (x − y)²/8`.
* `S_le`: if at every history the coefficient between the normal and the commitment signal
  distributions is at most `κ`, then `S n h L ≤ κ^n √L`.
* `Pr_le`: `Pr ≤ S / √c` (Markov's inequality on `√L`), with `c = δ(1 − μ₀)/(μ₀(1 − δ))`.
* `reputation_vanishes` (PROVED-WEAKER than Cripps, Mailath & Samuelson 2004): if at every history
  the normal type's probability of a good signal differs from the commitment type's by at least
  `η > 0`, the probability that the belief is still at least `δ` after `T` signals is at most
  `(1 − η²/8)^T / √c`, which tends to `0`: the belief in the commitment type tends to `0` in
  probability.

Weaker than the published result in three ways: convergence in probability, not almost surely;
a uniform separation of signal distributions at every history, which is stronger than "the normal
type does not always play the commitment action"; and two signals.

## References
* M. W. Cripps, G. J. Mailath & L. Samuelson, *Imperfect monitoring and impermanent
  reputations*, Econometrica 72 (2004), 407–432.
-/

open Filter Topology

namespace Unification.Signalling.GameTheory.ImperfectMonitoring

noncomputable section

/-- DEFINITION. The belief in the commitment type given likelihood ratio `L`. -/
def post (μ₀ L : ℝ) : ℝ := μ₀ * L / (μ₀ * L + (1 - μ₀))

/-- PROVED. Multiplying the ratio by `q* / q` is the Bayes update of the belief on a signal
that has probability `q*` under the commitment type and `q > 0` under the normal type. -/
theorem post_step {μ₀ L qs q : ℝ} (hμ0 : 0 < μ₀) (hμ1 : μ₀ < 1) (hL : 0 ≤ L) (hqs : 0 ≤ qs)
    (hq : 0 < q) :
    post μ₀ (L * qs / q) =
      post μ₀ L * qs / (post μ₀ L * qs + (1 - post μ₀ L) * q) := by
  unfold post
  have hd : 0 < μ₀ * L + (1 - μ₀) := by nlinarith
  set P := μ₀ * L / (μ₀ * L + (1 - μ₀)) with hP
  have hP0 : 0 ≤ P := div_nonneg (by positivity) hd.le
  have hP1 : 1 - P = (1 - μ₀) / (μ₀ * L + (1 - μ₀)) := by rw [hP]; field_simp; ring
  have hP1' : 0 < 1 - P := by rw [hP1]; exact div_pos (by linarith) hd
  have hE : 0 < P * qs + (1 - P) * q := by
    have : 0 ≤ P * qs := mul_nonneg hP0 hqs
    have : 0 < (1 - P) * q := mul_pos hP1' hq
    linarith
  have hB : 0 < μ₀ * (L * qs / q) + (1 - μ₀) := by
    have : 0 ≤ μ₀ * (L * qs / q) := by positivity
    linarith
  rw [div_eq_div_iff hB.ne' hE.ne', hP]
  field_simp
  ring

/-- DEFINITION. Expected square root of the final likelihood ratio, under the normal type. -/
def S (ρs : ℝ) (ρ : List Bool → ℝ) : ℕ → List Bool → ℝ → ℝ
  | 0, _, L => Real.sqrt L
  | n + 1, h, L => ρ h * S ρs ρ n (h ++ [true]) (L * ρs / ρ h) +
      (1 - ρ h) * S ρs ρ n (h ++ [false]) (L * (1 - ρs) / (1 - ρ h))

open Classical in
/-- DEFINITION. Probability, under the normal type, that the final belief is at least `δ`. -/
def Pr (μ₀ ρs : ℝ) (ρ : List Bool → ℝ) (δ : ℝ) : ℕ → List Bool → ℝ → ℝ
  | 0, _, L => if δ ≤ post μ₀ L then 1 else 0
  | n + 1, h, L => ρ h * Pr μ₀ ρs ρ δ n (h ++ [true]) (L * ρs / ρ h) +
      (1 - ρ h) * Pr μ₀ ρs ρ δ n (h ++ [false]) (L * (1 - ρs) / (1 - ρ h))

/-- DEFINITION. The Bhattacharyya coefficient of two two-point distributions. -/
def bhatt (x y : ℝ) : ℝ := Real.sqrt (x * y) + Real.sqrt ((1 - x) * (1 - y))

theorem mul_sqrt_ratio {x c L : ℝ} (hx : 0 ≤ x) (hL : 0 ≤ L) :
    x * Real.sqrt (L * c / x) = Real.sqrt L * Real.sqrt (x * c) := by
  rcases hx.eq_or_lt with h0 | h0
  · subst h0; simp
  · rw [mul_div_assoc, Real.sqrt_mul hL]
    have : x * c = x ^ 2 * (c / x) := by field_simp
    rw [this, Real.sqrt_mul (sq_nonneg x), Real.sqrt_sq hx]
    ring

/-- PROVED. `bhatt x y ≤ 1 − (x − y)²/8` for `x, y ∈ [0, 1]`. -/
theorem bhatt_le {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    bhatt x y ≤ 1 - (x - y) ^ 2 / 8 := by
  unfold bhatt
  rw [Real.sqrt_mul hx0, Real.sqrt_mul (by linarith : 0 ≤ 1 - x)]
  set sx := Real.sqrt x
  set sy := Real.sqrt y
  set tx := Real.sqrt (1 - x)
  set ty := Real.sqrt (1 - y)
  have hsx : sx ^ 2 = x := Real.sq_sqrt hx0
  have hsy : sy ^ 2 = y := Real.sq_sqrt hy0
  have htx : tx ^ 2 = 1 - x := Real.sq_sqrt (by linarith)
  have hty : ty ^ 2 = 1 - y := Real.sq_sqrt (by linarith)
  have hsx0 : 0 ≤ sx := Real.sqrt_nonneg _
  have hsy0 : 0 ≤ sy := Real.sqrt_nonneg _
  have hsx1 : sx ≤ 1 := by rw [Real.sqrt_le_one]; exact hx1
  have hsy1 : sy ≤ 1 := by rw [Real.sqrt_le_one]; exact hy1
  -- `1 − bhatt = ((sx − sy)² + (tx − ty)²)/2`
  have hid : 1 - (sx * sy + tx * ty) = ((sx - sy) ^ 2 + (tx - ty) ^ 2) / 2 := by
    nlinarith [hsx, hsy, htx, hty]
  -- `(x − y)² ≤ 4 (sx − sy)²`
  have hxy : (x - y) ^ 2 ≤ 4 * (sx - sy) ^ 2 := by
    have : x - y = (sx - sy) * (sx + sy) := by rw [← hsx, ← hsy]; ring
    rw [this, mul_pow]
    have : (sx + sy) ^ 2 ≤ 4 := by nlinarith
    nlinarith [sq_nonneg (sx - sy)]
  nlinarith [sq_nonneg (tx - ty)]

variable {μ₀ ρs : ℝ} {ρ : List Bool → ℝ}

/-- PROVED. If the coefficient is at most `κ` at every history, `S n h L ≤ κ^n √L`. -/
theorem S_le (hρs0 : 0 ≤ ρs) (hρs1 : ρs ≤ 1) (hρ : ∀ h, 0 ≤ ρ h ∧ ρ h ≤ 1) {κ : ℝ}
    (hκ0 : 0 ≤ κ) (hκ : ∀ h, bhatt (ρ h) ρs ≤ κ) :
    ∀ (n : ℕ) (h : List Bool) (L : ℝ), 0 ≤ L → S ρs ρ n h L ≤ κ ^ n * Real.sqrt L
  | 0, _, L, _ => by simp [S]
  | n + 1, h, L, hL => by
    have h0 := (hρ h).1
    have h1 : 0 ≤ 1 - ρ h := by linarith [(hρ h).2]
    have a1 : 0 ≤ L * ρs / ρ h := div_nonneg (mul_nonneg hL hρs0) h0
    have a2 : 0 ≤ L * (1 - ρs) / (1 - ρ h) := div_nonneg (mul_nonneg hL (by linarith)) h1
    have i1 := S_le hρs0 hρs1 hρ hκ0 hκ n (h ++ [true]) _ a1
    have i2 := S_le hρs0 hρs1 hρ hκ0 hκ n (h ++ [false]) _ a2
    have e1 := mul_sqrt_ratio (c := ρs) h0 hL
    have e2 := mul_sqrt_ratio (c := 1 - ρs) h1 hL
    have hb : Real.sqrt L * bhatt (ρ h) ρs ≤ Real.sqrt L * κ :=
      mul_le_mul_of_nonneg_left (hκ h) (Real.sqrt_nonneg L)
    unfold bhatt at hb
    have hkn : 0 ≤ κ ^ n := pow_nonneg hκ0 n
    calc S ρs ρ (n + 1) h L
        = ρ h * S ρs ρ n (h ++ [true]) (L * ρs / ρ h) +
            (1 - ρ h) * S ρs ρ n (h ++ [false]) (L * (1 - ρs) / (1 - ρ h)) := rfl
      _ ≤ ρ h * (κ ^ n * Real.sqrt (L * ρs / ρ h)) +
            (1 - ρ h) * (κ ^ n * Real.sqrt (L * (1 - ρs) / (1 - ρ h))) := by
          gcongr
      _ = κ ^ n * (Real.sqrt L * (Real.sqrt (ρ h * ρs) +
            Real.sqrt ((1 - ρ h) * (1 - ρs)))) := by
          linear_combination κ ^ n * e1 + κ ^ n * e2
      _ ≤ κ ^ n * (Real.sqrt L * κ) := mul_le_mul_of_nonneg_left hb hkn
      _ = κ ^ (n + 1) * Real.sqrt L := by ring

/-- PROVED. Probabilities are nonnegative. -/
theorem Pr_nonneg (hρ : ∀ h, 0 ≤ ρ h ∧ ρ h ≤ 1) (δ : ℝ) :
    ∀ (n : ℕ) (h : List Bool) (L : ℝ), 0 ≤ Pr μ₀ ρs ρ δ n h L
  | 0, _, L => by unfold Pr; split_ifs <;> norm_num
  | n + 1, h, L => by
    have h0 := (hρ h).1
    have h1 : 0 ≤ 1 - ρ h := by linarith [(hρ h).2]
    have := Pr_nonneg hρ δ n (h ++ [true]) (L * ρs / ρ h)
    have := Pr_nonneg hρ δ n (h ++ [false]) (L * (1 - ρs) / (1 - ρ h))
    simp only [Pr]
    positivity

/-- PROVED (Markov's inequality on `√L`). `Pr ≤ S / √c`, `c = δ(1 − μ₀)/(μ₀(1 − δ))`. -/
theorem Pr_le (hμ0 : 0 < μ₀) (hμ1 : μ₀ < 1) (hρs0 : 0 ≤ ρs) (hρs1 : ρs ≤ 1)
    (hρ : ∀ h, 0 ≤ ρ h ∧ ρ h ≤ 1) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∀ (n : ℕ) (h : List Bool) (L : ℝ), 0 ≤ L →
      Pr μ₀ ρs ρ δ n h L ≤ S ρs ρ n h L / Real.sqrt (δ * (1 - μ₀) / (μ₀ * (1 - δ)))
  | 0, _, L, hL => by
    have hc : 0 < δ * (1 - μ₀) / (μ₀ * (1 - δ)) := by
      apply div_pos <;> apply mul_pos <;> linarith
    have hsc := Real.sqrt_pos.mpr hc
    simp only [Pr, S]
    split_ifs with hp
    · rw [le_div_iff₀ hsc, one_mul]
      apply Real.sqrt_le_sqrt
      unfold post at hp
      have hd : 0 < μ₀ * L + (1 - μ₀) := by nlinarith
      rw [le_div_iff₀ hd] at hp
      rw [div_le_iff₀ (by apply mul_pos <;> linarith)]
      nlinarith
    · exact div_nonneg (Real.sqrt_nonneg _) hsc.le
  | n + 1, h, L, hL => by
    have h0 := (hρ h).1
    have h1 : 0 ≤ 1 - ρ h := by linarith [(hρ h).2]
    have a1 : 0 ≤ L * ρs / ρ h := div_nonneg (mul_nonneg hL hρs0) h0
    have a2 : 0 ≤ L * (1 - ρs) / (1 - ρ h) := div_nonneg (mul_nonneg hL (by linarith)) h1
    have i1 := Pr_le hμ0 hμ1 hρs0 hρs1 hρ hδ0 hδ1 n (h ++ [true]) _ a1
    have i2 := Pr_le hμ0 hμ1 hρs0 hρs1 hρ hδ0 hδ1 n (h ++ [false]) _ a2
    simp only [Pr, S]
    rw [show ∀ x y z w c : ℝ, (x * y + z * w) / c = x * (y / c) + z * (w / c) from
      fun _ _ _ _ _ => by ring]
    have := mul_le_mul_of_nonneg_left i1 h0
    have := mul_le_mul_of_nonneg_left i2 h1
    linarith

/-- PROVED-WEAKER (Cripps, Mailath & Samuelson 2004, two signals, in probability). If at every
public history the normal type's probability of a good signal differs from the commitment type's
by at least `η > 0`, then under the normal type's play the probability that the belief in the
commitment type is still at least `δ` after `T` signals is at most `(1 − η²/8)^T / √c`, and tends
to `0` as `T → ∞`. -/
theorem reputation_vanishes (hμ0 : 0 < μ₀) (hμ1 : μ₀ < 1) (hρs0 : 0 ≤ ρs) (hρs1 : ρs ≤ 1)
    (hρ : ∀ h, 0 ≤ ρ h ∧ ρ h ≤ 1) {η : ℝ} (hη : 0 < η) (hsep : ∀ h, η ≤ |ρ h - ρs|)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (∀ T, Pr μ₀ ρs ρ δ T [] 1 ≤
      (1 - η ^ 2 / 8) ^ T / Real.sqrt (δ * (1 - μ₀) / (μ₀ * (1 - δ)))) ∧
    Tendsto (fun T => Pr μ₀ ρs ρ δ T [] 1) atTop (𝓝 0) := by
  have hη1 : η ≤ 1 := by
    have := hsep []
    have := abs_le.mpr (⟨by linarith [(hρ []).1], by linarith [(hρ []).2]⟩ :
      -1 ≤ ρ [] - ρs ∧ ρ [] - ρs ≤ 1)
    linarith
  set κ := 1 - η ^ 2 / 8
  have hκ0 : 0 ≤ κ := by simp only [κ]; nlinarith
  have hκ1 : κ < 1 := by have := pow_pos hη 2; simp only [κ]; linarith
  have hκ : ∀ h, bhatt (ρ h) ρs ≤ κ := by
    intro h
    refine le_trans (bhatt_le (hρ h).1 (hρ h).2 hρs0 hρs1) ?_
    have : η ^ 2 ≤ (ρ h - ρs) ^ 2 := by
      rw [← sq_abs (ρ h - ρs)]
      exact pow_le_pow_left₀ hη.le (hsep h) 2
    simp only [κ]
    linarith
  have hbound : ∀ T, Pr μ₀ ρs ρ δ T [] 1 ≤
      κ ^ T / Real.sqrt (δ * (1 - μ₀) / (μ₀ * (1 - δ))) := by
    intro T
    have hc : 0 < δ * (1 - μ₀) / (μ₀ * (1 - δ)) := by
      apply div_pos <;> apply mul_pos <;> linarith
    refine le_trans (Pr_le hμ0 hμ1 hρs0 hρs1 hρ hδ0 hδ1 T [] 1 zero_le_one) ?_
    apply div_le_div_of_nonneg_right _ (Real.sqrt_pos.mpr hc).le
    simpa using S_le hρs0 hρs1 hρ hκ0 hκ T [] 1 zero_le_one
  refine ⟨hbound, ?_⟩
  have hlim : Tendsto (fun T : ℕ => κ ^ T / Real.sqrt (δ * (1 - μ₀) / (μ₀ * (1 - δ)))) atTop
      (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one hκ0 hκ1).div_const
      (Real.sqrt (δ * (1 - μ₀) / (μ₀ * (1 - δ))))
    simpa using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun T => Pr_nonneg hρ δ T [] 1) hbound

end

end Unification.Signalling.GameTheory.ImperfectMonitoring

#print axioms Unification.Signalling.GameTheory.ImperfectMonitoring.post_step
#print axioms Unification.Signalling.GameTheory.ImperfectMonitoring.bhatt_le
#print axioms Unification.Signalling.GameTheory.ImperfectMonitoring.reputation_vanishes
