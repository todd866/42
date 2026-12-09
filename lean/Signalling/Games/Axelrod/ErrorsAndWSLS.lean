/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Signalling.Games.Axelrod.NiceProvocable
import Mathlib.Topology.Algebra.Order.Field

set_option linter.unusedSectionVars false

/-!
# Counter-Results (b): Execution Errors, Generous TFT, and Win-Stay-Lose-Shift

Formalises the vulnerability of tit-for-tat to per-move execution errors (mistakes) and its
remedies: generous tit-for-tat (Nowak & Sigmund 1992) and win-stay-lose-shift / Pavlov
(Nowak & Sigmund 1993).

## Markov chain model under execution errors
Two players play the repeated Prisoner's Dilemma with independent per-move execution error rate
`ε ∈ (0, 1)`: whenever a player intends to cooperate with probability `p`, it executes `C` with
probability `effCoop ε p = (1 - ε) * p + ε * (1 - p)`. The realized round outcome
`s ∈ {CC, CD, DC, DD}` evolves as a four-state Markov chain (`trans ε p q`).

Main results:
* `reactive_stationary_iff` (PROVED, cf. Nowak & Sigmund 1992 [verify]): for any symmetric reactive strategy cooperating with
  effective probabilities `0 < c < 1` after opponent `C` and `0 < d < 1` after opponent `D`,
  the unique stationary distribution is the product law `prodDist (d / (1 - c + d))`.
* `tft_error_stationary_iff` (PROVED, cf. Nowak & Sigmund 1992, 1993): for *every* execution error rate `0 < ε < 1`, the unique
  stationary distribution of tit-for-tat against itself is uniform `(1/4, 1/4, 1/4, 1/4)`:
  mutual cooperation collapses to `1/4` and the long-run cooperation frequency is `1/2`, even
  in the limit `ε → 0⁺` (because a single mistake triggers an echo of alternating retaliation).
* `gtft_error_stationary_iff`, `gtft_error_coopFreq_gt_half`, `gtft_error_limit_one` (PROVED,
  cf. Nowak & Sigmund 1992 [verify]): generous tit-for-tat (forgiving a defection with probability
  `g ∈ (0, 1]`) has unique stationary cooperation frequency
  `(g + ε(1 - 2g)) / (g + 2ε(1 - g)) > 1/2`, and both cooperation frequency and mutual
  cooperation `π(CC)` converge to `1` as `ε → 0`.
* `wsls_error_stationary_iff`, `wsls_error_limit_one` (PROVED, cf. Nowak & Sigmund 1993):
  win-stay-lose-shift against itself has an explicit closed-form unique stationary distribution
  with `π(CD) = π(DC) = (1 - ε)ε` and `π(CC) → 1`, `coopFreq → 1` as `ε → 0` (a single mistake
  moves `CC → CD/DC → DD → CC`, self-correcting in two rounds).
* `wsls_collectivelyStable_iff` (PROVED, cf. Nowak & Sigmund 1993): in the error-free repeated
  Prisoner's Dilemma with `S < P < R < T` and `0 ≤ w < 1`, win-stay-lose-shift is collectively
  stable against all pure history-dependent strategies `Strat` iff `(T - R) / (R - P) ≤ w`,
  and strictly beats always-defect iff `(T - R) / (R - P) < w` (`wsls_strict_against_allD_iff`).
* `wsls_threshold_gt_tft_allD_threshold` (PROVED): `(T - R)/(T - P) < (T - R)/(R - P)`, so
  WSLS demands a strictly higher continuation probability against `allD` than tit-for-tat
  (at canonical `(5, 3, 1, 0)` it fails for every `w < 1`, `wsls_unstable_canonical`).

## References
* M. A. Nowak & K. Sigmund, *Tit for tat in heterogeneous populations*, Nature 355 (1992),
  250–253 [verify].
* M. A. Nowak & K. Sigmund, *A strategy of win-stay, lose-shift that outperforms tit-for-tat
  in the Prisoner's Dilemma game*, Nature 364 (1993), 56–58.
-/

open Filter Topology
open Unification.Signalling.GameTheory.GrimTrigger
open Unification.Signalling.GameTheory.CooperationRules

namespace Unification.Signalling.GameTheory.Reciprocity

noncomputable section

/-! ### Four-state Markov chain under per-move execution errors -/

/-- DEFINITION. Realized outcome of one round: `(player 0 move, player 1 move)`. -/
inductive Outcome
  | CC
  | CD
  | DC
  | DD
  deriving DecidableEq

/-- DEFINITION. Swap the two players' perspectives on a round outcome. -/
def swapOutcome : Outcome → Outcome
  | .CC => .CC
  | .CD => .DC
  | .DC => .CD
  | .DD => .DD

/-- DEFINITION. Sum of a function over the four outcomes. -/
def sumOutcome (f : Outcome → ℝ) : ℝ := f .CC + f .CD + f .DC + f .DD

/-- DEFINITION. Effective cooperation probability when intending cooperation with probability `p`
under an independent per-move execution error rate `ε`. -/
def effCoop (ε p : ℝ) : ℝ := (1 - ε) * p + ε * (1 - p)

/-- DEFINITION. One-step transition probability from outcome `s` to `s'` when players 0 and 1
intend cooperation probabilities `p` and `q` (each from its own perspective) under independent
per-move execution error rate `ε`. -/
def trans (ε : ℝ) (p q : Outcome → ℝ) (s s' : Outcome) : ℝ :=
  let a := effCoop ε (p s)
  let b := effCoop ε (q (swapOutcome s))
  match s' with
  | .CC => a * b
  | .CD => a * (1 - b)
  | .DC => (1 - a) * b
  | .DD => (1 - a) * (1 - b)

/-- PROVED. Every row of `trans ε p q` sums to `1`. -/
theorem trans_row_sum (ε : ℝ) (p q : Outcome → ℝ) (s : Outcome) :
    sumOutcome (fun s' => trans ε p q s s') = 1 := by
  unfold sumOutcome trans; ring

/-- DEFINITION. A distribution `π` on `Outcome` is stationary for transition kernel `M` if it
is nonnegative, sums to `1`, and satisfies `π M = π`. -/
def IsStationary (M : Outcome → Outcome → ℝ) (π : Outcome → ℝ) : Prop :=
  (∀ s, 0 ≤ π s) ∧ sumOutcome π = 1 ∧ ∀ s', sumOutcome (fun s => π s * M s s') = π s'

/-- DEFINITION. Long-run cooperation frequency of player 0 under distribution `π`. -/
def coopFreq (π : Outcome → ℝ) : ℝ := π .CC + π .CD

/-- DEFINITION. Intended cooperation probabilities for tit-for-tat, generous tit-for-tat
(forgive defection with probability `g`), and win-stay-lose-shift. -/
def tftStoch : Outcome → ℝ
  | .CC => 1
  | .CD => 0
  | .DC => 1
  | .DD => 0

def gtftStoch (g : ℝ) : Outcome → ℝ
  | .CC => 1
  | .CD => g
  | .DC => 1
  | .DD => g

def wslsStoch : Outcome → ℝ
  | .CC => 1
  | .CD => 0
  | .DC => 0
  | .DD => 1

/-! ### General reactive strategy chain (`TFT` and `GTFT`) -/

/-- DEFINITION. Transition kernel of two identical reactive players with effective cooperation
probability `c` after opponent `C` and `d` after opponent `D`. -/
def reactiveTrans (c d : ℝ) (s s' : Outcome) : ℝ :=
  let a := match s with | .CC | .DC => c | .CD | .DD => d
  let b := match s with | .CC | .CD => c | .DC | .DD => d
  match s' with
  | .CC => a * b
  | .CD => a * (1 - b)
  | .DC => (1 - a) * b
  | .DD => (1 - a) * (1 - b)

/-- DEFINITION. Product distribution on `Outcome` with independent cooperation probability `x`. -/
def prodDist (x : ℝ) : Outcome → ℝ
  | .CC => x ^ 2
  | .CD => x * (1 - x)
  | .DC => (1 - x) * x
  | .DD => (1 - x) ^ 2

theorem coopFreq_prodDist (x : ℝ) : coopFreq (prodDist x) = x := by
  unfold coopFreq prodDist; ring

/-- PROVED (cf. Nowak & Sigmund 1992 [verify]). For any symmetric reactive Markov chain with effective cooperation probabilities
`0 < c < 1` (after opponent `C`) and `0 < d < 1` (after opponent `D`), the unique stationary
distribution is the product law `prodDist (d / (1 - c + d))`. -/
theorem reactive_stationary_iff {c d : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hd0 : 0 < d) (hd1 : d < 1) (π : Outcome → ℝ) :
    IsStationary (reactiveTrans c d) π ↔ π = prodDist (d / (1 - c + d)) := by
  have hden : 0 < 1 - c + d := by linarith
  set x : ℝ := d / (1 - c + d)
  have hx_eq : c * x + d * (1 - x) = x := by
    simp only [x]; field_simp; ring
  have hx0 : 0 < x := div_pos hd0 hden
  have hx1 : x < 1 := (div_lt_one hden).mpr (by linarith)
  constructor
  · rintro ⟨_, hsum, hbal⟩
    have hCC := hbal .CC
    have hCD := hbal .CD
    have hDC := hbal .DC
    simp only [sumOutcome, reactiveTrans] at hsum hCC hCD hDC
    set u : ℝ := π .CC + π .CD
    set v : ℝ := π .CC + π .DC
    have hu_eq : u = c * v + d * (1 - v) := by
      have h1 : (π .CC * (c * c) + π .CD * (d * c) + π .DC * (c * d) + π .DD * (d * d)) +
          (π .CC * (c * (1 - c)) + π .CD * (d * (1 - c)) + π .DC * (c * (1 - d)) +
            π .DD * (d * (1 - d))) =
          c * (π .CC + π .DC) + d * (π .CD + π .DD) := by ring
      have h2 : π .CD + π .DD = 1 - v := by linarith
      rw [h2] at h1
      linarith
    have hv_eq : v = c * u + d * (1 - u) := by
      have h1 : (π .CC * (c * c) + π .CD * (d * c) + π .DC * (c * d) + π .DD * (d * d)) +
          (π .CC * ((1 - c) * c) + π .CD * ((1 - d) * c) + π .DC * ((1 - c) * d) +
            π .DD * ((1 - d) * d)) =
          c * (π .CC + π .CD) + d * (π .DC + π .DD) := by ring
      have h2 : π .DC + π .DD = 1 - u := by linarith
      rw [h2] at h1
      linarith
    have huv : u = v := by
      have hdiff : (1 + c - d) * (u - v) = 0 := by nlinarith
      have hpos : 0 < 1 + c - d := by linarith
      rcases mul_eq_zero.mp hdiff with h | h
      · linarith
      · linarith
    have hu_x : u = x := by
      have hlin : (1 - c + d) * u = d := by rw [huv] at hu_eq; linarith
      have hxlin : (1 - c + d) * x = d := by simp only [x]; field_simp
      nlinarith
    have hv_x : v = x := by linarith
    have hCD_expr : π .CD = x - π .CC := by linarith
    have hDC_expr : π .DC = x - π .CC := by linarith
    have hDD_expr : π .DD = 1 - 2 * x + π .CC := by linarith
    have hCC_eq : π .CC = x ^ 2 := by
      have hsub : (1 - (c - d) ^ 2) * (π .CC - x ^ 2) = 0 := by
        have h1 : π .CC = c ^ 2 * π .CC + c * d * (x - π .CC) + c * d * (x - π .CC) +
            d ^ 2 * (1 - 2 * x + π .CC) := by
          have hCC' := hCC
          rw [hCD_expr, hDC_expr, hDD_expr] at hCC'
          linarith
        have h2 : x ^ 2 = (c * x + d * (1 - x)) ^ 2 := by rw [hx_eq]
        nlinarith
      have hcd_sq : (c - d) ^ 2 < 1 := by nlinarith
      rcases mul_eq_zero.mp hsub with h | h
      · linarith
      · linarith
    funext s
    cases s
    · exact hCC_eq
    · simp only [prodDist]; linarith [hCD_expr, hCC_eq]
    · simp only [prodDist]; linarith [hDC_expr, hCC_eq]
    · simp only [prodDist]; linarith [hDD_expr, hCC_eq]
  · rintro rfl
    refine ⟨?_, ?_, ?_⟩
    · intro s
      cases s <;> simp only [prodDist] <;> nlinarith
    · simp only [sumOutcome, prodDist]; ring
    · intro s'
      cases s' <;> simp only [sumOutcome, reactiveTrans, prodDist] <;> nlinarith

/-! ### TFT under execution errors: collapse to `1/2` cooperation -/

theorem trans_tft_eq_reactive (ε : ℝ) :
    trans ε tftStoch tftStoch = reactiveTrans (1 - ε) ε := by
  funext s s'
  cases s <;> cases s' <;> simp [trans, reactiveTrans, tftStoch, swapOutcome, effCoop]

/-- PROVED (cf. Nowak & Sigmund 1992, 1993). Under *any* per-move execution error rate
`0 < ε < 1`, the unique stationary
distribution of tit-for-tat against itself is uniform `(1/4, 1/4, 1/4, 1/4)`: mutual
cooperation is `1/4` and long-run cooperation frequency is `1/2`. -/
theorem tft_error_stationary_iff {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (π : Outcome → ℝ) :
    IsStationary (trans ε tftStoch tftStoch) π ↔ π = fun _ => 1 / 4 := by
  rw [trans_tft_eq_reactive, reactive_stationary_iff (by linarith) (by linarith) hε0 hε1]
  have hhalf : ε / (1 - (1 - ε) + ε) = 1 / 2 := by
    have hne : (2 : ℝ) * ε ≠ 0 := by linarith
    have : 1 - (1 - ε) + ε = 2 * ε := by ring
    rw [this]; field_simp
  rw [hhalf]
  have hprod : prodDist (1 / 2) = fun _ => (1 : ℝ) / 4 := by
    funext s; cases s <;> simp [prodDist] <;> norm_num
  rw [hprod]

/-- PROVED (cf. Nowak & Sigmund 1992, 1993). Under any per-move execution error rate
`0 < ε < 1`, any stationary distribution
of tit-for-tat against itself has mutual cooperation `1/4` and cooperation frequency `1/2`. -/
theorem tft_error_coopFreq_half {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {π : Outcome → ℝ} (hπ : IsStationary (trans ε tftStoch tftStoch) π) :
    π .CC = 1 / 4 ∧ coopFreq π = 1 / 2 := by
  rw [(tft_error_stationary_iff hε0 hε1 π).mp hπ]
  constructor <;> norm_num [coopFreq]

/-! ### Generous TFT under execution errors -/

/-- DEFINITION. Long-run cooperation frequency of generous tit-for-tat (forgiveness `g`)
against itself under execution error rate `ε`. -/
def gtftCoop (g ε : ℝ) : ℝ := (g + ε * (1 - 2 * g)) / (g + 2 * ε * (1 - g))

theorem trans_gtft_eq_reactive (g ε : ℝ) :
    trans ε (gtftStoch g) (gtftStoch g) =
      reactiveTrans (1 - ε) ((1 - ε) * g + ε * (1 - g)) := by
  funext s s'
  cases s <;> cases s' <;> simp [trans, reactiveTrans, gtftStoch, swapOutcome, effCoop]

/-- PROVED (cf. Nowak & Sigmund 1992 [verify]). Under execution error rate `0 < ε < 1/2` and
forgiveness `0 < g ≤ 1`, the unique stationary distribution of generous tit-for-tat against
itself is `prodDist (gtftCoop g ε)`. -/
theorem gtft_error_stationary_iff {g ε : ℝ} (hg0 : 0 < g) (hg1 : g ≤ 1)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (π : Outcome → ℝ) :
    IsStationary (trans ε (gtftStoch g) (gtftStoch g)) π ↔ π = prodDist (gtftCoop g ε) := by
  rw [trans_gtft_eq_reactive]
  have hd0 : 0 < (1 - ε) * g + ε * (1 - g) := by nlinarith
  have hd1 : (1 - ε) * g + ε * (1 - g) < 1 := by nlinarith
  rw [reactive_stationary_iff (by linarith) (by linarith) hd0 hd1]
  have heq : ((1 - ε) * g + ε * (1 - g)) / (1 - (1 - ε) + ((1 - ε) * g + ε * (1 - g))) =
      gtftCoop g ε := by
    unfold gtftCoop
    congr 1 <;> ring
  rw [heq]

/-- PROVED (cf. Nowak & Sigmund 1992 [verify]). With any positive forgiveness `g > 0` and error
rate `0 < ε < 1/2`, generous
tit-for-tat achieves strictly higher long-run cooperation frequency than tit-for-tat's `1/2`. -/
theorem gtft_error_coopFreq_gt_half {g ε : ℝ} (hg0 : 0 < g)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    1 / 2 < gtftCoop g ε := by
  unfold gtftCoop
  have hden : 0 < g + 2 * ε * (1 - g) := by nlinarith
  rw [div_lt_div_iff₀ (by norm_num) hden]
  nlinarith

/-- PROVED (cf. Nowak & Sigmund 1992 [verify]). For any fixed forgiveness `g > 0`, as the
execution error rate `ε → 0`, both the cooperation frequency and the mutual-cooperation
probability `π(CC)` of generous tit-for-tat converge to `1`. -/
theorem gtft_error_limit_one {g : ℝ} (hg0 : 0 < g) :
    Tendsto (fun ε => gtftCoop g ε) (𝓝 0) (𝓝 1) ∧
      Tendsto (fun ε => prodDist (gtftCoop g ε) .CC) (𝓝 0) (𝓝 1) := by
  have hnum : Tendsto (fun ε : ℝ => g + ε * (1 - 2 * g)) (𝓝 0) (𝓝 g) := by
    simpa using (tendsto_const_nhds.add (tendsto_id.mul tendsto_const_nhds) :
      Tendsto (fun ε : ℝ => g + ε * (1 - 2 * g)) (𝓝 0) (𝓝 (g + 0 * (1 - 2 * g))))
  have hden : Tendsto (fun ε : ℝ => g + 2 * ε * (1 - g)) (𝓝 0) (𝓝 g) := by
    simpa using (tendsto_const_nhds.add ((tendsto_const_nhds.mul tendsto_id).mul tendsto_const_nhds) :
      Tendsto (fun ε : ℝ => g + 2 * ε * (1 - g)) (𝓝 0) (𝓝 (g + 2 * 0 * (1 - g))))
  have hcoop : Tendsto (fun ε => gtftCoop g ε) (𝓝 0) (𝓝 1) := by
    have hdiv := hnum.div hden hg0.ne'
    rw [div_self hg0.ne'] at hdiv
    exact hdiv
  refine ⟨hcoop, ?_⟩
  have hsq : Tendsto (fun ε => (gtftCoop g ε) ^ 2) (𝓝 0) (𝓝 (1 ^ 2)) := hcoop.pow 2
  simpa [prodDist] using hsq

/-! ### Win-Stay-Lose-Shift under execution errors -/

/-- DEFINITION. Explicit stationary distribution of win-stay-lose-shift against itself under
per-move execution error rate `ε`. -/
def wslsStat (ε : ℝ) : Outcome → ℝ
  | .CC => (1 - ε) ^ 2 * ((1 - ε) ^ 2 + ε ^ 2) + 2 * (1 - ε) * ε ^ 3
  | .CD => (1 - ε) * ε
  | .DC => (1 - ε) * ε
  | .DD => ε ^ 2 * ((1 - ε) ^ 2 + ε ^ 2) + 2 * (1 - ε) ^ 3 * ε

/-- PROVED (cf. Nowak & Sigmund 1993). Under any per-move execution error rate `0 < ε < 1`, the
unique stationary distribution of win-stay-lose-shift against itself is `wslsStat ε`. -/
theorem wsls_error_stationary_iff {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (π : Outcome → ℝ) :
    IsStationary (trans ε wslsStoch wslsStoch) π ↔ π = wslsStat ε := by
  constructor
  · rintro ⟨_, hsum, hbal⟩
    have hCC := hbal .CC
    have hCD := hbal .CD
    have hDC := hbal .DC
    have hDD := hbal .DD
    simp only [sumOutcome, trans, wslsStoch, swapOutcome, effCoop] at hsum hCC hCD hDC hDD
    have hCD_eq : π .CD = (1 - ε) * ε := by
      have h1 : π .CC * ((1 - ε) * ε) + π .CD * (ε * (1 - ε)) +
          π .DC * (ε * (1 - ε)) + π .DD * ((1 - ε) * ε) =
          (1 - ε) * ε * (π .CC + π .CD + π .DC + π .DD) := by ring
      nlinarith
    have hDC_eq : π .DC = (1 - ε) * ε := by
      have h1 : π .CC * (ε * (1 - ε)) + π .CD * ((1 - ε) * ε) +
          π .DC * ((1 - ε) * ε) + π .DD * (ε * (1 - ε)) =
          (1 - ε) * ε * (π .CC + π .CD + π .DC + π .DD) := by ring
      nlinarith
    have hsame : π .CC + π .DD = (1 - ε) ^ 2 + ε ^ 2 := by
      have : 1 - 2 * ((1 - ε) * ε) = (1 - ε) ^ 2 + ε ^ 2 := by ring
      linarith
    funext s
    cases s
    · simp only [wslsStat]
      have h1 : π .CC * ((1 - ε) * (1 - ε)) + π .CD * (ε * ε) +
          π .DC * (ε * ε) + π .DD * ((1 - ε) * (1 - ε)) =
          (1 - ε) ^ 2 * (π .CC + π .DD) + ε ^ 2 * (π .CD + π .DC) := by ring
      nlinarith
    · exact hCD_eq
    · exact hDC_eq
    · simp only [wslsStat]
      have h1 : π .CC * (ε * ε) + π .CD * ((1 - ε) * (1 - ε)) +
          π .DC * ((1 - ε) * (1 - ε)) + π .DD * (ε * ε) =
          ε ^ 2 * (π .CC + π .DD) + (1 - ε) ^ 2 * (π .CD + π .DC) := by ring
      nlinarith
  · rintro rfl
    refine ⟨?_, ?_, ?_⟩
    · intro s
      cases s <;> simp only [wslsStat] <;> positivity
    · simp only [sumOutcome, wslsStat]; ring
    · intro s'
      cases s' <;> simp only [sumOutcome, trans, wslsStoch, swapOutcome, effCoop, wslsStat] <;>
        ring

/-- PROVED (cf. Nowak & Sigmund 1993). As the execution error rate `ε → 0`, both the mutual
cooperation probability `π(CC)` and the cooperation frequency of win-stay-lose-shift converge
to `1`. -/
theorem wsls_error_limit_one :
    Tendsto (fun ε => wslsStat ε .CC) (𝓝 0) (𝓝 1) ∧
      Tendsto (fun ε => coopFreq (wslsStat ε)) (𝓝 0) (𝓝 1) := by
  have hCC_cont : Continuous (fun ε : ℝ => wslsStat ε .CC) := by
    unfold wslsStat; fun_prop
  have hfreq_cont : Continuous (fun ε : ℝ => coopFreq (wslsStat ε)) := by
    unfold coopFreq wslsStat; fun_prop
  constructor
  · have h := hCC_cont.tendsto 0
    simpa [wslsStat] using h
  · have h := hfreq_cont.tendsto 0
    simpa [coopFreq, wslsStat] using h

/-! ### Collective stability of WSLS in the error-free repeated PD -/

/-- DEFINITION. Win-stay-lose-shift as a full-history strategy `Strat`. -/
def wsls : Strat := ofMemOneFull wslsFull

theorem wsls_isNice : IsNice wsls := ofMemOneFull_isNice ⟨rfl, rfl⟩

theorem symPlay_wsls_snd_zero (τ : Strat) : (symPlay τ wsls 0).2 = .C := rfl

theorem symPlay_wsls_snd_succ (τ : Strat) (t : ℕ) :
    (symPlay τ wsls (t + 1)).2 =
      if (symPlay τ wsls t).1 = (symPlay τ wsls t).2 then .C else .D := by
  simp only [symPlay, symHist_succ, swapH, List.map_cons, Prod.swap_prod_mk, wsls, ofMemOneFull,
    wslsFull]
  simp only [eq_comm]
  rfl

theorem payoff_wsls_wsls {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w < 1) (T R P S : ℝ) :
    payoff T R P S w wsls wsls = R / (1 - w) :=
  payoff_nice_nice hw0 hw1 T R P S wsls_isNice wsls_isNice

theorem symPlay_allD_wsls (t : ℕ) :
    symPlay allD wsls t = if t % 2 = 0 then (.D, .C) else (.D, .D) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have h1 : (symPlay allD wsls (t + 1)).1 = .D := symPlay_allD_fst wsls (t + 1)
    have h2 : (symPlay allD wsls (t + 1)).2 =
        if (symPlay allD wsls t).1 = (symPlay allD wsls t).2 then .C else .D :=
      symPlay_wsls_snd_succ allD t
    apply Prod.ext
    · rw [h1]; split_ifs <;> rfl
    · by_cases hmod : t % 2 = 0
      · have hmod' : ¬ (t + 1) % 2 = 0 := by omega
        simp [h2, ih, hmod, hmod']
      · have hmod' : (t + 1) % 2 = 0 := by omega
        simp [h2, ih, hmod, hmod']

theorem payoff_allD_wsls {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w < 1) (T R P S : ℝ) :
    payoff T R P S w allD wsls = (T + w * P) / (1 - w ^ 2) := by
  unfold payoff
  rw [← disc_alternating hw0 hw1 T P]
  unfold disc
  refine tsum_congr fun t => ?_
  dsimp only
  rw [symPlay_allD_wsls]
  split_ifs <;> rfl

/-- PROVED (cf. Nowak & Sigmund 1993). In the error-free infinitely repeated Prisoner's Dilemma
with `S < P < R < T` and `0 ≤ w < 1`, win-stay-lose-shift is collectively stable against all
pure history-dependent strategies `Strat` iff `(T - R) / (R - P) ≤ w`. -/
theorem wsls_collectivelyStable_iff {T R P S w : ℝ}
    (hSP : S < P) (hPR : P < R) (hRT : R < T) (hw0 : 0 ≤ w) (hw1 : w < 1) :
    IsCollectivelyStable T R P S w wsls ↔ (T - R) / (R - P) ≤ w := by
  have h1w : 0 < 1 - w := by linarith
  have h1w2 : 0 < 1 - w ^ 2 := by nlinarith
  have hRP : 0 < R - P := by linarith
  rw [div_le_iff₀ hRP]
  constructor
  · intro hcs
    have h1 := hcs allD
    rw [payoff_allD_wsls hw0 hw1, payoff_wsls_wsls hw0 hw1] at h1
    have hdiff : (T + w * P) / (1 - w ^ 2) - R / (1 - w) =
        ((T - R) - w * (R - P)) / (1 - w ^ 2) := by
      have hne1 : 1 - w ≠ 0 := h1w.ne'
      have hne2 : 1 - w ^ 2 ≠ 0 := h1w2.ne'
      field_simp; ring
    have hle : ((T - R) - w * (R - P)) / (1 - w ^ 2) ≤ 0 := by linarith
    have hnum : (T - R) - w * (R - P) ≤ 0 := by
      by_contra hpos; push Not at hpos
      linarith [div_pos hpos h1w2]
    linarith
  · intro hcond τ
    rw [payoff_wsls_wsls hw0 hw1]
    set VC : ℝ := R / (1 - w)
    set VD : ℝ := P + w * VC
    let Φact : Act → ℝ := fun b => match b with | .C => VC | .D => VD
    let Φ : ℕ → ℝ := fun t => Φact (symPlay τ wsls t).2
    have hΦ0 : Φ 0 = VC := by simp [Φ, Φact, symPlay_wsls_snd_zero]
    rw [← hΦ0]
    refine disc_le_of_bellman hw0 hw1 (M := |T| + |R| + |P| + |S|) (B := |VC| + |VD|)
      (fun t => u_bound T R P S _ _) (fun t => ?_) (fun t => ?_)
    · cases h : (symPlay τ wsls t).2 <;> simp only [Φ, Φact, h] <;>
        linarith [abs_nonneg VC, abs_nonneg VD]
    · simp only [Φ, symPlay_wsls_snd_succ]
      cases ha : (symPlay τ wsls t).1 <;> cases hb : (symPlay τ wsls t).2 <;>
        simp only [u, Φact, ↓reduceIte, reduceCtorEq]
      · -- (C, C) -> next state C: R + w * VC ≤ VC
        have : R + w * VC = VC := by simp only [VC]; field_simp; ring
        linarith
      · -- (C, D) -> next state D: S + w * VD ≤ VD
        have heq : VD - (S + w * VD) = (P - S) + w * (R - P) := by
          simp only [VD, VC]; field_simp; ring
        nlinarith
      · -- (D, C) -> next state D: T + w * VD ≤ VC
        have heq : VC - (T + w * VD) = w * (R - P) - (T - R) := by
          simp only [VD, VC]; field_simp; ring
        linarith
      · -- (D, D) -> next state C: P + w * VC ≤ VD
        exact le_rfl

/-- PROVED (cf. Nowak & Sigmund 1993). Win-stay-lose-shift strictly beats always-defect against
win-stay-lose-shift iff `w > (T - R) / (R - P)`. -/
theorem wsls_strict_against_allD_iff {T R P S w : ℝ}
    (hPR : P < R) (hw0 : 0 ≤ w) (hw1 : w < 1) :
    payoff T R P S w allD wsls < payoff T R P S w wsls wsls ↔ (T - R) / (R - P) < w := by
  have h1w : 0 < 1 - w := by linarith
  have h1w2 : 0 < 1 - w ^ 2 := by nlinarith
  have hRP : 0 < R - P := by linarith
  rw [payoff_allD_wsls hw0 hw1, payoff_wsls_wsls hw0 hw1, div_lt_iff₀ hRP]
  have hdiff : R / (1 - w) - (T + w * P) / (1 - w ^ 2) =
      (w * (R - P) - (T - R)) / (1 - w ^ 2) := by
    have hne1 : 1 - w ≠ 0 := h1w.ne'
    have hne2 : 1 - w ^ 2 ≠ 0 := h1w2.ne'
    field_simp; ring
  constructor
  · intro h
    have hpos : 0 < (w * (R - P) - (T - R)) / (1 - w ^ 2) := by linarith
    by_contra hle; push Not at hle
    linarith [div_nonpos_of_nonpos_of_nonneg (by linarith : w * (R - P) - (T - R) ≤ 0) h1w2.le]
  · intro h
    have hpos : 0 < (w * (R - P) - (T - R)) / (1 - w ^ 2) := div_pos (by linarith) h1w2
    linarith

/-- PROVED. Against always-defect, win-stay-lose-shift always requires a strictly larger
continuation probability than tit-for-tat: `(T - R) / (T - P) < (T - R) / (R - P)`. -/
theorem wsls_threshold_gt_tft_allD_threshold {T R P : ℝ} (hPR : P < R) (hRT : R < T) :
    (T - R) / (T - P) < (T - R) / (R - P) := by
  have hTR : 0 < T - R := by linarith
  have hRP : 0 < R - P := by linarith
  have hTP : 0 < T - P := by linarith
  exact div_lt_div_of_pos_left hTR hRP (by linarith)

/-- ILLUSTRATION. At canonical payoffs `(T, R, P, S) = (5, 3, 1, 0)`, `(T - R) / (R - P) = 1`,
so win-stay-lose-shift is not collectively stable for any `0 ≤ w < 1` (since `2 R ≤ T + P`). -/
theorem wsls_unstable_canonical {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w < 1) :
    ¬ IsCollectivelyStable 5 3 1 0 w wsls := by
  rw [wsls_collectivelyStable_iff (by norm_num) (by norm_num) (by norm_num) hw0 hw1]
  norm_num
  linarith

end

end Unification.Signalling.GameTheory.Reciprocity

#print axioms Unification.Signalling.GameTheory.Reciprocity.reactive_stationary_iff
#print axioms Unification.Signalling.GameTheory.Reciprocity.tft_error_stationary_iff
#print axioms Unification.Signalling.GameTheory.Reciprocity.tft_error_coopFreq_half
#print axioms Unification.Signalling.GameTheory.Reciprocity.gtft_error_stationary_iff
#print axioms Unification.Signalling.GameTheory.Reciprocity.gtft_error_coopFreq_gt_half
#print axioms Unification.Signalling.GameTheory.Reciprocity.gtft_error_limit_one
#print axioms Unification.Signalling.GameTheory.Reciprocity.wsls_error_stationary_iff
#print axioms Unification.Signalling.GameTheory.Reciprocity.wsls_error_limit_one
#print axioms Unification.Signalling.GameTheory.Reciprocity.wsls_collectivelyStable_iff
#print axioms Unification.Signalling.GameTheory.Reciprocity.wsls_strict_against_allD_iff
#print axioms Unification.Signalling.GameTheory.Reciprocity.wsls_threshold_gt_tft_allD_threshold
#print axioms Unification.Signalling.GameTheory.Reciprocity.wsls_unstable_canonical
