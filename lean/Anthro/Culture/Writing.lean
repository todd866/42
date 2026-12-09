/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Anthro.Culture.Ratchet

/-!
# Writing as a stored code

An external store (writing, a record, an archive) keeps components of a code independently of
teachers. This module adds such a store to the two models of `Anthro.Culture.Ratchet`.

## Model (DEFINITION)

Retention through teaching with `n` teachers is `r(n) = 1 - (1 - ρ)^n` (`0 < ρ < 1`). The store
keeps each component with probability `ω ∈ (0, 1]` per generation, independently of teachers.

* **Per-component model (with store, no re-invention).** A component is held next generation iff
  it is passed on by teachers (probability `r p_t`) or kept by the store (probability `ω`),
  independently: `p_{t+1} = 1 - (1 - r p_t)(1 - ω) = ω + (1 - ω) r p_t`.
* **Cumulative model (with store).** The expected repertoire follows
  `x_{t+1} = (r(n) + λ) x_t + ω K`: teaching and building as in Model B, plus `ω K`
  components carried by a store holding all `K` components of the code.

## Main results (PROVED unless marked)

* `store_is_modelA` (ILLUSTRATION): the per-component model with store is Model A of
  `Anthro.Culture.Ratchet` with retention `ω + (1 - ω) r` and re-invention `ω`.
* `store_stationary` (ILLUSTRATION): its stationary holding probability is
  `ω / (ω + (1 - ω)(1 - ρ)^n)`; the expected repertoire is `K` times that
  (`store_repertoire_eq`). `store_tendsto`: it converges there from any start.
* `store_floor`, `store_no_collapse`: with `ω > 0`, the holding probability is at least `ω`
  after one generation, so it never tends to `0`, for any number of teachers. Without the store
  (`ω = 0`) it tends to `0` for every `n` (`Ratchet.no_invention_collapse`).
* `cumulative_store_floor`, `cumulative_store_no_collapse`: in the cumulative model with
  `ω K > 0`, the repertoire is at least `ω K` after one generation, for every `n`; without the
  store it collapses iff `n < log λ / log (1 - ρ)` (`Language.vocab_decays_iff`).
* `cumulative_store_tendsto`: below the old threshold (`r(n) + λ < 1`) the repertoire converges
  to `ω K / ((1 - ρ)^n - λ)` (`cumulative_store_stationary`, ILLUSTRATION, gives the form).

THESIS (not proved): that writing broke the population bound on codes.
-/

namespace Anthro.Culture.Writing

open Filter Topology Anthro.Culture.Ratchet

noncomputable section

/-- DEFINITION. Per-component update with a store keeping each component with probability `ω`. -/
def storeStep (r ω p : ℝ) : ℝ := ω + (1 - ω) * r * p

/-- ILLUSTRATION (algebra). The store model is Model A with retention `ω + (1 - ω) r` and
re-invention `ω`. -/
theorem store_is_modelA (r ω p : ℝ) : storeStep r ω p = stepA (ω + (1 - ω) * r) ω p := by
  unfold storeStep stepA; ring

/-- ILLUSTRATION (algebra). The stationary holding probability with a store is
`ω / (ω + (1 - ω)(1 - ρ)^n)`. -/
theorem store_stationary (ρ ω : ℝ) (n : ℕ) :
    pstar (ω + (1 - ω) * retention ρ n) ω = ω / (ω + (1 - ω) * (1 - ρ) ^ n) := by
  unfold pstar retention; congr 1; ring

/-- ILLUSTRATION (algebra). The stationary expected repertoire with a store is
`K ω / (ω + (1 - ω)(1 - ρ)^n)`. -/
theorem store_repertoire_eq (K ρ ω : ℝ) (n : ℕ) :
    K * pstar (ω + (1 - ω) * retention ρ n) ω = K * ω / (ω + (1 - ω) * (1 - ρ) ^ n) := by
  rw [store_stationary, mul_div_assoc]

/-- PROVED (helper). Bounds on retention. -/
lemma retention_mem {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (n : ℕ) :
    0 ≤ retention ρ n ∧ retention ρ n < 1 := by
  have h1 : 0 < (1 - ρ) ^ n := pow_pos (by linarith) n
  have h2 : (1 - ρ) ^ n ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  unfold retention; constructor <;> linarith

/-- PROVED. With `0 < ω ≤ 1` the store model converges to its stationary value from any start. -/
theorem store_tendsto {ρ ω : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hω0 : 0 < ω) (hω1 : ω ≤ 1)
    (n : ℕ) (p₀ : ℝ) :
    Tendsto (trajA (ω + (1 - ω) * retention ρ n) ω p₀) atTop
      (𝓝 (pstar (ω + (1 - ω) * retention ρ n) ω)) := by
  obtain ⟨hr0, hr1⟩ := retention_mem hρ0 hρ1 n
  have hprod : (1 - ω) * retention ρ n < 1 := by nlinarith
  have hprod0 : 0 ≤ (1 - ω) * retention ρ n := mul_nonneg (by linarith) hr0
  apply holding_tendsto
  · nlinarith
  · rw [show ω + (1 - ω) * retention ρ n - ω = (1 - ω) * retention ρ n by ring, abs_lt]
    constructor <;> linarith

/-- PROVED. After one generation the holding probability is at least `ω`
(`0 ≤ r`, `0 ≤ ω ≤ 1`, `p₀ ≥ 0`). -/
theorem store_floor {r ω p₀ : ℝ} (hr : 0 ≤ r) (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1) (hp : 0 ≤ p₀)
    (t : ℕ) : ω ≤ trajA (ω + (1 - ω) * r) ω p₀ (t + 1) := by
  have hc : 0 ≤ (1 - ω) * r := mul_nonneg (by linarith) hr
  have hnn : ∀ t, 0 ≤ trajA (ω + (1 - ω) * r) ω p₀ t := by
    intro t; induction t with
    | zero => exact hp
    | succ t ih =>
      simp only [trajA]; rw [← store_is_modelA]; unfold storeStep
      have := mul_nonneg hc ih; linarith
  simp only [trajA]; rw [← store_is_modelA]; unfold storeStep
  have := mul_nonneg hc (hnn t); linarith

/-- PROVED. With a store (`0 < ω ≤ 1`), the holding probability does not tend to `0`, for any
number of teachers. -/
theorem store_no_collapse {ρ ω p₀ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hω0 : 0 < ω) (hω1 : ω ≤ 1)
    (hp : 0 ≤ p₀) (n : ℕ) :
    ¬ Tendsto (trajA (ω + (1 - ω) * retention ρ n) ω p₀) atTop (𝓝 0) := by
  intro h
  have hr := (retention_mem hρ0 hρ1 n).1
  have hev := h.eventually (gt_mem_nhds hω0)
  obtain ⟨T, hT⟩ := eventually_atTop.mp hev
  have := hT (T + 1) (by omega)
  have := store_floor hr hω0.le hω1 hp T
  linarith

/-- DEFINITION. Cumulative model with a store: `x_{t+1} = a x_t + c`, with `a = r(n) + λ` and
`c = ω K`. -/
def trajS (a c x₀ : ℝ) : ℕ → ℝ
  | 0 => x₀
  | t + 1 => a * trajS a c x₀ t + c

/-- PROVED. With `a ≥ 0`, `c ≥ 0`, `x₀ ≥ 0`, the repertoire is at least `c` after one
generation. -/
theorem cumulative_store_floor {a c x₀ : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hx : 0 ≤ x₀) (t : ℕ) :
    c ≤ trajS a c x₀ (t + 1) := by
  have hnn : ∀ t, 0 ≤ trajS a c x₀ t := by
    intro t; induction t with
    | zero => exact hx
    | succ t ih => simp only [trajS]; have := mul_nonneg ha ih; linarith
  simp only [trajS]
  have := mul_nonneg ha (hnn t)
  linarith

/-- PROVED. With a store (`c = ω K > 0`), the repertoire does not tend to `0`, for every
`a ≥ 0` (so for any number of teachers, `a = r(n) + λ`). -/
theorem cumulative_store_no_collapse {a c x₀ : ℝ} (ha : 0 ≤ a) (hc : 0 < c) (hx : 0 ≤ x₀) :
    ¬ Tendsto (trajS a c x₀) atTop (𝓝 0) := by
  intro h
  obtain ⟨T, hT⟩ := eventually_atTop.mp (h.eventually (gt_mem_nhds hc))
  have := hT (T + 1) (by omega)
  have := cumulative_store_floor ha hc.le hx T
  linarith

/-- PROVED. Closed form: `x_t - c/(1 - a) = a^t (x₀ - c/(1 - a))` (`a ≠ 1`). -/
theorem trajS_eq {a c : ℝ} (ha : a ≠ 1) (x₀ : ℝ) (t : ℕ) :
    trajS a c x₀ t - c / (1 - a) = a ^ t * (x₀ - c / (1 - a)) := by
  have h1 : 1 - a ≠ 0 := sub_ne_zero.mpr (Ne.symm ha)
  induction t with
  | zero => simp [trajS]
  | succ t ih =>
    simp only [trajS, pow_succ]
    have e : a * trajS a c x₀ t + c - c / (1 - a) = a * (trajS a c x₀ t - c / (1 - a)) := by
      field_simp; ring
    rw [e, ih]; ring

/-- PROVED. Below the old threshold (`0 ≤ a < 1`), the repertoire converges to `c / (1 - a)`. -/
theorem cumulative_store_tendsto {a c : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (x₀ : ℝ) :
    Tendsto (trajS a c x₀) atTop (𝓝 (c / (1 - a))) := by
  have e : trajS a c x₀ = fun t => a ^ t * (x₀ - c / (1 - a)) + c / (1 - a) := by
    funext t; rw [← trajS_eq ha1.ne]; ring
  rw [e]
  have := (tendsto_pow_atTop_nhds_zero_of_lt_one ha0 ha1).mul_const (x₀ - c / (1 - a))
  simpa using this.add_const (c / (1 - a))

/-- ILLUSTRATION (algebra). With `a = r(n) + λ` and `c = ω K`, `c / (1 - a)` has the algebraic form
`ω K / ((1 - ρ)^n - λ)`. It is the limit of the repertoire only when `0 ≤ a < 1`
(`cumulative_store_tendsto`). -/
theorem cumulative_store_stationary (ρ l ω K : ℝ) (n : ℕ) :
    ω * K / (1 - (retention ρ n + l)) = ω * K / ((1 - ρ) ^ n - l) := by
  unfold retention; congr 1; ring

end

end Anthro.Culture.Writing
