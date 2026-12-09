/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib

/-!
# Efficiency wages: the no-shirking condition (Shapiro and Stiglitz 1984), discrete time

A worker (a person) employed at wage `w` chooses each period whether to exert effort, at cost
`e > 0`, or to shirk. A shirker is caught with probability `q ∈ (0, 1]` and dismissed. Every
worker also loses her job for outside reasons with probability `b ∈ [0, 1)`. An unemployed
worker receives `w̄` and is hired with probability `a ≥ 0` each period. Payoffs are discounted
by `δ = 1/(1 + r)` with `r > 0`. The owners and managers who set the wage are the employers.

The values of a non-shirking employed worker (`V_N`) and an unemployed one (`V_U`) satisfy the
Bellman equations
`V_N = w - e + δ((1 - b) V_N + b V_U)`, `V_U = w̄ + δ(a V_N + (1 - a) V_U)`.
A one-shot shirker gets `V_D = w + δ((1 - b)(1 - q) V_N + (1 - (1 - b)(1 - q)) V_U)`.

## Main results

* `bellman_exists`: the Bellman equations have a solution, so the conditions are not vacuous.
* `noShirk_iff`: shirking does not pay (`V_D ≤ V_N`) iff
  `w ≥ w̄ + e + e (r + a + b)/((1 - b) q)`.
* `hire_rate`: in a steady state with unemployment rate `u ∈ (0, 1)` (hires `a u` equal
  separations `b (1 - u)`), `a + b = b / u`, so the no-shirking wage is
  `ŵ(u) = w̄ + e + e (r + b/u)/((1 - b) q)` (`noShirk_iff_unemployment`).
* `wage_tendsto_atTop`: as `u → 0⁺` the required wage grows without bound;
  `discipline_needs_unemployment`: for every wage there is an unemployment rate below which
  workers shirk. Unemployment is what makes dismissal a threat.

The continuous-time condition of Shapiro and Stiglitz is `w ≥ w̄ + e + (e/q)(r + b/u)`; the
discrete-time timing used here adds the factor `1/(1 - b)` (a dismissed shirker would have
separated anyway with probability `b`).

## References

* C. Shapiro and J. E. Stiglitz (1984), "Equilibrium unemployment as a worker discipline
  device", *American Economic Review* 74(3), 433–444.
-/

namespace FortyTwo.Economics.EfficiencyWage

open Filter Topology

/-- DEFINITION. The Bellman equations of a non-shirking employed worker and an unemployed
worker, with `δ = 1/(1 + r)`. -/
def Bellman (w e wbar a b r VN VU : ℝ) : Prop :=
  VN = w - e + (1 / (1 + r)) * ((1 - b) * VN + b * VU) ∧
    VU = wbar + (1 / (1 + r)) * (a * VN + (1 - a) * VU)

/-- DEFINITION. Value of shirking for one period, then reverting to effort. -/
noncomputable def shirkValue (w b q r VN VU : ℝ) : ℝ :=
  w + (1 / (1 + r)) * ((1 - b) * (1 - q) * VN + (1 - (1 - b) * (1 - q)) * VU)

/-- PROVED. The Bellman equations have a solution. -/
theorem bellman_exists {w e wbar a b r : ℝ} (hr : 0 < r) (ha : 0 ≤ a) (hb0 : 0 ≤ b)
    (hb1 : b < 1) : ∃ VN VU, Bellman w e wbar a b r VN VU := by
  have hr1 : (0 : ℝ) < 1 + r := by linarith
  have hK : 0 < r + a + b := by linarith
  set D := (w - e - wbar) * (1 + r) / (r + a + b)
  set VU := (wbar + a * D / (1 + r)) * (1 + r) / r
  refine ⟨VU + D, VU, ?_, ?_⟩
  · simp only [VU, D]; field_simp; ring
  · simp only [VU, D]; field_simp; ring

/-- BRIDGE (Shapiro and Stiglitz 1984, discrete-time version). For any solution of the Bellman
equations, shirking does not pay iff
`w ≥ w̄ + e + e (r + a + b)/((1 - b) q)`. -/
theorem noShirk_iff {w e wbar a b q r VN VU : ℝ} (hr : 0 < r) (ha : 0 ≤ a) (hb0 : 0 ≤ b)
    (hb1 : b < 1) (hq : 0 < q) (hB : Bellman w e wbar a b r VN VU) :
    shirkValue w b q r VN VU ≤ VN ↔ wbar + e + e * (r + a + b) / ((1 - b) * q) ≤ w := by
  obtain ⟨e1, e2⟩ := hB
  have hr1 : (0 : ℝ) < 1 + r := by linarith
  have hK : 0 < r + a + b := by linarith
  have h1b : 0 < 1 - b := by linarith
  -- the employment rent `D = V_N - V_U`
  have hD : (VN - VU) * (r + a + b) = (w - e - wbar) * (1 + r) := by
    field_simp at e1 e2
    linear_combination e1 - e2
  have hdev : VN - shirkValue w b q r VN VU = -e + (1 - b) * q * (VN - VU) / (1 + r) := by
    unfold shirkValue
    field_simp at e1 ⊢
    linear_combination e1
  have hthr : wbar + e + e * (r + a + b) / ((1 - b) * q) ≤ w ↔
      e * (r + a + b) ≤ (w - e - wbar) * ((1 - b) * q) := by
    rw [← sub_nonneg, show w - (wbar + e + e * (r + a + b) / ((1 - b) * q)) =
      ((w - e - wbar) * ((1 - b) * q) - e * (r + a + b)) / ((1 - b) * q) by
        field_simp; ring]
    rw [div_nonneg_iff]
    constructor
    · rintro (⟨h, _⟩ | ⟨_, h⟩)
      · linarith
      · nlinarith [mul_pos h1b hq]
    · intro h; left; exact ⟨by linarith, (mul_pos h1b hq).le⟩
  have hs : 0 < (1 - b) * q := mul_pos h1b hq
  have A : e * (1 + r) ≤ (1 - b) * q * (VN - VU) ↔
      e * (r + a + b) ≤ (w - e - wbar) * ((1 - b) * q) := by
    have h3 : (1 - b) * q * (VN - VU) * (r + a + b) = (w - e - wbar) * ((1 - b) * q) * (1 + r) := by
      rw [mul_assoc, hD]; ring
    constructor
    · intro h
      have h2 := mul_le_mul_of_nonneg_right h hK.le
      have h4 : e * (r + a + b) * (1 + r) ≤ (w - e - wbar) * ((1 - b) * q) * (1 + r) := by
        linarith
      exact le_of_mul_le_mul_right h4 hr1
    · intro h
      have h2 := mul_le_mul_of_nonneg_right h hr1.le
      have h4 : e * (1 + r) * (r + a + b) ≤ (1 - b) * q * (VN - VU) * (r + a + b) := by
        linarith
      exact le_of_mul_le_mul_right h4 hK
  rw [hthr, ← A, ← sub_nonneg, hdev]
  constructor
  · intro h
    have : e ≤ (1 - b) * q * (VN - VU) / (1 + r) := by linarith
    rwa [le_div_iff₀ hr1] at this
  · intro h
    have : e ≤ (1 - b) * q * (VN - VU) / (1 + r) := by rw [le_div_iff₀ hr1]; exact h
    linarith

/-- PROVED. Steady-state flows: if hires `a u` equal separations `b (1 - u)` at unemployment
rate `u > 0`, then `a + b = b / u`. -/
theorem hire_rate {a b u : ℝ} (hu : 0 < u) (hflow : a * u = b * (1 - u)) : a + b = b / u := by
  field_simp; linarith

/-- DEFINITION. The no-shirking wage at unemployment rate `u`. -/
noncomputable def nsWage (wbar e b q r u : ℝ) : ℝ := wbar + e + e * (r + b / u) / ((1 - b) * q)

/-- BRIDGE (Shapiro and Stiglitz 1984, discrete-time version). In a steady state with
unemployment rate `u ∈ (0, 1)`, shirking does not pay iff
`w ≥ ŵ(u) = w̄ + e + e (r + b/u)/((1 - b) q)`. -/
theorem noShirk_iff_unemployment {w e wbar a b q r u VN VU : ℝ} (hr : 0 < r) (ha : 0 ≤ a)
    (hb0 : 0 ≤ b) (hb1 : b < 1) (hq : 0 < q) (hu : 0 < u) (hflow : a * u = b * (1 - u))
    (hB : Bellman w e wbar a b r VN VU) :
    shirkValue w b q r VN VU ≤ VN ↔ nsWage wbar e b q r u ≤ w := by
  rw [noShirk_iff hr ha hb0 hb1 hq hB, nsWage, ← hire_rate hu hflow]
  ring_nf

/-- PROVED. As unemployment vanishes (`u → 0⁺`) the no-shirking wage grows without bound
(for `e > 0`, `b ∈ (0, 1)`, `q > 0`). -/
theorem wage_tendsto_atTop {wbar e b q r : ℝ} (he : 0 < e) (hb0 : 0 < b) (hb1 : b < 1)
    (hq : 0 < q) :
    Tendsto (fun u => nsWage wbar e b q r u) (𝓝[>] 0) atTop := by
  unfold nsWage
  have hc : 0 < e / ((1 - b) * q) := div_pos he (mul_pos (by linarith) hq)
  have h1 : Tendsto (fun u : ℝ => b / u) (𝓝[>] 0) atTop :=
    (tendsto_inv_nhdsGT_zero).const_mul_atTop hb0 |>.congr fun u => by ring
  have h2 : Tendsto (fun u : ℝ => r + b / u) (𝓝[>] 0) atTop :=
    tendsto_atTop_add_const_left _ _ h1
  have h3 : Tendsto (fun u : ℝ => e / ((1 - b) * q) * (r + b / u)) (𝓝[>] 0) atTop :=
    h2.const_mul_atTop hc
  have h4 := tendsto_atTop_add_const_left _ (wbar + e) h3
  exact h4.congr fun u => by ring

/-- PROVED. Discipline needs unemployment: for any wage `w` there is a positive unemployment
rate below which `w` is under the no-shirking wage, so (by `noShirk_iff_unemployment`) workers
shirk. -/
theorem discipline_needs_unemployment {wbar e b q r : ℝ} (he : 0 < e) (hb0 : 0 < b)
    (hb1 : b < 1) (hq : 0 < q) (w : ℝ) :
    ∃ u₀ > 0, ∀ u, 0 < u → u < u₀ → w < nsWage wbar e b q r u := by
  have h := (wage_tendsto_atTop (wbar := wbar) (r := r) he hb0 hb1 hq).eventually_gt_atTop w
  rw [Filter.Eventually, mem_nhdsGT_iff_exists_Ioo_subset] at h
  obtain ⟨u₀, hu₀, hsub⟩ := h
  exact ⟨u₀, hu₀, fun u hu hlt => hsub ⟨hu, hlt⟩⟩

end FortyTwo.Economics.EfficiencyWage
