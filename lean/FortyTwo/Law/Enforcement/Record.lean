/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The cost of a criminal record: deterrence against reintegration

A stated model, not a published one. A person with a criminal record earns `w - r` in legal work
instead of `w`, `r ≥ 0`. All actors are persons: someone deciding whether to offend for the first
time, and someone with a record deciding whether to offend again.

## Recidivism

A person with a record who can gain `y` per period from offending, facing expected sanction `σ`
per period, reoffends iff `y > w - r + σ` (DEFINITION).

* `recid_threshold_strictAnti` (ILLUSTRATION, algebra): the threshold `w - r + σ` strictly falls as `r` rises.
* `recid_uniform` (ILLUSTRATION, algebra): with gains spread uniformly on `[0, Y]` and the threshold inside, the
  share who reoffend is `1 - (w - r + σ)/Y`, rising in `r` with slope `1/Y`.

## Record length

Keep a record for `T ≥ 0` years (DEFINITION). Two effects, both NAMED PREMISES of the stated
model:

* deterrence: the benefit from first offences prevented is `θ` times the present value of the
  record's wage loss, `θ·r(1 - e^{-λT})/λ` at discount rate `λ > 0`; writing `α = θr/λ`, the
  benefit is `α(1 - e^{-λT})`;
* reintegration: each year a person carries a record costs `β > 0` in extra reoffending.

Social loss `L(T) = -α(1 - e^{-λT}) + βT` (the rate `λ` is written `ν` in Lean).

* `record_optimum` (PROVED): if `β < αλ`, the record length `T* = log(αλ/β)/λ > 0` minimises `L`
  over all `T`; it is the unique point where the marginal deterrence `αλe^{-λT}` equals `β`.
* `record_corner` (PROVED): if `β ≥ αλ`, no record (`T = 0`) is optimal among `T ≥ 0`.
* `optimum_rises_with_r` (PROVED): with `α = θr/λ` (`θ > 0`), `T* = log(θr/β)/λ`, strictly
  increasing in `r` at fixed `β`.

Reading (THESIS): a record deters only through a loss that discounting caps, while the cost of
blocked reintegration grows with every year the record is kept; hence a finite optimal length.
Note that in this model `β` itself rises with `r` (by `recid_uniform`), which pulls `T*` the
other way; the net effect is not settled here.
-/

namespace FortyTwo.Law.Enforcement.Record

open Real

/-- **DEFINITION. Reoffending.** -/
def Reoffends (w r σ y : ℝ) : Prop := w - r + σ < y

/-- **ILLUSTRATION (algebra). The recidivism threshold falls as the record's wage penalty rises.** -/
theorem recid_threshold_strictAnti {w σ r r' : ℝ} (h : r < r') : w - r' + σ < w - r + σ := by
  linarith

/-- **PROVED. Anyone who reoffends at penalty `r` also reoffends at a larger penalty.** -/
theorem reoffends_mono {w σ y r r' : ℝ} (h : r ≤ r') (hy : Reoffends w r σ y) :
    Reoffends w r' σ y := by
  unfold Reoffends at *; linarith

/-- **ILLUSTRATION (algebra). Uniform gains.** With gains uniform on `[0, Y]` (`Y > 0`) and threshold
`x = w - r + σ ∈ [0, Y]`, the share who reoffend is `(Y - x)/Y = 1 - (w - r + σ)/Y`. -/
theorem recid_uniform {w r σ Y : ℝ} (hY : 0 < Y) :
    (Y - (w - r + σ)) / Y = 1 - (w - r + σ) / Y := by
  field_simp

/-- **DEFINITION. Social loss of a record kept `T` years.** -/
noncomputable def loss (α β ν T : ℝ) : ℝ := -α * (1 - exp (-ν * T)) + β * T

/-- **DEFINITION. The interior optimum** `T* = log(αλ/β)/λ`. -/
noncomputable def optLength (α β ν : ℝ) : ℝ := log (α * ν / β) / ν

/-- **PROVED. The interior optimum.** With `λ, β > 0` and `β < αλ`, `T* > 0` and
`L(T*) ≤ L(T)` for every real `T`. -/
theorem record_optimum {α β ν : ℝ} (hν : 0 < ν) (hβ : 0 < β) (hαβ : β < α * ν) :
    0 < optLength α β ν ∧ ∀ T, loss α β ν (optLength α β ν) ≤ loss α β ν T := by
  have hα : 0 < α := by
    by_contra h; rw [not_lt] at h; nlinarith
  have hq : 1 < α * ν / β := by rw [lt_div_iff₀ hβ]; linarith
  have hq0 : 0 < α * ν / β := by linarith
  set T₀ := optLength α β ν with hT₀
  -- `exp(-λ T*) = β/(αλ)`
  have hexp : exp (-ν * T₀) = β / (α * ν) := by
    rw [hT₀, optLength, show -ν * (log (α * ν / β) / ν) = -log (α * ν / β) by
      field_simp, exp_neg, exp_log hq0, inv_div]
  refine ⟨div_pos (log_pos hq) hν, fun T => ?_⟩
  unfold loss
  -- `exp(-λT) = exp(-λT*) · exp(-λ(T - T*)) ≥ exp(-λT*)(1 - λ(T - T*))`
  have hsplit : exp (-ν * T) = exp (-ν * T₀) * exp (-(ν * (T - T₀))) := by
    rw [← exp_add]; ring_nf
  have hlb : 1 - ν * (T - T₀) ≤ exp (-(ν * (T - T₀))) := by
    have := add_one_le_exp (-(ν * (T - T₀))); linarith
  have hpos : 0 < exp (-ν * T₀) := exp_pos _
  have key : exp (-ν * T₀) * (1 - ν * (T - T₀)) ≤ exp (-ν * T) := by
    rw [hsplit]; exact mul_le_mul_of_nonneg_left hlb hpos.le
  rw [hexp] at key
  have e1 : α * (β / (α * ν) * (1 - ν * (T - T₀))) = β / ν - β * (T - T₀) := by
    field_simp
  have key' : α * (β / (α * ν) * (1 - ν * (T - T₀))) ≤ α * exp (-ν * T) :=
    mul_le_mul_of_nonneg_left key hα.le
  rw [e1] at key'
  have e2 : α * exp (-ν * T₀) = β / ν := by rw [hexp]; field_simp
  nlinarith

/-- **PROVED. The corner.** With `α ≥ 0` and `β ≥ αλ`, keeping no record is optimal
among `T ≥ 0`. -/
theorem record_corner {α β ν : ℝ} (hα : 0 ≤ α) (hαβ : α * ν ≤ β) {T : ℝ}
    (hT : 0 ≤ T) : loss α β ν 0 ≤ loss α β ν T := by
  unfold loss
  have h1 : 1 - ν * T ≤ exp (-ν * T) := by
    have := add_one_le_exp (-ν * T); linarith
  have h2 : α * (1 - ν * T) ≤ α * exp (-ν * T) := mul_le_mul_of_nonneg_left h1 hα
  have h3 : α * ν * T ≤ β * T := mul_le_mul_of_nonneg_right hαβ hT
  simp only [mul_zero, exp_zero, sub_self]
  nlinarith

/-- **PROVED. The optimum lengthens with the wage penalty.** With `α = θr/λ`, `T* = log(θr/β)/λ`,
and for `0 < r < r'` (with `θ, β, λ > 0`) it is strictly larger at `r'`. -/
theorem optimum_rises_with_r {θ β ν r r' : ℝ} (hθ : 0 < θ) (hβ : 0 < β) (hν : 0 < ν)
    (hr : 0 < r) (hrr : r < r') :
    optLength (θ * r / ν) β ν = log (θ * r / β) / ν ∧
      optLength (θ * r / ν) β ν < optLength (θ * r' / ν) β ν := by
  have e : ∀ x, θ * x / ν * ν / β = θ * x / β := by intro x; field_simp
  unfold optLength
  rw [e r, e r']
  refine ⟨rfl, div_lt_div_of_pos_right ?_ hν⟩
  apply log_lt_log (by positivity)
  apply div_lt_div_of_pos_right _ hβ
  nlinarith

end FortyTwo.Law.Enforcement.Record
