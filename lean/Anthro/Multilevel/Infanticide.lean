/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Anthro.Multilevel.BachelorThreat
import Anthro.Family.PolygynyThreshold

/-!
# Infanticide avoidance and the bodyguard hypothesis

The hypotheses (sources in `docs/MULTILEVEL.md`): a man who takes over a unit may kill
dependent infants he did not sire, because the mother then returns to breeding sooner
(the sexual-selection hypothesis of infanticide); women therefore value a man who protects
them and their infants (the bodyguard hypothesis), and may prefer units that sit inside a larger
band where takeovers are rarer. Every actor is an individual person: a woman, a resident unit
head, an incoming man. The hypotheses come from studies of non-human primates; whether their
premises hold for any human society is THESIS.
The hypotheses (sources in `docs/MULTILEVEL.md`): a male who takes over a unit may kill
dependent infants he did not sire, because the mother then returns to breeding sooner
(the sexual-selection hypothesis of infanticide); females therefore value a male who protects
them and their infants (the bodyguard hypothesis), and may prefer units that sit inside a larger
band where takeovers are rarer. Every actor is an individual: a female, a resident leader, an
incoming male.

## Incoming male (DEFINITION, a stated model)

After a takeover with tenure `T`, a female whose infant survives resumes cycling after the
lactational delay `L`; if the infant is killed, after `d < L`. The incoming male gains `g`
per unit of tenure in which the female can conceive with him and pays `κ ≥ 0` to kill.

* `infanticide_favoured_iff` (PROVED): if tenure outlasts the lactational delay (`L ≤ T`),
  killing pays iff `κ < g (L - d)`.

## Female choice (DEFINITION, a stated model)

A female values her infant's survival at `W`. Her unit is taken over with probability `ρ / k`
in a band of `k` units (the Model-A schedule of `BachelorThreat`), and a takeover kills her
infant with probability `ι`. Each other unit costs her `cf` in feeding competition.

* `bodyguard_threshold` (BRIDGE to `Anthro.Family.PolygynyThreshold.polygyny_threshold_linear`):
  her choice between a lone unit and a unit in a band of `k` is the polygyny-threshold
  comparison with infant survival as the resource: she prefers the band iff
  `cf (k-1) / W < ι ρ (1 - 1/k)`.
* `female_prefers_band_iff` (PROVED): for `k ≥ 2`, `W > 0`, she prefers the band iff
  `cf k < W ι ρ`.
* `female_preference_mono_pressure` (PROVED): if she prefers a band of `k` at bachelor pressure
  `ρ`, she prefers it at any higher pressure; `female_optimal_band_mono_pressure` (PROVED): her
  optimal band size rises weakly with `ρ`.
* `female_wants_larger_bands` (PROVED): if `V / c ≤ W ι / cf`, every band a leader prefers to
  solitude is also preferred by the female. Where the inequality fails the sexes can disagree
  about band size (not proved here as a separate statement).
-/

namespace Anthro.Multilevel.Infanticide

noncomputable section

open Anthro.Multilevel.BachelorThreat

/-! ## The incoming male -/

/-- DEFINITION. Incoming male's gain from a female over a tenure `T`, when she resumes cycling
after `delay`: `g (T - delay)`, minus the cost `κ` if he kills. -/
def maleGain (g T delay : ℝ) : ℝ := g * (T - delay)

/-- PROVED. If tenure outlasts the lactational delay, killing pays iff `κ < g (L - d)`. -/
theorem infanticide_favoured_iff {g T L d κ : ℝ} :
    maleGain g T L < maleGain g T d - κ ↔ κ < g * (L - d) := by
  unfold maleGain
  constructor
  · intro h; linarith
  · intro h; linarith

/-! ## Female choice -/

/-- DEFINITION. A female's payoff in a unit inside a band of `k` units. -/
def femalePayoff (W ι ρ cf : ℝ) (k : ℕ) : ℝ := W * (1 - ι * ρ / k) - cf * ((k : ℝ) - 1)

/-- PROVED (identity). The female's payoff is Model A of `BachelorThreat` with value `W`
and takeover-and-kill pressure `ι ρ`. -/
theorem femalePayoff_eq (W ι ρ cf : ℝ) (k : ℕ) :
    femalePayoff W ι ρ cf k = leaderPayoff W (ι * ρ) cf k := rfl

/-- BRIDGE (polygyny threshold with protection as the resource). With linear fitness
`0 + W q` in infant survival `q`, a lone unit gives `q = 1 - ι ρ`, a unit in a band of `k`
gives `q = 1 - ι ρ / k` at feeding cost `cf (k - 1)`; the female prefers the band iff
`cf (k - 1) / W < ι ρ (1 - 1/k)`. -/
theorem bodyguard_threshold {W ι ρ cf : ℝ} (hW : 0 < W) (k : ℕ) :
    femalePayoff W ι ρ cf 1 < femalePayoff W ι ρ cf k ↔
      cf * ((k : ℝ) - 1) / W < ι * ρ * (1 - 1 / k) := by
  have h := Anthro.Family.PolygynyThreshold.polygyny_threshold_linear (a := 0) (b := W)
    (σ := cf * ((k : ℝ) - 1)) (qu := 1 - ι * ρ) (qm := 1 - ι * ρ / k) hW
  have hl : femalePayoff W ι ρ cf 1 = 0 + W * (1 - ι * ρ) := by
    unfold femalePayoff; push_cast; ring
  have hr : femalePayoff W ι ρ cf k = (0 + W * (1 - ι * ρ / k)) - cf * ((k : ℝ) - 1) := by
    unfold femalePayoff; ring
  have he : (1 - ι * ρ / k) - (1 - ι * ρ) = ι * ρ * (1 - 1 / k) := by ring
  rw [hl, hr, h, he]

/-- PROVED. For `k ≥ 2`, the female prefers a unit in a band of `k` iff `cf k < W ι ρ`. -/
theorem female_prefers_band_iff {W ι ρ cf : ℝ} {k : ℕ} (hk : 2 ≤ k) :
    femalePayoff W ι ρ cf 1 < femalePayoff W ι ρ cf k ↔ cf * k < W * (ι * ρ) := by
  rw [femalePayoff_eq, femalePayoff_eq]
  exact aggregation_gain_iff hk

/-- PROVED. Preference for a band only strengthens with bachelor pressure. -/
theorem female_preference_mono_pressure {W ι ρ ρ' cf : ℝ} (hW : 0 ≤ W) (hι : 0 ≤ ι)
    (hρ : ρ ≤ ρ') {k : ℕ} (hk : 2 ≤ k)
    (h : femalePayoff W ι ρ cf 1 < femalePayoff W ι ρ cf k) :
    femalePayoff W ι ρ' cf 1 < femalePayoff W ι ρ' cf k := by
  rw [female_prefers_band_iff hk] at h ⊢
  have : W * (ι * ρ) ≤ W * (ι * ρ') :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hρ hι) hW
  linarith

/-- PROVED. The female's optimal band size, `optSize (W ι ρ / cf)`, rises weakly with `ρ`. -/
theorem female_optimal_band_mono_pressure {W ι ρ ρ' cf : ℝ} (hW : 0 ≤ W) (hι : 0 ≤ ι)
    (hcf : 0 < cf) (hρ : ρ ≤ ρ') :
    optSize (W * (ι * ρ) / cf) ≤ optSize (W * (ι * ρ') / cf) :=
  optimal_band_size_mono_pressure hW hcf (mul_le_mul_of_nonneg_left hρ hι)

/-- PROVED. If `V / c ≤ W ι / cf` (with `c, cf > 0`, `ρ ≥ 0`), every band size `k ≥ 2` that
the leader prefers to solitude the female prefers too. -/
theorem female_wants_larger_bands {V c W ι ρ cf : ℝ} (hc : 0 < c) (hcf : 0 < cf)
    (hρ : 0 ≤ ρ) (hratio : V / c ≤ W * ι / cf) {k : ℕ} (hk : 2 ≤ k)
    (hmale : leaderPayoff V ρ c 1 < leaderPayoff V ρ c k) :
    femalePayoff W ι ρ cf 1 < femalePayoff W ι ρ cf k := by
  rw [aggregation_gain_iff hk] at hmale
  rw [female_prefers_band_iff hk]
  have hk0 : (0 : ℝ) ≤ k := by positivity
  rw [div_le_div_iff₀ hc hcf] at hratio
  -- `c k < V ρ` and `V cf ≤ W ι c` give `cf k < W ι ρ`.
  have h1 : cf * (c * k) < cf * (V * ρ) := mul_lt_mul_of_pos_left hmale hcf
  have h2 : V * cf * ρ ≤ W * ι * c * ρ := mul_le_mul_of_nonneg_right hratio hρ
  have h3 : c * (cf * k) < c * (W * (ι * ρ)) := by linarith
  exact lt_of_mul_lt_mul_left h3 hc.le

end

end Anthro.Multilevel.Infanticide
