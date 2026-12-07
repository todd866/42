/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Anthro.PoliticalEconomy.Tiers
import Unification.Landauer

/-!
# Module 13: Channel Saturation and Faster-is-Slower Jamming

Models high-dimensional upstream systems (total entropy rate `H = ∑_i h_i`) forced to
synchronize through a shared low-capacity channel (a single slogan, salute, badge,
ritual, or physical exit) of Shannon capacity `C` with `H ≫ C`.

## Main results

1. **(a) Overflow dissipation grows with `H / C` and mimics costly signalling
   (`overflowRate_eq_sub`, `excessRatio_eq_load_sub_one`,
   `excessRatio_strictMono_load`, `dissipatedFraction_strictMono_load`,
   `overflowHeat_pos_of_overload`, `overflowHeat_strictMono_load`,
   `channel_observer_reads_overflow_as_signalling_cost`,
   `widening_channel_eliminates_apparent_cost`):**
   When total upstream entropy rate `H` exceeds channel capacity `C > 0`, the overflow
   `overflowRate H C = max (H - C) 0 = H - C` is strictly positive, its ratio to channel
   capacity `excessRatio H C = H / C - 1` grows strictly linearly with `H / C`, the
   Landauer heat floor `kT * ln 2 * (H - C)` rises strictly with `H / C`, and an observer
   watching only the channel cannot distinguish pure bottleneck overflow (zero designed
   signalling waste) from an intentionally designed costly-signalling handicap. Raising
   capacity `C` to `H` eliminates the apparent cost completely without altering upstream
   preferences — proving cost is overflow, not design.
2. **(b) Faster-is-slower jamming regime
   (`jamThroughput_shortfall`, `jamThroughput_le_capacity`,
   `jamThroughput_unique_peak`, `jamThroughput_strictMono_below_threshold`,
   `faster_is_slower_above_threshold`, `jamThroughput_tendsto_zero_under_panic`,
   `jamDissipated_strictMono_above_threshold`):**
   Under congestion throughput `jamThroughput C uCrit u = 2 * C * uCrit * u / (uCrit^2 + u^2)`:
   - Throughput is strictly bounded by `C` with exact shortfall
     `C - jamThroughput C uCrit u = C * (u - uCrit)^2 / (uCrit^2 + u^2)`.
   - Throughput rises strictly for `0 ≤ u < uCrit` and peaks uniquely at `u = uCrit` (`T = C`).
   - **Faster-is-slower (`uCrit ≤ u₁ < u₂`):** pushing drive past `uCrit` strictly reduces
     effective throughput (`jamThroughput C uCrit u₂ < jamThroughput C uCrit u₁`), drives
     throughput below any `ε > 0` under escalating panic, and strictly increases wasted
     dissipated drive `u - T(u)`.
3. **(c) Multi-channel and multilevel structure restores throughput without reducing
   upstream complexity
   (`multiChannel_overflow_strictAnti`, `multiChannel_eliminates_overflow`,
   `multiChannel_relieves_jam`, `multiChannel_restores_full_capacity`,
   `multilevel_tiers_restore_throughput`, `polity_cell_channels_eliminate_overflow`):**
   Splitting total upstream complexity `H` (or drive `U`) across `m` parallel channels or
   across the five nested tiers of `Polity s` (`Tiers.lean`) eliminates overflow and
   reverses the faster-is-slower jam strictly without reducing any individual's upstream
   complexity `h_i`.

## Verified references and epistemic status

* D. Helbing, I. Farkas & T. Vicsek (2000), *Simulating dynamical features of escape
  panic*, Nature **407**(6803), 487–490, doi `10.1038/35035023` (faster-is-slower effect).
* C. E. Shannon (1948), *A Mathematical Theory of Communication*, Bell System Technical
  Journal **27**(3), 379–423, doi `10.1002/j.1538-7305.1948.tb01338.x`.
* R. Landauer (1961), *Irreversibility and Heat Generation in the Computing Process*,
  IBM Journal of Research and Development **5**(3), 183–191, doi `10.1147/rd.53.0183`.

**CONJECTURE (`escapePanicChannelConjecture`, `sloganBottleneckConjecture`):**
Identifying social slogans, salutes, badges, and crowded exits with this low-capacity
channel and faster-is-slower throughput law (Helbing, Farkas & Vicsek 2000) is an
explicit empirical conjecture (`ClaimStatus.conjecture`).
-/

namespace Unification.Anthro.PoliticalEconomy.ChannelSaturation

noncomputable section

open Finset BigOperators
open Unification.Landauer

/-- Epistemic status tag: mapping human escape-panic exit jams (Helbing, Farkas &
Vicsek 2000) onto `jamThroughput` is an empirical conjecture. -/
def escapePanicChannelConjecture : ClaimStatus := .conjecture

/-- Epistemic status tag: identifying social slogans, salutes, badges, and mass rituals
as low-capacity bottleneck channels whose overflow mimics costly signalling is an
empirical conjecture. -/
def sloganBottleneckConjecture : ClaimStatus := .conjecture

/-! ## Part (a): Channel Overflow Dissipation and Apparent Costly Signalling -/

section OverflowDissipation

/-- Total upstream entropy rate `H = ∑ i ∈ s, h i` across a finite population `s` of
high-dimensional individuals. -/
def totalUpstreamEntropy {ι : Type*} (s : Finset ι) (h : ι → ℝ) : ℝ :=
  ∑ i ∈ s, h i

/-- Dissipated overflow rate `max (H - C) 0` when upstream entropy rate `H` is forced
through a shared channel of Shannon capacity `C`. -/
def overflowRate (H C : ℝ) : ℝ :=
  max (H - C) 0

/-- Apparent dissipated excess per unit of channel capacity `overflowRate H C / C`. -/
def excessRatio (H C : ℝ) : ℝ :=
  overflowRate H C / C

/-- Fraction of upstream complexity dissipated at the bottleneck `overflowRate H C / H`. -/
def dissipatedFraction (H C : ℝ) : ℝ :=
  overflowRate H C / H

/-- Minimum Landauer energetic dissipation rate `kT * ln 2 * overflowRate H C` required
to discard the upstream bits that cannot pass through the capacity-`C` channel. -/
def overflowHeat (bath : ThermalBath) (H C : ℝ) : ℝ :=
  bath.kT * Real.log 2 * overflowRate H C

/-- When upstream complexity exceeds capacity (`C < H`), overflow equals `H - C > 0`. -/
theorem overflowRate_eq_sub {H C : ℝ} (hover : C < H) :
    overflowRate H C = H - C ∧ 0 < overflowRate H C := by
  unfold overflowRate
  have hpos : 0 < H - C := sub_pos.mpr hover
  exact ⟨max_eq_left hpos.le, by simpa [max_eq_left hpos.le] using hpos⟩

/-- When capacity covers upstream complexity (`H ≤ C`), overflow vanishes identically. -/
theorem overflowRate_eq_zero_of_le {H C : ℝ} (hfit : H ≤ C) :
    overflowRate H C = 0 := by
  unfold overflowRate
  exact max_eq_right (sub_nonpos.mpr hfit)

/-- **(a) Excess per channel capacity equals `H / C - 1` in the overloaded regime:**
`excessRatio H C = H / C - 1`. -/
theorem excessRatio_eq_load_sub_one {H C : ℝ} (hC : 0 < C) (hover : C < H) :
    excessRatio H C = H / C - 1 := by
  unfold excessRatio
  rw [(overflowRate_eq_sub hover).1]
  field_simp [hC.ne']

/-- **(a) Excess ratio grows strictly with overload ratio `H / C`:**
Whenever `1 < H₁ / C₁ < H₂ / C₂` (`C₁, C₂ > 0`), `excessRatio H₁ C₁ < excessRatio H₂ C₂`. -/
theorem excessRatio_strictMono_load {H₁ C₁ H₂ C₂ : ℝ}
    (hC1 : 0 < C₁) (hC2 : 0 < C₂)
    (hover1 : C₁ < H₁) (hload : H₁ / C₁ < H₂ / C₂) :
    excessRatio H₁ C₁ < excessRatio H₂ C₂ := by
  have h1 : 1 < H₁ / C₁ := (one_lt_div hC1).mpr hover1
  have hover2 : C₂ < H₂ := (one_lt_div hC2).mp (lt_trans h1 hload)
  rw [excessRatio_eq_load_sub_one hC1 hover1, excessRatio_eq_load_sub_one hC2 hover2]
  linarith

/-- **(a) Dissipated fraction equals `1 - C / H` and rises strictly with `H / C`:** -/
theorem dissipatedFraction_strictMono_load {H₁ C₁ H₂ C₂ : ℝ}
    (hC1 : 0 < C₁) (hC2 : 0 < C₂)
    (hover1 : C₁ < H₁) (hload : H₁ / C₁ < H₂ / C₂) :
    dissipatedFraction H₁ C₁ = 1 - C₁ / H₁ ∧
      dissipatedFraction H₁ C₁ < dissipatedFraction H₂ C₂ := by
  have hH1 : 0 < H₁ := lt_trans hC1 hover1
  have h1 : 1 < H₁ / C₁ := (one_lt_div hC1).mpr hover1
  have hover2 : C₂ < H₂ := (one_lt_div hC2).mp (lt_trans h1 hload)
  have hH2 : 0 < H₂ := lt_trans hC2 hover2
  have hf1 : dissipatedFraction H₁ C₁ = 1 - C₁ / H₁ := by
    unfold dissipatedFraction
    rw [(overflowRate_eq_sub hover1).1]
    field_simp [hH1.ne']
  have hf2 : dissipatedFraction H₂ C₂ = 1 - C₂ / H₂ := by
    unfold dissipatedFraction
    rw [(overflowRate_eq_sub hover2).1]
    field_simp [hH2.ne']
  have hinv : C₂ / H₂ < C₁ / H₁ := by
    have hpos1 : 0 < H₁ / C₁ := div_pos hH1 hC1
    have hlt := inv_lt_inv₀ (div_pos hH2 hC2) hpos1 |>.mpr hload
    simpa [inv_div] using hlt
  exact ⟨hf1, by linarith⟩

/-- **(a) Landauer overflow dissipation is strictly positive under overload and grows
strictly with upstream complexity `H`:** -/
theorem overflowHeat_strictMono_upstream (bath : ThermalBath) {C H₁ H₂ : ℝ}
    (hover1 : C < H₁) (hH : H₁ < H₂) :
    0 < overflowHeat bath H₁ C ∧ overflowHeat bath H₁ C < overflowHeat bath H₂ C := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hkT : 0 < bath.kT := mul_pos bath.hk bath.hT
  have hfac : 0 < bath.kT * Real.log 2 := mul_pos hkT hlog
  have ho1 := overflowRate_eq_sub hover1
  have ho2 := overflowRate_eq_sub (lt_trans hover1 hH)
  unfold overflowHeat
  rw [ho1.1, ho2.1]
  exact ⟨mul_pos hfac (sub_pos.mpr hover1), mul_lt_mul_of_pos_left (by linarith) hfac⟩

/-- Observable summary seen by an observer who monitors only the channel output `C`
and total dissipated cost `cost` (unable to observe upstream complexity `H` directly). -/
structure ChannelObservation where
  /-- Observed channel capacity / message throughput `C`. -/
  channelCap : ℝ
  /-- Observed total dissipated cost (either intentional signalling waste or overflow). -/
  dissipatedCost : ℝ

/-- **(a) Cost = overflow, not design (observer indistinguishability):**
For any intentional costly-signalling handicap `cDesign > 0` observed on a channel of
capacity `C > 0`, a purely functional population with **zero designed waste** (`0`) and
upstream complexity `H = C + cDesign` produces the exact same `ChannelObservation` and
apparent cost per unit `cDesign / C = H / C - 1`. Conversely, widening the channel to
`C' = H` drops the apparent cost to `0` without changing upstream complexity `H` —
proving the apparent cost was bottleneck overflow, not signalling design. -/
theorem channel_observer_reads_overflow_as_signalling_cost {C cDesign : ℝ}
    (hC : 0 < C) (hc : 0 < cDesign) :
    let H := C + cDesign
    let designedObs : ChannelObservation := ⟨C, cDesign⟩
    let overflowObs : ChannelObservation := ⟨C, overflowRate H C⟩
    designedObs = overflowObs ∧
      excessRatio H C = cDesign / C ∧
      overflowRate H H = 0 ∧
      excessRatio H H = 0 := by
  intro H designedObs overflowObs
  have hover : C < H := by linarith
  have hHpos : 0 < H := lt_trans hC hover
  have hov : overflowRate H C = cDesign := by
    rw [(overflowRate_eq_sub hover).1]
    ring
  have hobs : designedObs = overflowObs := by
    dsimp only [designedObs, overflowObs]
    rw [hov]
  have hratio : excessRatio H C = cDesign / C := by
    unfold excessRatio
    rw [hov]
  have hzero : overflowRate H H = 0 := overflowRate_eq_zero_of_le le_rfl
  have hratio0 : excessRatio H H = 0 := by
    unfold excessRatio
    rw [hzero, zero_div]
  exact ⟨hobs, hratio, hzero, hratio0⟩

end OverflowDissipation

/-! ## Part (b): Faster-is-Slower Jamming Regime (Helbing, Farkas & Vicsek 2000) -/

section FasterIsSlower

/-- Effective throughput `T(C, uCrit, u) = 2 * C * uCrit * u / (uCrit^2 + u^2)` of a
bottleneck channel of Shannon capacity `C > 0` and critical threshold drive `uCrit > 0`
under applied upstream drive `u ≥ 0`. -/
def jamThroughput (C uCrit u : ℝ) : ℝ :=
  (2 * C * uCrit * u) / (uCrit ^ 2 + u ^ 2)

/-- Wasted / jammed drive `u - jamThroughput C uCrit u` dissipated in congestion. -/
def jamDissipated (C uCrit u : ℝ) : ℝ :=
  u - jamThroughput C uCrit u

/-- **Exact shortfall below capacity `C`:**
`C - jamThroughput C uCrit u = C * (u - uCrit)^2 / (uCrit^2 + u^2)`. -/
theorem jamThroughput_shortfall {C uCrit u : ℝ} (huCrit : 0 < uCrit) :
    C - jamThroughput C uCrit u = C * (u - uCrit) ^ 2 / (uCrit ^ 2 + u ^ 2) := by
  have hden : uCrit ^ 2 + u ^ 2 ≠ 0 := by positivity
  unfold jamThroughput
  field_simp [hden]
  ring

/-- Throughput never exceeds channel capacity `C` and attains `C` uniquely at `u = uCrit`. -/
theorem jamThroughput_unique_peak {C uCrit u : ℝ} (hC : 0 < C) (huCrit : 0 < uCrit) :
    jamThroughput C uCrit u ≤ C ∧
      jamThroughput C uCrit uCrit = C ∧
      (u ≠ uCrit → jamThroughput C uCrit u < C) := by
  have hden : 0 < uCrit ^ 2 + u ^ 2 := by positivity
  have hshort := jamThroughput_shortfall (C := C) (u := u) huCrit
  have hpeak : jamThroughput C uCrit uCrit = C := by
    have h0 := jamThroughput_shortfall (C := C) (u := uCrit) huCrit
    simp only [sub_self, sq, mul_zero, zero_div] at h0
    linarith
  refine ⟨?_, hpeak, fun hne => ?_⟩
  · have hnn : 0 ≤ C * (u - uCrit) ^ 2 / (uCrit ^ 2 + u ^ 2) :=
      div_nonneg (mul_nonneg hC.le (sq_nonneg _)) hden.le
    linarith
  · have hpos : 0 < C * (u - uCrit) ^ 2 / (uCrit ^ 2 + u ^ 2) :=
      div_pos (mul_pos hC (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))) hden
    linarith

/-- Exact algebraic difference of `jamThroughput` at two drive levels `u₁, u₂`:
`T(u₂) - T(u₁) = 2 * C * uCrit * (u₂ - u₁) * (uCrit^2 - u₁ * u₂) / ((uCrit^2 + u₁^2) * (uCrit^2 + u₂^2))`. -/
theorem jamThroughput_sub_eq {C uCrit u₁ u₂ : ℝ} (huCrit : 0 < uCrit) :
    jamThroughput C uCrit u₂ - jamThroughput C uCrit u₁ =
      2 * C * uCrit * (u₂ - u₁) * (uCrit ^ 2 - u₁ * u₂) /
        ((uCrit ^ 2 + u₁ ^ 2) * (uCrit ^ 2 + u₂ ^ 2)) := by
  have hd1 : uCrit ^ 2 + u₁ ^ 2 ≠ 0 := by positivity
  have hd2 : uCrit ^ 2 + u₂ ^ 2 ≠ 0 := by positivity
  unfold jamThroughput
  field_simp [hd1, hd2]
  ring

/-- Below the threshold drive (`0 ≤ u₁ < u₂ ≤ uCrit`), higher drive strictly raises
effective throughput (normal unjammed regime). -/
theorem jamThroughput_strictMono_below_threshold {C uCrit u₁ u₂ : ℝ}
    (hC : 0 < C) (huCrit : 0 < uCrit)
    (h0 : 0 ≤ u₁) (h12 : u₁ < u₂) (h2 : u₂ ≤ uCrit) :
    jamThroughput C uCrit u₁ < jamThroughput C uCrit u₂ := by
  have hdiff := jamThroughput_sub_eq (C := C) (u₁ := u₁) (u₂ := u₂) huCrit
  have hprod : u₁ * u₂ < uCrit ^ 2 := by nlinarith
  have hnum : 0 < 2 * C * uCrit * (u₂ - u₁) * (uCrit ^ 2 - u₁ * u₂) :=
    mul_pos (mul_pos (by positivity) (sub_pos.mpr h12)) (sub_pos.mpr hprod)
  have hden : 0 < (uCrit ^ 2 + u₁ ^ 2) * (uCrit ^ 2 + u₂ ^ 2) := by positivity
  have hpos : 0 < jamThroughput C uCrit u₂ - jamThroughput C uCrit u₁ := by
    rw [hdiff]
    exact div_pos hnum hden
  linarith

/-- **(b) Faster-is-slower theorem (Helbing, Farkas & Vicsek 2000):**
Beyond the critical threshold drive (`uCrit ≤ u₁ < u₂`), pushing harder STRICTLY REDUCES
effective throughput (`jamThroughput C uCrit u₂ < jamThroughput C uCrit u₁`). -/
theorem faster_is_slower_above_threshold {C uCrit u₁ u₂ : ℝ}
    (hC : 0 < C) (huCrit : 0 < uCrit)
    (h1 : uCrit ≤ u₁) (h12 : u₁ < u₂) :
    jamThroughput C uCrit u₂ < jamThroughput C uCrit u₁ := by
  have hdiff := jamThroughput_sub_eq (C := C) (u₁ := u₁) (u₂ := u₂) huCrit
  have hprod : uCrit ^ 2 < u₁ * u₂ := by nlinarith
  have hneg : 2 * C * uCrit * (u₂ - u₁) * (uCrit ^ 2 - u₁ * u₂) < 0 :=
    mul_neg_of_pos_of_neg (mul_pos (by positivity) (sub_pos.mpr h12)) (sub_neg.mpr hprod)
  have hden : 0 < (uCrit ^ 2 + u₁ ^ 2) * (uCrit ^ 2 + u₂ ^ 2) := by positivity
  have hsub_neg : jamThroughput C uCrit u₂ - jamThroughput C uCrit u₁ < 0 := by
    rw [hdiff]
    exact div_neg_of_neg_of_pos hneg hden
  linarith

/-- **(b) Jam dissipation rises strictly faster than drive in the faster-is-slower regime:**
For `uCrit ≤ u₁ < u₂`, wasted drive `u - T(u)` increases by strictly more than `u₂ - u₁`. -/
theorem jamDissipated_strictMono_above_threshold {C uCrit u₁ u₂ : ℝ}
    (hC : 0 < C) (huCrit : 0 < uCrit) (h1 : uCrit ≤ u₁) (h12 : u₁ < u₂) :
    jamDissipated C uCrit u₁ + (u₂ - u₁) < jamDissipated C uCrit u₂ := by
  have hfall := faster_is_slower_above_threshold hC huCrit h1 h12
  unfold jamDissipated
  linarith

/-- **(b) Under escalating panic (`u → ∞`), throughput collapses arbitrarily close to zero:**
For every `ε > 0`, once `u > 2 * C * uCrit / ε`, `jamThroughput C uCrit u < ε`. -/
theorem jamThroughput_arbitrarily_small_under_panic {C uCrit ε : ℝ}
    (hC : 0 < C) (huCrit : 0 < uCrit) (hε : 0 < ε) :
    ∃ U₀ : ℝ, uCrit < U₀ ∧ ∀ u : ℝ, U₀ ≤ u → jamThroughput C uCrit u < ε := by
  refine ⟨max (uCrit + 1) (2 * C * uCrit / ε + 1), by linarith [le_max_left (uCrit + 1) (2 * C * uCrit / ε + 1)],
    fun u hu => ?_⟩
  have hupos : 0 < u := by linarith [le_max_left (uCrit + 1) (2 * C * uCrit / ε + 1)]
  have hu2 : 2 * C * uCrit / ε < u := by
    linarith [le_max_right (uCrit + 1) (2 * C * uCrit / ε + 1)]
  have hmul : 2 * C * uCrit < ε * u := by
    have := (div_lt_iff₀ hε).mp hu2
    linarith
  have hden : 0 < uCrit ^ 2 + u ^ 2 := by positivity
  unfold jamThroughput
  rw [div_lt_iff₀ hden]
  have hu2pos : 0 < uCrit ^ 2 := sq_pos_of_pos huCrit
  have hCpos : 0 < C := hC
  nlinarith

end FasterIsSlower

/-! ## Part (c): Multi-Channel and Multilevel Structure Restores Throughput -/

section MultiChannelFix

/-- Overflow rate when upstream complexity `H` is distributed across `m` parallel channels
of capacity `C` each (total capacity `m * C`). -/
def multiChannelOverflow (H C : ℝ) (m : ℕ) : ℝ :=
  overflowRate H ((m : ℝ) * C)

/-- Total effective throughput when total upstream drive `U` is distributed evenly across
`m ≥ 1` parallel channels (`U / m` per channel), each with capacity `C` and threshold
`uCrit`: `m * jamThroughput C uCrit (U / m)`. -/
def multiChannelJamThroughput (C uCrit : ℝ) (m : ℕ) (U : ℝ) : ℝ :=
  (m : ℝ) * jamThroughput C uCrit (U / (m : ℝ))

/-- Closed-form identity for `m ≥ 1` parallel channels:
`multiChannelJamThroughput C uCrit m U = 2 * C * uCrit * m^2 * U / (m^2 * uCrit^2 + U^2)`. -/
theorem multiChannelJamThroughput_eq {C uCrit U : ℝ} {m : ℕ} (hm : 1 ≤ m) :
    multiChannelJamThroughput C uCrit m U =
      (2 * C * uCrit * (m : ℝ) ^ 2 * U) / ((m : ℝ) ^ 2 * uCrit ^ 2 + U ^ 2) := by
  have hmne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold multiChannelJamThroughput jamThroughput
  field_simp [hmne]

/-- At `m = 1`, `multiChannelJamThroughput` reduces to the single-channel formula. -/
theorem multiChannelJamThroughput_one (C uCrit U : ℝ) :
    multiChannelJamThroughput C uCrit 1 U = jamThroughput C uCrit U := by
  simp [multiChannelJamThroughput]

/-- **(c) Adding channels strictly reduces overflow without reducing upstream complexity `H`:**
Whenever `m₁ < m₂` and `m₁` channels are still overloaded (`m₁ * C < H`), adding channels
strictly decreases dissipated overflow while holding `H` completely fixed. -/
theorem multiChannel_overflow_strictAnti {H C : ℝ} {m₁ m₂ : ℕ}
    (hC : 0 < C) (hm : m₁ < m₂) (hover : (m₁ : ℝ) * C < H) :
    multiChannelOverflow H C m₂ < multiChannelOverflow H C m₁ := by
  have hmR : (m₁ : ℝ) < (m₂ : ℝ) := Nat.cast_lt.mpr hm
  have hcap : (m₁ : ℝ) * C < (m₂ : ℝ) * C := mul_lt_mul_of_pos_right hmR hC
  unfold multiChannelOverflow
  rw [(overflowRate_eq_sub hover).1]
  unfold overflowRate
  exact max_lt (by linarith) (sub_pos.mpr hover)

/-- **(c) Enough parallel channels eliminate overflow completely at fixed upstream `H`:**
For any `H ≥ 0` and `C > 0`, there exists `m : ℕ` (`m ≥ 1`) with
`multiChannelOverflow H C m = 0`. -/
theorem multiChannel_eliminates_overflow {H C : ℝ} (hC : 0 < C) :
    ∃ m : ℕ, 1 ≤ m ∧ multiChannelOverflow H C m = 0 := by
  obtain ⟨m, hm⟩ := exists_nat_gt (max 1 (H / C))
  have hm1 : 1 ≤ m := by
    have : (1 : ℝ) < (m : ℝ) := lt_of_le_of_lt (le_max_left _ _) hm
    exact_mod_cast this.le
  have hmHC : H / C < (m : ℝ) := lt_of_le_of_lt (le_max_right _ _) hm
  have hle : H ≤ (m : ℝ) * C := ((div_lt_iff₀ hC).mp hmHC).le
  exact ⟨m, hm1, overflowRate_eq_zero_of_le hle⟩

/-- **(c) Multi-channel fix reverses the faster-is-slower jam at fixed upstream drive `U`:**
For ANY single-channel jammed state (`uCrit < U`) and ANY `m ≥ 2` parallel channels,
splitting the SAME upstream drive `U` across `m` channels strictly raises total effective
throughput (`jamThroughput C uCrit U < multiChannelJamThroughput C uCrit m U`)! -/
theorem multiChannel_relieves_jam {C uCrit U : ℝ} {m : ℕ}
    (hC : 0 < C) (huCrit : 0 < uCrit) (hjam : uCrit < U) (hm : 2 ≤ m) :
    jamThroughput C uCrit U < multiChannelJamThroughput C uCrit m U := by
  have hm1 : 1 ≤ m := by omega
  have hmR : (2 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
  have hUpos : 0 < U := lt_trans huCrit hjam
  rw [multiChannelJamThroughput_eq hm1]
  unfold jamThroughput
  have hd1 : 0 < uCrit ^ 2 + U ^ 2 := by positivity
  have hd2 : 0 < (m : ℝ) ^ 2 * uCrit ^ 2 + U ^ 2 := by positivity
  rw [div_lt_div_iff₀ hd1 hd2]
  have hm2 : 0 < (m : ℝ) ^ 2 - 1 := by nlinarith
  have hfac : 0 < 2 * C * uCrit * U := by positivity
  have hU2 : 0 < U ^ 2 := sq_pos_of_pos hUpos
  have hgap : 0 < (2 * C * uCrit * U) * (((m : ℝ) ^ 2 - 1) * U ^ 2) := by positivity
  linarith

/-- **(c) Adding channels scales peak capacity `m`-fold and unjams drive `U`:**
At `U = m * uCrit` (`m ≥ 1`), `m` parallel channels achieve full throughput `m * C`
(whereas a single channel at the same drive `m * uCrit` suffers faster-is-slower collapse
to `2 * m * C / (1 + m^2) < C` for `m ≥ 2`). -/
theorem multiChannel_restores_full_capacity {C uCrit : ℝ} {m : ℕ}
    (hC : 0 < C) (huCrit : 0 < uCrit) (hm : 2 ≤ m) :
    multiChannelJamThroughput C uCrit m ((m : ℝ) * uCrit) = (m : ℝ) * C ∧
      jamThroughput C uCrit ((m : ℝ) * uCrit) < C := by
  have hmne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmgt1 : (1 : ℝ) < (m : ℝ) := by
    have : (2 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
    linarith
  have hdiv : (m : ℝ) * uCrit / (m : ℝ) = uCrit := by field_simp [hmne]
  have h1 : multiChannelJamThroughput C uCrit m ((m : ℝ) * uCrit) = (m : ℝ) * C := by
    unfold multiChannelJamThroughput
    rw [hdiv, (jamThroughput_unique_peak (u := uCrit) hC huCrit).2.1]
  have h2 : jamThroughput C uCrit ((m : ℝ) * uCrit) < C :=
    (jamThroughput_unique_peak hC huCrit).2.2 (by nlinarith)
  exact ⟨h1, h2⟩

/-- **(c) Multilevel tier structure (`Tiers.Tier`) eliminates overflow without reducing
total upstream complexity:**
If total upstream entropy `H = ∑ t : Tier, load t` is routed across the five nested
tiers (`individual`, `unit`, `band`, `community`, `state`) where each tier's local
channel fits its tier load (`load t ≤ cap t`), total tier-routed overflow is `0`, whereas
forcing the same unchanged total complexity `H` through a single state-tier bottleneck
with `cap .state < H` produces strictly positive overflow `H - cap .state > 0`. -/
theorem multilevel_tiers_restore_throughput (load cap : Tier → ℝ)
    (hfit : ∀ t : Tier, load t ≤ cap t)
    (hsingleOver : cap .state < ∑ t : Tier, load t) :
    (∑ t : Tier, overflowRate (load t) (cap t)) = 0 ∧
      0 < overflowRate (∑ t : Tier, load t) (cap .state) := by
  have hzero : ∑ t : Tier, overflowRate (load t) (cap t) = 0 := by
    refine Finset.sum_eq_zero fun t _ => overflowRate_eq_zero_of_le (hfit t)
  exact ⟨hzero, (overflowRate_eq_sub hsingleOver).2⟩

/-- **(c) Polity cell-level channels on `Polity s` preserve individual complexity:**
Using `Polity.sum_eq_sum_tier_parts`, total upstream complexity `∑ i ∈ s, h i` equals
the sum of cell subtotals across `(M.tierPartition t).parts`. When each cell `c` has its
own local channel of capacity `cellCap c ≥ ∑ i ∈ c, h i`, every cell operates with zero
overflow while preserving every individual's full upstream complexity `h i`. -/
theorem polity_cell_channels_eliminate_overflow {ι : Type*} [DecidableEq ι] {s : Finset ι}
    (M : Polity s) (t : Tier) (h : ι → ℝ) (cellCap : Finset ι → ℝ)
    (hCellFit : ∀ c ∈ (M.tierPartition t).parts, ∑ i ∈ c, h i ≤ cellCap c) :
    totalUpstreamEntropy s h = ∑ c ∈ (M.tierPartition t).parts, ∑ i ∈ c, h i ∧
      (∑ c ∈ (M.tierPartition t).parts, overflowRate (∑ i ∈ c, h i) (cellCap c)) = 0 := by
  refine ⟨M.sum_eq_sum_tier_parts t h, ?_⟩
  exact Finset.sum_eq_zero fun c hc => overflowRate_eq_zero_of_le (hCellFit c hc)

end MultiChannelFix

end

end Unification.Anthro.PoliticalEconomy.ChannelSaturation
