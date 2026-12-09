/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Anthro.Behaviour.Conformist

/-!
# Ethnic markers as coordination codes, stylised

McElreath, Boyd & Richerson (2003, *Shared norms and the evolution of ethnic markers*, Current
Anthropology 44, 122–130 [verify]). The model below is a stylised version, not theirs.

## Model (DEFINITION)

People hold one of two coordination norms. An interaction pays `b > 0` when the partners'
norms match and `0` otherwise. A marker (dress, dialect, ornament) is neutral: it has no
effect on payoffs except through partner choice. Displaying it costs `c ≥ 0`.

* Without the marker a person meets a partner whose norm matches with probability `p₀`.
* With the marker a person interacts with others who display the same marker; among them the
  share holding the person's norm is the association `x`.

Expected payoffs: `b p₀` without the marker, `b x - c` with it.

**Association dynamics under assortment.** Among those displaying the marker, holders of the
norm associated with it earn `b x`, holders of the other norm earn `b (1 - x)`. Each generation,
people switch norms by payoff-biased imitation at rate `k`:
`x' = x + k x (1 - x) (b x - b (1 - x)) = x + (k b) x (1 - x)(2x - 1)`. This is the conformist
recursion of `Anthro.Behaviour.Conformist` with strength `D = k b`.

## Main results (PROVED unless marked)

* `marker_favoured_iff` (ILLUSTRATION, a rearrangement): displaying the marker pays strictly
  more iff `b (x - p₀) > c`: the gain from better norm matching exceeds the cost of the marker.
* `uncorrelated_never`: a marker with no association beyond chance (`x ≤ p₀`) is never
  favoured when it has a cost.
* `assortment_step` (ILLUSTRATION, algebra): the association dynamics are the conformist
  recursion with `D = k b`.
* `association_reinforces`: for `0 < k b ≤ 1`, an association above one half rises monotonically
  to `1`; one below one half falls to `0` (it becomes an association with the other norm).
* `eventually_favoured`: if `b (1 - p₀) > c` and the association starts above one half, the
  marker is eventually favoured and stays favoured.
-/

namespace Anthro.Culture.Markers

open Filter Topology Anthro.Behaviour.Conformist

noncomputable section

/-- DEFINITION. Payoff with the marker. -/
def withMarker (b c x : ℝ) : ℝ := b * x - c

/-- DEFINITION. Payoff without the marker. -/
def withoutMarker (b p₀ : ℝ) : ℝ := b * p₀

/-- ILLUSTRATION (rearrangement of the payoffs). The marker pays strictly more iff
`b (x - p₀) > c`. -/
theorem marker_favoured_iff (b c x p₀ : ℝ) :
    withoutMarker b p₀ < withMarker b c x ↔ c < b * (x - p₀) := by
  unfold withMarker withoutMarker; constructor <;> intro h <;> linarith

/-- PROVED. With `b ≥ 0`, a costly marker whose association is no better than chance
(`x ≤ p₀`) is never favoured. -/
theorem uncorrelated_never {b c x p₀ : ℝ} (hb : 0 ≤ b) (hc : 0 < c) (hx : x ≤ p₀) :
    ¬ withoutMarker b p₀ < withMarker b c x := by
  rw [marker_favoured_iff]
  have : b * (x - p₀) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb (by linarith)
  linarith

/-- DEFINITION. One generation of payoff-biased norm switching among marker bearers. -/
def assort (k b x : ℝ) : ℝ := x + k * x * (1 - x) * (b * x - b * (1 - x))

/-- ILLUSTRATION (algebra). The association dynamics are the conformist recursion with
strength `k b`. -/
theorem assortment_step (k b x : ℝ) : assort k b x = conform (k * b) x := by
  unfold assort conform; ring

/-- PROVED. For `0 < k b ≤ 1`, an association starting in `(1/2, 1]` rises monotonically to
`1`; one starting in `[0, 1/2)` falls to `0`. -/
theorem association_reinforces {k b x₀ : ℝ} (h0 : 0 < k * b) (h1 : k * b ≤ 1) :
    (1 / 2 < x₀ → x₀ ≤ 1 →
      Monotone (orbit (k * b) x₀) ∧ Tendsto (orbit (k * b) x₀) atTop (𝓝 1)) ∧
    (0 ≤ x₀ → x₀ < 1 / 2 → Tendsto (orbit (k * b) x₀) atTop (𝓝 0)) :=
  ⟨fun hx hx1 => conform_tendsto_one h0 h1 hx hx1,
    fun hx0 hx => conform_tendsto_zero h0 h1 hx0 hx⟩

/-- PROVED. If `b (1 - p₀) > c` and the association starts in `(1/2, 1]` with `0 < k b ≤ 1`,
the marker is favoured from some generation on. -/
theorem eventually_favoured {k b c p₀ x₀ : ℝ} (h0 : 0 < k * b) (h1 : k * b ≤ 1)
    (hx : 1 / 2 < x₀) (hx1 : x₀ ≤ 1) (hgain : c < b * (1 - p₀)) :
    ∀ᶠ t in atTop, withoutMarker b p₀ < withMarker b c (orbit (k * b) x₀ t) := by
  have hlim := (conform_tendsto_one h0 h1 hx hx1).2
  have hcont : Tendsto (fun t => b * (orbit (k * b) x₀ t - p₀)) atTop (𝓝 (b * (1 - p₀))) :=
    (hlim.sub_const p₀).const_mul b
  filter_upwards [hcont.eventually (lt_mem_nhds hgain)] with t ht
  exact (marker_favoured_iff _ _ _ _).mpr ht

end

end Anthro.Culture.Markers
