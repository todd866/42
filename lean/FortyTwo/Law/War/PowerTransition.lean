/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import FortyTwo.Law.War.Commitment

/-!
# The rising and the ruling power

Thucydides, *History of the Peloponnesian War* 1.23, trans. R. Crawley (1874) [verify]; the name
"Thucydides trap" is from G. Allison, *Destined for War* (2017) [verify]. Stylised; it extends
`FortyTwo.Law.War.Commitment`. The leaders are persons. The claim that most historical cases of
this kind ended in war is THESIS and is not encoded.

Model (DEFINITION). The ruling leader (leader 1) holds power `p_t` that falls by `Δ ≥ 0` each
period over the transition. In each period the comparison of `Commitment` is made one step ahead:
war now at `p_t`, against peace with the whole good now and, from next period, the war value at
`p_t - Δ` plus `κ ≥ 0` per period that a binding promise device (a side payment or an
institution) lets the rising leader guarantee (NAMED PREMISE: the one-step-ahead comparison;
later shifts are taken one period at a time). Accepting relative decline costs the ruler `b ≥ 0`
in the period it does so (its backing-down cost).

* `war_iff` (PROVED): war is strictly better for the ruler iff
  `δ(Δ - κ) + (1 - δ)b > (1 - δ)(1 - p_t + c₁)`.
* `war_mono_speed` (PROVED): with `δ ≥ 0`, if war occurs at speed `Δ` it occurs at every faster
  speed. `war_mono_cost` (PROVED): with `δ < 1`, if war occurs at backing-down cost `b` it occurs
  at every larger cost.
* `slow_transition_peace` (PROVED): with `T > 0`, `p' ≤ p` and `δ < 1`, if the shift `p - p'` is
  spread over `T` periods with `δ((p - p')/T - κ) + (1 - δ)b ≤ (1 - δ)(1 - p + c₁)`, the ruler
  prefers peace in every period, since the condition is hardest at the start, when its power is
  greatest.
* `exists_slow_enough` (PROVED): if `(1 - δ)b < (1 - δ)(1 - p + c₁)`, `δ > 0` and `κ ≥ 0`, some
  `T > 0` makes that opening condition hold. (Combined with `slow_transition_peace`, given
  `p' ≤ p` and `δ < 1`, the peace then holds in every period.)
* `escape_iff` (PROVED): a promise device restores peace iff
  `δ(Δ - κ) + (1 - δ)b ≤ (1 - δ)(1 - p_t + c₁)`, i.e. iff
  `κ ≥ Δ - ((1 - δ)(1 - p_t + c₁) - (1 - δ)b)/δ`
  (for `δ > 0`).
-/

namespace FortyTwo.Law.War.PowerTransition

/-- **DEFINITION. The ruler prefers war** in a period with power `pt`, per-period shift `Δ`,
promise strength `κ` and backing-down cost `b`. -/
def PrefersWar (pt Δ κ b c₁ δ : ℝ) : Prop :=
  (1 - δ) * (1 - b) + δ * ((pt - Δ) - c₁ + κ) < pt - c₁

/-- **PROVED. The war condition.** -/
theorem war_iff {pt Δ κ b c₁ δ : ℝ} :
    PrefersWar pt Δ κ b c₁ δ ↔ (1 - δ) * (1 - pt + c₁) < δ * (Δ - κ) + b - δ * b := by
  unfold PrefersWar; constructor <;> intro h <;> nlinarith

/-- **PROVED. Faster shifts make war more likely** (`δ ≥ 0`). -/
theorem war_mono_speed {pt Δ Δ' κ b c₁ δ : ℝ} (hδ : 0 ≤ δ) (hΔ : Δ ≤ Δ')
    (h : PrefersWar pt Δ κ b c₁ δ) : PrefersWar pt Δ' κ b c₁ δ := by
  unfold PrefersWar at *; nlinarith

/-- **PROVED. A larger backing-down cost makes war more likely** (`δ < 1`). -/
theorem war_mono_cost {pt Δ κ b b' c₁ δ : ℝ} (hδ : δ < 1) (hb : b ≤ b')
    (h : PrefersWar pt Δ κ b c₁ δ) : PrefersWar pt Δ κ b' c₁ δ := by
  unfold PrefersWar at *; nlinarith

/-- **PROVED. A slow transition keeps the peace in every period.** Power falls from `p` by
`Δ = (p - p')/T` per period, so `p_t = p - t·Δ ≤ p`. If the condition holds at the start, the
ruler prefers peace in every period `t`. -/
theorem slow_transition_peace {p p' c₁ δ b κ : ℝ} {T : ℕ} (hT : 0 < T) (hpp : p' ≤ p)
    (hδ1 : δ < 1)
    (h : δ * ((p - p') / T - κ) + b - δ * b ≤ (1 - δ) * (1 - p + c₁)) (t : ℕ) :
    ¬ PrefersWar (p - t * ((p - p') / T)) ((p - p') / T) κ b c₁ δ := by
  rw [war_iff, not_lt]
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have hΔ : 0 ≤ (p - p') / T := div_nonneg (by linarith) hT'.le
  have : 0 ≤ (1 - δ) * (t * ((p - p') / T)) :=
    mul_nonneg (by linarith) (mul_nonneg (Nat.cast_nonneg t) hΔ)
  nlinarith

/-- **PROVED. A slow enough start exists** when `b(1 - δ) < (1 - δ)(1 - p + c₁)` (that is,
the backing-down cost alone does not force war), `δ > 0` and `κ ≥ 0`: some `T > 0` makes the
opening condition of `slow_transition_peace` hold. -/
theorem exists_slow_enough {p p' c₁ δ b κ : ℝ} (hδ0 : 0 < δ) (hκ : 0 ≤ κ)
    (hb : b - δ * b < (1 - δ) * (1 - p + c₁)) :
    ∃ T : ℕ, 0 < T ∧ δ * ((p - p') / T - κ) + b - δ * b ≤ (1 - δ) * (1 - p + c₁) := by
  set gap := (1 - δ) * (1 - p + c₁) - (b - δ * b) with hgap
  have hg : 0 < gap := by linarith
  obtain ⟨T, hT⟩ := exists_nat_gt (δ * |p - p'| / gap)
  have hT0 : (0 : ℝ) < T := lt_of_le_of_lt (by positivity) hT
  refine ⟨T, by exact_mod_cast hT0, ?_⟩
  have h1 : δ * |p - p'| < gap * T := by rw [div_lt_iff₀ hg] at hT; linarith
  have h2 : δ * ((p - p') / T) ≤ gap := by
    rw [mul_div_assoc', div_le_iff₀ hT0]
    have : δ * (p - p') ≤ δ * |p - p'| := mul_le_mul_of_nonneg_left (le_abs_self _) hδ0.le
    linarith
  nlinarith

/-- **PROVED. The escape from the trap.** With `δ > 0`, a promise device of strength `κ` keeps the
peace iff `Δ - ((1 - δ)(1 - p_t + c₁) - (1 - δ)b)/δ ≤ κ`. -/
theorem escape_iff {pt Δ κ b c₁ δ : ℝ} (hδ : 0 < δ) :
    ¬ PrefersWar pt Δ κ b c₁ δ ↔ Δ - ((1 - δ) * (1 - pt + c₁) - (b - δ * b)) / δ ≤ κ := by
  rw [war_iff, not_lt]
  constructor
  · intro h
    have : Δ - κ ≤ ((1 - δ) * (1 - pt + c₁) - (b - δ * b)) / δ := by
      rw [le_div_iff₀ hδ]; nlinarith
    linarith
  · intro h
    have : Δ - κ ≤ ((1 - δ) * (1 - pt + c₁) - (b - δ * b)) / δ := by linarith
    rw [le_div_iff₀ hδ] at this
    nlinarith

end FortyTwo.Law.War.PowerTransition
