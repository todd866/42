/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Tactic

/-!
# Absolute war, real war, and the culminating point

C. von Clausewitz, *On War*, trans. J. J. Graham (1873) [verify]: book I on the tendency to
extremes in the abstract and its limitation by friction and the political object; book VII on
the culminating point of the attack. Stylised; the commanders are persons.

* `no_escalation_equilibrium` (PROVED): if each side's best response is to match the other's
  effort plus a margin `m > 0`, no pair of efforts is a mutual best response.
* `escalation_unbounded` (PROVED): alternating best responses grow without bound
  (`e_n = e_0 + n·m`).
* `effort_beyond_object` (PROVED): with political value `V ≥ 0` and any probability of success in
  `[0, 1]`, an effort above `V` is strictly worse than no effort: the political object bounds
  real war.
* `culminating_point` (PROVED): with offensive strength `s₀ - a·d` at distance `d` (`a > 0`) and
  resistance `σ` per unit advanced, the payoff of advancing to `d` is
  `U(d) = (s₀ - σ)d - a d²/2`; it is maximised at `d* = (s₀ - σ)/a`, and beyond `d*` every further
  advance lowers it (`advance_beyond_lowers`).
-/

namespace FortyTwo.Law.War.Escalation

/-- **PROVED. No finite equilibrium of escalation.** If best responses are `e₁ = e₂ + m` and
`e₂ = e₁ + m` with `m > 0`, there is no solution. -/
theorem no_escalation_equilibrium {m : ℝ} (hm : 0 < m) (e₁ e₂ : ℝ) :
    ¬ (e₁ = e₂ + m ∧ e₂ = e₁ + m) := by
  rintro ⟨h1, h2⟩; linarith

/-- **PROVED. Escalation is unbounded.** The sequence of alternating best responses
`e (n+1) = e n + m` exceeds every bound. -/
theorem escalation_unbounded {m : ℝ} (hm : 0 < m) (e : ℕ → ℝ) (he : ∀ n, e (n + 1) = e n + m)
    (B : ℝ) : ∃ n, B < e n := by
  have hform : ∀ n, e n = e 0 + n * m := by
    intro n; induction n with
    | zero => simp
    | succ k ih => rw [he, ih]; push_cast; ring
  obtain ⟨n, hn⟩ := exists_nat_gt ((B - e 0) / m)
  refine ⟨n, ?_⟩
  rw [hform, ← sub_lt_iff_lt_add', ← div_lt_iff₀ hm]
  exact hn

/-- **PROVED. The political object bounds effort.** With value `V ≥ 0` and success probabilities
`π e ∈ [0, 1]`, any effort `e > V` gives `π e·V - e < π 0·V - 0`. -/
theorem effort_beyond_object {V : ℝ} (hV : 0 ≤ V) (π : ℝ → ℝ) (h0 : ∀ e, 0 ≤ π e)
    (h1 : ∀ e, π e ≤ 1) {e : ℝ} (he : V < e) : π e * V - e < π 0 * V - 0 := by
  have : π e * V ≤ V := mul_le_of_le_one_left hV (h1 e)
  have : 0 ≤ π 0 * V := mul_nonneg (h0 0) hV
  linarith

/-- **DEFINITION. The attacker's payoff from advancing to distance `d`.** -/
noncomputable def advance (s₀ σ a d : ℝ) : ℝ := (s₀ - σ) * d - a * d ^ 2 / 2

/-- **PROVED. The culminating point.** With `a > 0`, `d* = (s₀ - σ)/a` maximises the payoff:
`U(d*) - U(d) = a(d - d*)²/2`. -/
theorem culminating_point {s₀ σ a : ℝ} (ha : 0 < a) (d : ℝ) :
    advance s₀ σ a ((s₀ - σ) / a) - advance s₀ σ a d = a * (d - (s₀ - σ) / a) ^ 2 / 2 := by
  unfold advance; field_simp; ring

/-- **PROVED. Beyond the culminating point, advancing lowers the payoff.** For
`(s₀ - σ)/a ≤ d < d'`, `U(d') < U(d)`. -/
theorem advance_beyond_lowers {s₀ σ a d d' : ℝ} (ha : 0 < a) (hd : (s₀ - σ) / a ≤ d)
    (hdd : d < d') : advance s₀ σ a d' < advance s₀ σ a d := by
  unfold advance
  rw [div_le_iff₀ ha] at hd
  have e : (s₀ - σ) * d - a * d ^ 2 / 2 - ((s₀ - σ) * d' - a * d' ^ 2 / 2) =
      (d' - d) * (a * (d + d') / 2 - (s₀ - σ)) := by ring
  have h2 : 0 < a * (d + d') / 2 - (s₀ - σ) := by nlinarith
  have := mul_pos (sub_pos.mpr hdd) h2
  linarith

end FortyTwo.Law.War.Escalation
