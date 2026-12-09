/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Tactic

/-!
# Prestige and dominance deference, stylised

Henrich & Gil-White (2001, *The evolution of prestige: freely conferred deference as a
mechanism for enhancing the benefits of cultural transmission*, Evolution and Human Behavior
22, 165–196 [verify]).

## Model (DEFINITION)

A copier defers to a skilled model at cost `d ≥ 0` per period (yielding, gifts, praise). In a
prestige relation the copier gets access and a learning gain `g`; the model bears a cost `a`
of being copied (time, attention, lost exclusivity) and receives the deference. Either party
can leave; leaving costs the copier `e ≥ 0` (finding another place or group).

In a dominance relation the subordinate defers at cost `d` and gains nothing from it; it stays
iff staying beats leaving: `-d ≥ -e`.

## Main results

* `prestige_stable_iff` (ILLUSTRATION, definitional): the prestige exchange is stable (both
  weakly prefer it to ending it) iff `a ≤ d ≤ g`.
* `copier_threshold` (ILLUSTRATION, definitional): the copier strictly gains iff `d < g`: the
  learning gain exceeds the deference cost. `prestige_exists_iff` (PROVED): some deference level sustains the exchange iff
  `a ≤ g`.
* `dominance_stable_iff` (ILLUSTRATION, definitional): dominance deference persists iff `d ≤ e`.
* `exit_separates` (PROVED): lowering the exit cost below `d` ends dominance deference but leaves
  stable prestige deference intact. This is the stylised difference between the two.
-/

namespace Anthro.Codes.Prestige

/-- DEFINITION. Prestige exchange stable: copier's net `g - d ≥ 0`, model's net `d - a ≥ 0`. -/
def PrestigeStable (g a d : ℝ) : Prop := 0 ≤ g - d ∧ 0 ≤ d - a

/-- DEFINITION. Dominance deference persists: staying (`-d`) is no worse than leaving (`-e`). -/
def DominanceStable (d e : ℝ) : Prop := -e ≤ -d

/-- ILLUSTRATION (definitional rearrangement). The prestige exchange is stable iff
`a ≤ d ≤ g`. -/
theorem prestige_stable_iff (g a d : ℝ) : PrestigeStable g a d ↔ a ≤ d ∧ d ≤ g := by
  unfold PrestigeStable; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- ILLUSTRATION (definitional). The copier strictly gains from deferring iff the learning
gain exceeds the deference cost. -/
theorem copier_threshold (g d : ℝ) : 0 < g - d ↔ d < g := sub_pos

/-- PROVED. Some deference level sustains the exchange iff `a ≤ g`. -/
theorem prestige_exists_iff (g a : ℝ) : (∃ d, PrestigeStable g a d) ↔ a ≤ g := by
  constructor
  · rintro ⟨d, h1, h2⟩; linarith
  · intro h; exact ⟨a, by unfold PrestigeStable; constructor <;> linarith⟩

/-- ILLUSTRATION (definitional rearrangement). Dominance deference persists iff `d ≤ e`. -/
theorem dominance_stable_iff (d e : ℝ) : DominanceStable d e ↔ d ≤ e := by
  unfold DominanceStable; constructor <;> intro h <;> linarith

/-- PROVED. With exit cost `e < d`, dominance deference at `d` fails, while prestige
deference at `d` stays stable whenever `a ≤ d ≤ g` (exit cost plays no part, and the copier's
net `g - d ≥ 0 ≥ -e` is no worse than leaving). -/
theorem exit_separates {g a d e : ℝ} (he0 : 0 ≤ e) (hed : e < d) (hp : a ≤ d ∧ d ≤ g) :
    ¬ DominanceStable d e ∧ PrestigeStable g a d ∧ -e ≤ g - d := by
  refine ⟨fun h => by rw [dominance_stable_iff] at h; linarith,
    (prestige_stable_iff g a d).mpr hp, by linarith [hp.2]⟩

end Anthro.Codes.Prestige
