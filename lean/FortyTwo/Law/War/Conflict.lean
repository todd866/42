/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import FortyTwo.Law.War.Trap
import FortyTwo.Law.Enforcement.Reputation
import Signalling.Games.FocalPoints

/-!
# The strategy of conflict

T. C. Schelling, *The Strategy of Conflict* (1960) [verify], the parts not already covered by
`Threats` (credible threats) and `Trap` (reciprocal fear of surprise attack). Stylised; every
actor is a person.

## (a) The threat that leaves something to chance

A threatener's certain threat to fight is not credible: once defied, fighting costs him `K > 0`
against `0` for not fighting (`certain_threat_incredible`). He can instead take a step now (a
crisis move he cannot fully control) that makes war happen with probability `π` if the opponent
resists. The opponent concedes at cost `C` or resists and, with probability `π`, suffers a war
loss `Lw` (DEFINITION).

* `concedes_iff` (PROVED): the opponent concedes iff `C ≤ π·Lw`.
* `minimal_risk` (PROVED): the least sufficient probability is `π* = C/Lw`, and `π* < 1` iff
  `C < Lw`: a probabilistic threat works where a certain one is not credible.

## (b) Burning bridges

In the chicken game of `Trap` (`W > T > L > X`), suppose leader 2 moves first. Leader 1, by
removing his own option to yield before leader 2 moves, turns `L` into `W`
(`burn_bridges_gain`): limiting one's own choices helps. If both remove the option to yield,
both get `X`, the worst outcome (`both_burn`, the trap of `Trap.crash_worst`).

## (c) The rationality of irrationality

With probability `ρ` the other side is a committed type that fights whenever pushed (a
reputation type, stated here). Pushing gains `G` against a normal type and loses `Lw` against a
committed one; conceding costs `C` (DEFINITION).

* `concede_to_reputation_iff` (PROVED): the opponent concedes iff `ρ ≥ (G + C)/(G + Lw)`, a
  threshold strictly below `1` iff `C < Lw`.

## (d) Mutual hostages

On the keep-or-break engine of `FortyTwo.Law.Enforcement.Reputation`: cooperation pays `c ≥ 0` per
period; defecting gains `g` once and forfeits a hostage (a bond) worth `h`, and ends the
relationship.

* `hostage_iff` (PROVED): cooperation is optimal over every plan iff `(1 - δ)(g - h) ≤ δc`.
* `hostage_one_shot` (PROVED): in a one-shot exchange (`δ = 0`), iff `g ≤ h`.
* `mutual_hostages_iff` (PROVED): with hostages on both sides, both keep iff both conditions hold.

## (e) Tacit bargaining

With no communication, two leaders each name a division from `N` candidates and agree only if
they name the same one. Using `Signalling.Games.FocalPoints` (imported, not re-proved): if a shared
code makes exactly one division salient (an equal split, or a natural boundary), following it
agrees with probability `1`; without a code every symmetric strategy agrees with probability
`1/N`. `tacit_gain` (PROVED): the gain is exactly `1 - 1/N`.
-/

namespace FortyTwo.Law.War.Conflict

/-! ## (a) Brinkmanship -/

/-- **ILLUSTRATION. A certain threat is not credible.** Once defied, fighting gives the threatener
`-K < 0`, not fighting gives `0`. -/
theorem certain_threat_incredible {K : ℝ} (hK : 0 < K) : -K < 0 := by linarith

/-- **DEFINITION. The opponent concedes** iff conceding costs no more than the expected war loss
from resisting. -/
def Concedes (π C Lw : ℝ) : Prop := -C ≥ -(π * Lw)

/-- **DEFINITION (unfolding).** -/
theorem concedes_iff {π C Lw : ℝ} : Concedes π C Lw ↔ C ≤ π * Lw := by
  unfold Concedes; constructor <;> intro h <;> linarith

/-- **PROVED. The minimal sufficient risk.** With `Lw > 0`, the opponent concedes iff
`C/Lw ≤ π`; and `C/Lw < 1` iff `C < Lw`. -/
theorem minimal_risk {π C Lw : ℝ} (hL : 0 < Lw) :
    (Concedes π C Lw ↔ C / Lw ≤ π) ∧ (C / Lw < 1 ↔ C < Lw) := by
  rw [concedes_iff, div_le_iff₀ hL, div_lt_one hL]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-! ## (b) Burning bridges -/

open FortyTwo.Law.War.Trap

/-- **ILLUSTRATION. Limiting one's own choices helps.** The three payoff comparisons only; the
removal of the option to yield is not itself modelled as a game. Leader 2 moves first. If leader 1 can still
yield, leader 2 commits and leader 1 (yielding rather than crashing) gets `L`. If leader 1 has
removed the option to yield, leader 2 yields (`L > X` for leader 2 too) and leader 1 gets `W`.
The gain is `W - L > 0`. -/
theorem burn_bridges_gain {W T L X : ℝ} (hWT : T < W) (hTL : L < T) (hLX : X < L) :
    -- leader 1, free to choose after 2 commits, yields: `L` beats the crash `X`
    u₁ W T L X true true < u₁ W T L X false true ∧
    -- leader 2, facing a leader 1 who can only commit, yields: `L` beats `X`
    u₂ W T L X true true < u₂ W T L X true false ∧
    -- leader 1's payoff rises from `L` to `W`
    u₁ W T L X false true < u₁ W T L X true false := by
  simp only [u₁, u₂]
  exact ⟨hLX, hLX, by linarith⟩

/-- **ILLUSTRATION (restates `Trap.crash_worst`). The same move by both is the trap.** If both have removed the option to yield, each
gets `X`, less than every other outcome. -/
theorem both_burn {W T L X : ℝ} (hWT : T < W) (hTL : L < T) (hLX : X < L) (a b : Bool)
    (hab : ¬ (a = true ∧ b = true)) :
    u₁ W T L X true true < u₁ W T L X a b ∧ u₂ W T L X true true < u₂ W T L X a b :=
  crash_worst hWT hTL hLX a b hab

/-! ## (c) The rationality of irrationality -/

/-- **PROVED. Conceding to a possibly committed opponent.** With `G + Lw > 0`, the opponent
concedes (`-C ≥ (1 - ρ)G - ρLw`) iff `(G + C)/(G + Lw) ≤ ρ`. -/
theorem concede_to_reputation_iff {ρ G C Lw : ℝ} (h : 0 < G + Lw) :
    (1 - ρ) * G - ρ * Lw ≤ -C ↔ (G + C) / (G + Lw) ≤ ρ := by
  rw [div_le_iff₀ h]; constructor <;> intro h' <;> nlinarith

/-- **PROVED. The threshold is below `1` iff conceding costs less than the war loss.** -/
theorem reputation_threshold_lt_one {G C Lw : ℝ} (h : 0 < G + Lw) :
    (G + C) / (G + Lw) < 1 ↔ C < Lw := by
  rw [div_lt_one h]; constructor <;> intro h' <;> linarith

/-! ## (d) Mutual hostages -/

open FortyTwo.Law.Enforcement.Reputation

/-- **DEFINITION. The hostage problem**: keep `c` with weight `δ`; break for `c + g - h` once. -/
noncomputable def hostage (c g h δ : ℝ) : Problem := ⟨c, δ, c + g - h, 0⟩

/-- **PROVED. Hostages make cooperation self-enforcing** iff `(1 - δ)(g - h) ≤ δc`. -/
theorem hostage_iff {c g h δ : ℝ} (hc : 0 ≤ c) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    (∀ plan, (hostage c g h δ).value plan ≤ (hostage c g h δ).value Problem.keepAlways) ↔
      (1 - δ) * (g - h) ≤ δ * c := by
  rw [Problem.keep_optimal_iff ⟨hc, hδ0, hδ1, le_rfl, zero_lt_one⟩]
  show c + g - h ≤ (1 - 0) * (c / (1 - δ)) ↔ _
  have h1 : 0 < 1 - δ := by linarith
  rw [sub_zero, one_mul, le_div_iff₀ h1]
  constructor <;> intro h' <;> nlinarith

/-- **PROVED. One-shot hostages**: with `δ = 0`, iff the hostage is worth at least the gain. -/
theorem hostage_one_shot {c g h : ℝ} (hc : 0 ≤ c) :
    (∀ plan, (hostage c g h 0).value plan ≤ (hostage c g h 0).value Problem.keepAlways) ↔
      g ≤ h := by
  rw [hostage_iff hc le_rfl zero_lt_one]
  constructor <;> intro h' <;> linarith

/-- **PROVED. Mutual hostages.** Two leaders each hold a hostage from the other, with the same
`δ`. Both keep their side optimally iff each one's hostage covers his net gain from defecting.
The honour-culture analogue, where a visible yield forfeits standing, is
`honour_equilibrium_exists_iff` in `Anthro.PoliticalEconomy.HonourCulture` (not imported). -/
theorem mutual_hostages_iff {c₁ g₁ h₁ c₂ g₂ h₂ δ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hδ0 : 0 ≤ δ)
    (hδ1 : δ < 1) :
    ((∀ plan, (hostage c₁ g₁ h₁ δ).value plan ≤ (hostage c₁ g₁ h₁ δ).value Problem.keepAlways) ∧
      ∀ plan, (hostage c₂ g₂ h₂ δ).value plan ≤ (hostage c₂ g₂ h₂ δ).value Problem.keepAlways) ↔
      (1 - δ) * (g₁ - h₁) ≤ δ * c₁ ∧ (1 - δ) * (g₂ - h₂) ≤ δ * c₂ := by
  rw [hostage_iff hc₁ hδ0 hδ1, hostage_iff hc₂ hδ0 hδ1]

/-! ## (e) Tacit bargaining -/

open Unification.Signalling.GameTheory.FocalPoints

/-- **PROVED. The value of a salient division.** With `N` candidate divisions and a shared code
making exactly one salient: some symmetric strategy agrees with itself with probability `1`, and
without a code every symmetric strategy agrees with any strategy with probability `1/N`; the
gain is `1 - 1/N`. -/
theorem tacit_gain {N : ℕ} {β : Type*} [DecidableEq β] (ℓ : Fin N → β) (h : ∃! i, Focal ℓ i) :
    (∃ p, Invariant ℓ p ∧ IsDist p ∧ coord p p = 1) ∧
      ∀ p q : Fin N → ℝ, Invariant (fun _ : Fin N => ()) p → IsDist p → IsDist q →
        1 - coord p q = 1 - 1 / N := by
  obtain ⟨h1, h2⟩ := code_value ℓ h
  exact ⟨h1, fun p q hp hpd hqd => by rw [h2 p q hp hpd hqd]⟩

end FortyTwo.Law.War.Conflict
