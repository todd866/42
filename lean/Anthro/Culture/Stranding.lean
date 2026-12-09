/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Anthro.Culture.Stranding.Network
import Anthro.Culture.Stranding.Equilibrium
import Anthro.Culture.Stranding.Threshold
import Anthro.Culture.Stranding.Refugia

/-!
# Coastal Network Contraction and Ecological Stranding

Aggregator for `Anthro.Culture.Stranding.*`. Composes ecological yield and network
connectivity (`Network`, bridged to `Unification.Anthro.Nested` and
`Anthro.Culture.Ratchet`) with the Tasmania cultural-evolution model
(`Anthro.Culture.Tasmania`) to prove:

1. Effective connected population `N_eff` falls when ecological yield or network
   connectivity drops with the other coordinate non-increasing (`Network`).
2. Equilibrium skill falls when ecological yield or connectivity falls (with the other
   coordinate non-increasing), **with individual learning ability held constant**
   (`Equilibrium`, guardrail theorem
   `equilibriumSkill_falls_with_yield_constant_learningAbility`).
3. High-skill technologies face an exact critical yield threshold and exhibit hysteresis
   under a stated relearning shortfall (`Threshold`).
4. In a two-region system under identical learning ability, a region no lower in yield or
   connectivity and strictly higher in at least one attains strictly higher equilibrium
   skill, and a technology threshold straddling the two regions' effective populations is
   maintained in one and not the other (`Refugia`, bridged to `Anthro.Foraging.IdealFree`).

See `docs/STRANDING.md` for labels, verified empirical sources, ontology notes, and
divergences from the empirical record.
-/
