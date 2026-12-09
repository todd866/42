/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Anthro.Ecology.TrophicAnchor.TrophicChain
import Anthro.Ecology.TrophicAnchor.DryingFeedback
import Anthro.Ecology.TrophicAnchor.GlacialForcing
import Anthro.Ecology.TrophicAnchor.AfricaContrast

/-!
# Apex predators anchor inland ecosystems

Aggregator for the `Anthro.Ecology.TrophicAnchor` library:

* `Anthro.Ecology.TrophicAnchor.TrophicChain` — four-compartment Lotka–Volterra equilibrium
  chain (`V, H_m, H_M, P`), trophic cascade on predator removal, under-grazing on megaherbivore
  removal, exact sign condition on removing both, and sequence timing predictions. Imports
  `Unification.StateFormation.Yield` from `whole`.
* `Anthro.Ecology.TrophicAnchor.DryingFeedback` — threshold-linear moisture-recycling feedback,
  critical cover `V*(f)`, self-sustaining dry basin, wet recovery, hysteresis, weak-feedback
  contraction converse, and order-dependent basin selection coupled to `TrophicChain`. Reuses
  `Anthro.Appetite.SetPoint`.
* `Anthro.Ecology.TrophicAnchor.GlacialForcing` — additive glacial forcing decomposition
  `F = F_orbital + F_ghg + F_ice + F_land`, direct and feedback-amplified land-term bounds,
  strict minority share bound, and representative LGM witness.
* `Anthro.Ecology.TrophicAnchor.AfricaContrast` — human–predator encounter decision via
  `Unification.Anthro.ErrorManagement` from `whole`, co-adaptation immunity under `β ≤ α`,
  immediate takeover on sudden arrival, fast-capability crossing witness, and predator
  extirpation mortality threshold in `TrophicChain`.

See `docs/TROPHIC_ANCHOR.md` for the full declaration / statement / label table, sourced
objections and allies, sediment-core discrimination test, and ontology section.
-/
