/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Anthro.Ecology.TrophicAnchor.TrophicChain
import Anthro.Ecology.TrophicAnchor.DryingFeedback
import Anthro.Ecology.TrophicAnchor.GlacialForcing
import Anthro.Ecology.TrophicAnchor.AfricaContrast
import Anthro.Ecology.TrophicAnchor.FoodWebIndeterminacy
import Anthro.Ecology.TrophicAnchor.LandscapeOfFear

/-!
# Apex predators anchor inland ecosystems

Aggregator for the `Anthro.Ecology.TrophicAnchor` library:

* `Anthro.Ecology.TrophicAnchor.TrophicChain` — flat four-compartment Lotka–Volterra equilibrium
  special case (`V, H_m, H_M, P`), trophic cascade on predator removal, under-grazing on
  megaherbivore removal, exact sign condition on removing both, and sequence timing predictions.
  Imports `Unification.StateFormation.Yield` from `whole`.
* `Anthro.Ecology.TrophicAnchor.DryingFeedback` — threshold-linear moisture-recycling feedback,
  critical cover `V*(f)`, self-sustaining dry basin, wet recovery, hysteresis, weak-feedback
  uniqueness converse, and order-dependent basin selection coupled to `TrophicChain`. Reuses
  `Anthro.Appetite.SetPoint`.
* `Anthro.Ecology.TrophicAnchor.GlacialForcing` — additive glacial forcing decomposition
  `F = F_orbital + F_ghg + F_ice + F_land`, direct and feedback-amplified land-term bounds,
  strict minority share bound, and representative LGM witness.
* `Anthro.Ecology.TrophicAnchor.AfricaContrast` — human–predator encounter decision via
  `Unification.Anthro.ErrorManagement` from `whole`, co-adaptation immunity under `β ≤ α`,
  cognitive-capacity and prior-exposure avoidance-learning threshold lemmas, jump-scare arrival,
  and predator extirpation mortality threshold in `TrophicChain`.
* `Anthro.Ecology.TrophicAnchor.FoodWebIndeterminacy` — general `n`-species press-perturbation
  response as an inverse community-matrix entry, exact signed sum over simple directed web paths,
  four-species chain Jacobian as the single-path special case, and two strictly dissipative
  five-species webs with identical four-guild lumping and opposite vegetation-response signs
  (cf. Yodzis 1988).
* `Anthro.Ecology.TrophicAnchor.LandscapeOfFear` — spatial foraging load across `k` patches via
  `Anthro.Foraging.IdealFree` and `Anthro.PoliticalEconomy.ChannelSaturation`: removing predators
  concentrates grazing onto the top patch at constant total herbivore density, pushing local
  forcing past a `DryingFeedback` threshold into positive channel overflow and drying collapse.

See `docs/TROPHIC_ANCHOR.md` for the full declaration / statement / label table, five-stage
thesis framing, sourced literature, sediment-core discrimination test, and ontology section.
-/
