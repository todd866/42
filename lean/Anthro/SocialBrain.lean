/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Anthro.SocialBrain.Extrapolation
import Anthro.SocialBrain.FlatSpecialCase
import Anthro.SocialBrain.LayerAudit
import Anthro.SocialBrain.Confounds
import Anthro.SocialBrain.MultilevelAudit

/-!
# Audit of the social brain hypothesis and the multilevel-society alternative

Aggregator module importing:

* `Anthro.SocialBrain.Extrapolation`: OLS optimality, prediction-weight derivation of
  `1 + 1/n + (x₀ - x̄)² / S_xx`, monotonicity in `(x₀ - x̄)²`, and back-transformation asymmetry
  (checked against `rust/social-brain`).
* `Anthro.SocialBrain.FlatSpecialCase`: time-budget group-size caps apply only to flat,
  all-pairs, code-free networks; hierarchies and universal codes exceed them without bound.
* `Anthro.SocialBrain.LayerAudit`: cumulative circle ratios strictly decrease from `r + 1`
  toward `r`, refuting constant cumulative ratios and non-monotone empirical ratio series under
  geometric-increment time budgets.
* `Anthro.SocialBrain.Confounds`: affine collinearity non-identifiability and exact
  omitted-variable bias.
* `Anthro.SocialBrain.MultilevelAudit`: symmetric audit of `Anthro.Multilevel` models
  (takeover-schedule sensitivity, Model A/B divergence, seasonality sign indeterminacy,
  pair-bond premise dependence, and comparative omitted-variable bias).

See `docs/SOCIAL_BRAIN.md` for the complete declaration/label table, empirical reproduction
summary, and ontology discussion.
-/
