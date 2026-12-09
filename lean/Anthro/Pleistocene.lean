/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Anthro.Pleistocene.EcologicalForms
import Anthro.Pleistocene.SeasonalSnapshot
import Anthro.Pleistocene.SampleBias
import Anthro.Pleistocene.EgalitarianEquilibrium

/-!
# Late Pleistocene Social Organisation Beyond the Nomadic-Egalitarian Model

Aggregator for the formalisation of M. Singh & L. Glowacki (2022), "Human social organization
during the Late Pleistocene: Beyond the nomadic-egalitarian model", *Evolution and Human Behavior*
43(5): 418–431, doi `10.1016/j.evolhumbehav.2022.07.003`.

Modules:
* `Anthro.Pleistocene.EcologicalForms` — ecological dependence of optimal social forms
  (economic defendability, storage condition, non-universality of any single form).
* `Anthro.Pleistocene.SeasonalSnapshot` — exact single-season census distinguishing probability,
  measured flatness of single-season readouts, and Graeber–Wengrow seasonal switching.
* `Anthro.Pleistocene.SampleBias` — exact habitat selection bias via the Price covariance identity
  and `PreservationOperator`, vanishing iff organisational form is independent of habitat.
* `Anthro.Pleistocene.EgalitarianEquilibrium` — coexistence of egalitarian and hierarchical
  equilibria under reverse dominance, display-flatness splitting, and exit-option bounds.

See `docs/PLEISTOCENE.md` for the full declaration / statement / label table, module links, and
ontology assessment.
-/
