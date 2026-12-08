/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Anthro.LifeHistory.DualInheritance
import Anthro.LifeHistory.EulerLotka
import Anthro.LifeHistory.ForceOfSelection
import Anthro.LifeHistory.Grandmother
import Anthro.LifeHistory.Hamilton
import Anthro.LifeHistory.Leslie
import Anthro.LifeHistory.SexRatio
import Anthro.LifeHistory.SmithFretwell

/-!
# Life history and kin selection

Classical results of human evolutionary biology, stated over finite populations and finite
schedules: the Euler–Lotka equation, Hamilton's rule from the Price equation with
regression-defined cost, benefit and relatedness, Fisher's sex-ratio principle, and a
post-reproductive-survival model. See `docs/LIFE_HISTORY.md` for labels and sources.
The Price equation itself (single-level and multilevel) is upstream in
`Unification.Anthro.Price` and is not restated here.
-/
