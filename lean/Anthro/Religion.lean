/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Anthro.Religion.UndefinedGood
import Anthro.Religion.RulingsAndDrift
import Anthro.Religion.ClassicalPilots

/-!
# Religious Law as Pedagogical Projections of an Undefined Good (`Unification.Anthro.Religion`)

Aggregator module for the formalization of religious legal reasoning structures:

* `Unification.Anthro.Religion.UndefinedGood`: The undefined-good primitive, non-exhaustion
  by any finite projection family, monotone/strict shrinking of consistent regions without
  finite arrival, and the finger-for-moon authority-gradient trap (reusing
  `PoliticalEconomy.RulesAndGood` and `AuthorityGradient`).
* `Unification.Anthro.Religion.RulingsAndDrift`: Derivation of circumstance-dependent rulings
  from fixed pedagogical projections, quadratic multi-projection optimality, drift decay of
  frozen ruling codes, informal workarounds, and active interpretive override (reusing
  `PoliticalEconomy.RuleLifecycle`, with accurate historiographical treatment of
  *insidād bāb al-ijtihād*, Hallaq 1984).
* `Unification.Anthro.Religion.ClassicalPilots`: Uncontested classical pilots (Ramadan
  fasting *rukhṣah*, shortened travel prayer *qaṣr*) and cross-tradition compressions
  (Matthew 22:37–40, Augustine *In epistulam Ioannis* 7.8, *Mishnah Eduyot* 1:5 minority
  preservation, *Bavli Sanhedrin* 21b / Maimonides *Guide* III.26 *taʿamei ha-mitzvot*).

Every identification of a scriptural or historical text with a formal projection is
explicitly tagged `ClaimStatus.conjecture`.
-/
