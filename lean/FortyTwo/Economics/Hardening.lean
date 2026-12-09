/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import FortyTwo.Economics.Hardening.Saturation
import FortyTwo.Economics.Hardening.Complementarity
import FortyTwo.Economics.Hardening.PublicSignal
import FortyTwo.Economics.Hardening.Concentration

/-!
# Loss of Cooperation Through the Hardening of Defences

Aggregator for `FortyTwo.Economics.Hardening.*`:

* `FortyTwo.Economics.Hardening.Saturation`: saturation shortfall `max 0 (N - C)`, one-step
  difference-quotient kink at capacity, per-issuer balance-sheet kink in notes-to-specie, and
  reserve pooling.
* `FortyTwo.Economics.Hardening.Complementarity`: `n`-person hardening complementarity, multiple
  strict Nash equilibria (`allCredit` and `allSpecie`), strict Pareto dominance and negative-sum
  cooperation loss, exact tipping fraction `(uC - uS) / d`, and extension of
  `FortyTwo.Economics.BankRuns` (cf. Diamond and Dybvig 1983).
* `FortyTwo.Economics.Hardening.PublicSignal`: tipping-fraction shift under a public credit-cost
  announcement, basin flip from credit to specie, multi-shock threshold crossing, and
  focal-point selection via `Signalling.Games.FocalPoints`.
* `FortyTwo.Economics.Hardening.Concentration`: single-point-of-failure capacity loss, variance
  loading (`σ²` vs `σ² / k`), and Shannon information concentration via `Unification.Landauer`
  and `Unification.MeasurementCentre`.

See `docs/HARDENING.md` for the declaration table, labels, historiography of the Panic of 1837
(THESIS), empirical kink prediction and data availability, and ontology discussion.
-/
