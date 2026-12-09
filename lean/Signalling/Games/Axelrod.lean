/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Signalling.Games.Axelrod.CollectiveStability
import Signalling.Games.Axelrod.ClusterInvasion
import Signalling.Games.Axelrod.NiceProvocable
import Signalling.Games.Axelrod.NeutralDrift
import Signalling.Games.Axelrod.ErrorsAndWSLS

/-!
# Repeated Prisoner's Dilemma: Collective Stability, Clustering, and Counter-Results

Aggregator for the formalisation of Axelrod's *The Evolution of Cooperation* (1984) and its
principal game-theoretic counter-results (Boyd & Lorberbaum 1987; Nowak & Sigmund 1992, 1993):

* `Signalling.Games.Axelrod.CollectiveStability` — collective stability of tit-for-tat
  (`w ≥ max((T - R)/(T - P), (T - R)/(R - S))`) and always-defect, bridging to
  `Signalling.Games.CooperationRules` and `Signalling.Games.GrimTrigger`.
* `Signalling.Games.Axelrod.ClusterInvasion` — invasion of always-defect by a tit-for-tat
  cluster (`p > (1 - w)(P - S) / ((R - P) + (1 - w)(P - S))`), the ratchet against clustered
  defectors, and the live-and-let-live illustration.
* `Signalling.Games.Axelrod.NiceProvocable` — nice collectively stable strategies must be
  provoked by the first defection (immediately in `MemOne` and `MemOneFull`; eventually in full
  `Strat`, with `delayedGrim` separating the two).
* `Signalling.Games.Axelrod.NeutralDrift` — failure of pure evolutionary stability: the
  `TFT → ALLC → ALLD` neutral-drift path, `¬ Games.Replicator.IsESS` via `Signalling.Games.ESS`,
  the `TF2T`/`STFT` strict advantage, and general off-path non-ESS in `Strat`.
* `Signalling.Games.Axelrod.ErrorsAndWSLS` — four-state Markov chain under per-move execution
  errors (`TFT` collapses to cooperation frequency `1/2`, while `GTFT` and `WSLS` restore
  cooperation to `1` as `ε → 0`), plus the exact collective-stability condition
  `w ≥ (T - R)/(R - P)` for win-stay-lose-shift.

See `docs/AXELROD.md` for the full claim-and-label table and ontological critique.
-/
