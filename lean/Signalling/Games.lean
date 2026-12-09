/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Signalling.Games.ESS
import Signalling.Games.Lewis
import Signalling.Games.CrawfordSobel
import Signalling.Games.GrimTrigger
import Signalling.Games.ReplicatorStability
import Signalling.Games.Rubinstein
import Signalling.Games.SelfForecast
import Signalling.Games.ZeroSumCycles
import Signalling.Games.Exploitable
import Signalling.Games.CostlySignals
import Signalling.Games.CooperationRules
import Signalling.Games.NetworkReciprocity
import Signalling.Games.GroupSelection
import Signalling.Games.PublicGoods
import Signalling.Games.IndirectReciprocity
import Signalling.Games.RandomGames
import Signalling.Games.Commitment
import Signalling.Games.PricedRecord
import Signalling.Games.NoEquilibrium
import Signalling.Games.Coordination
import Signalling.Games.OpaqueCommitment
import Signalling.Games.ArgmaxUniform
import Signalling.Games.IndependentReplies
import Signalling.Games.Selection
import Signalling.Games.FocalPoints
import Signalling.Games.ManyPlayerReplies
import Signalling.Games.CodeReach
import Signalling.Games.MultiSelection
import Signalling.Games.StochasticStability
import Signalling.Games.LocalConventions
import Signalling.Games.ChainStore
import Signalling.Games.KrepsWilson
import Signalling.Games.FudenbergLevine
import Signalling.Games.ToughPartners
import Signalling.Games.OneShot
import Signalling.Games.StackelbergReply
import Signalling.Games.KrepsWilsonEq
import Signalling.Games.ImperfectMonitoring
import Signalling.Games.RubinsteinSPE
import Signalling.Games.WarOfAttrition
import Signalling.Games.OutsideOption
import Signalling.Games.Axelrod
import Signalling.Games.EmailGame
import Signalling.Games.AgreeToDisagree
import Signalling.Games.FolkTheorem
import Signalling.Games.CorrelatedEq
import Signalling.Games.Connections
import Signalling.Games.KeyPlayer
import Signalling.Games.Contagion
import Signalling.Games.WeakTies

/-!
# Game theory of signalling and stability

Classical results (evolutionary stability, Lewis signalling for pure profiles with a
full-support prior, Crawford–Sobel cheap talk, the repeated prisoner's dilemma, replicator
dynamics with stability in the two-strategy case only) stated and proved over the upstream `Games` library, plus
alternating-offers bargaining in its stationary characterisation only (Rubinstein's unique
subgame-perfect equilibrium is not proved). See `docs/GAMES.md` for the claim table.
-/
