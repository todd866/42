# Repeated Prisoner's Dilemma: Axelrod (1984) and Its Counter-Results

Modules under [`lean/Signalling/Games/Axelrod/`](../lean/Signalling/Games/Axelrod/), aggregated by
[`lean/Signalling/Games/Axelrod.lean`](../lean/Signalling/Games/Axelrod.lean), imported by
[`lean/Signalling/Games.lean`](../lean/Signalling/Games.lean), and listed in `exportedModules` in
[`lean/FortyTwoAudit.lean`](../lean/FortyTwoAudit.lean). Namespace:
`Unification.Signalling.GameTheory.Reciprocity`.

Each module ends in `#print axioms` checks showing dependence only on `propext`,
`Classical.choice`, and `Quot.sound` (zero `sorry`, zero `admit`, zero `native_decide`, zero
custom axioms).

**Reused from main (not re-proved):**
* [`Signalling.Games.CooperationRules`](../lean/Signalling/Games/CooperationRules.lean) (`Move`,
  `MemOne`, `TFT`, `ALLD`, `play`, `stage`, `V`, `IsESSAgainst`, `tft_ess_iff`, `alld_strict`).
* [`Signalling.Games.GrimTrigger`](../lean/Signalling/Games/GrimTrigger.lean) (`Act`, `u`, `Hist`,
  `Strat`, `Clean`, `swapH`, `disc`, `summable_disc`, `disc_const`, `disc_mono`, `disc_split`,
  `first_defection_bound`, `grim`).
* [`Signalling.Games.ESS`](../lean/Signalling/Games/ESS.lean) (`notESS_of_alternative_best_reply`)
  and upstream `Games.Replicator.IsESS` / `Games.Core.SymmetricGame` (`whole`).

**Labels:** `BRIDGE` (only when the Lean statement IS the classical published result) /
`PROVED` (the Lean statement is the claim; a model corollary or restricted case of a published
result is PROVED with "cf." the source) / `PROVED-WEAKER` (what is missing is stated) / `CONDITIONAL` (premises listed) / `DEFINITION` / `ILLUSTRATION` (worked numerical or
finite instance) / `NAMED PREMISE` / `THESIS` (reading not carried by a Lean theorem).

Players are individual people throughout. Execution errors are referred to as errors or mistakes.

---

## 1. Collective Stability (`Signalling.Games.Axelrod.CollectiveStability`)

Sources: R. Axelrod, *The Evolution of Cooperation*, Basic Books (1984), Ch. 3 and Appendix B,
Propositions 1–2 [verify exact proposition numbering]; R. Axelrod & W. D. Hamilton, *The evolution
of cooperation*, Science 211 (1981), 1390–1396.

Model: infinitely repeated Prisoner's Dilemma with stage payoffs `S < P < R < T` and constant
continuation probability `0 ≤ w < 1`, over the full space of pure history-dependent strategies
`Strat := Hist → Act`. Each individual observes its own-perspective history (`(own, opponent)`
newest first) via `symHist` / `symPlay`. A strategy `σ` is collectively stable iff
`∀ τ : Strat, payoff T R P S w τ σ ≤ payoff T R P S w σ σ`.

| Declaration | Statement in words | Label | Source |
|---|---|---|---|
| `moveToAct`, `actToMove`, `ofMemOne`, `ALLC`, `STFT`, `tft`, `allD`, `allC`, `stft` | Bridge between `CooperationRules.MemOne` and `GrimTrigger.Strat`, plus canonical strategies. | DEFINITION | — |
| `symHist`, `symPlay`, `payoff`, `IsCollectivelyStable` | Own-perspective repeated play, discounted payoff, and Axelrod's collective-stability predicate over all pure strategies `Strat`. | DEFINITION | Axelrod 1984 |
| `symPlay_ofMemOne`, `payoff_donation_eq_V` | Embedded `MemOne` strategies reproduce `CooperationRules.play` and `CooperationRules.V` under `T = b, R = b - c, P = 0, S = -c`. | PROVED | — |
| `symHist_grim_eq`, `payoff_grim_eq_V₀` | Against `GrimTrigger.grim`, `symPlay` and `payoff` agree with `GrimTrigger.play` and `GrimTrigger.V₀`. | PROVED | — |
| `disc_alternating`, `disc_le_of_bellman` | Closed-form alternating discounted sum `(a + w b)/(1 - w²)` and telescoping Bellman upper bound for bounded state potentials. | PROVED | — |
| `payoff_tft_tft`, `payoff_allD_allD`, `payoff_allD_tft`, `payoff_tft_allD`, `payoff_stft_tft` | Exact discounted payoffs `R/(1-w)`, `P/(1-w)`, `T + w P/(1-w)`, `S + w P/(1-w)`, `(T + w S)/(1 - w²)`. | PROVED | — |
| `tft_collectivelyStable_iff` | With `S < P < R < T` and `0 ≤ w < 1`: tit-for-tat is collectively stable against all `τ : Strat` iff `max ((T - R)/(T - P)) ((T - R)/(R - S)) ≤ w`. | BRIDGE | Axelrod 1984, Prop. 2 [verify] |
| `allD_collectivelyStable` | With `S ≤ P` and `0 ≤ w < 1`: always-defect is collectively stable against all `τ : Strat`. | BRIDGE | Axelrod 1984, Prop. 1/2 [verify] |
| `donation_tft_threshold_eq` | In the donation game (`T = b, R = b - c, P = 0, S = -c`), both branches of the `max` equal `c / b`. The same ratio appears in `CooperationRules.tft_ess_iff`, but that is a different test: strict ESS against `ALLD` alone (`c/b < w`). Collective stability is weak stability against every `τ : Strat`, and TFT is not an ESS against `ALLC` at any `w` (`tft_not_ess_against_allC`). | PROVED | — |

---

## 2. Cluster Invasion, the Ratchet, and Live-and-Let-Live (`Signalling.Games.Axelrod.ClusterInvasion`)

Sources: R. Axelrod, *The Evolution of Cooperation*, Basic Books (1984), Ch. 3–4 and Appendix B,
Propositions 6–7 [verify exact proposition numbering]; T. Ashworth, *Trench Warfare 1914–1918:
The Live and Let Live System*, Macmillan (1980) [verify publisher].

Model: a small mutant cluster whose members interact with fellow cluster members a fraction
`p ∈ [0, 1]` of the time and with native residents `1 - p` of the time; native residents interact
almost exclusively with native residents (`V(resident, resident)`). The cluster invades iff
`p · V(mutant, mutant) + (1 - p) · V(mutant, resident) > V(resident, resident)`.

| Declaration | Statement in words | Label | Source |
|---|---|---|---|
| `clusterPayoff`, `ClusterInvades`, `minClusterShare`, `IsNice` | Cluster expected payoff, invasion predicate, minimal cluster share `(1 - w)(P - S) / ((R - P) + (1 - w)(P - S))`, and niceness (`Clean h → σ h = C`). | DEFINITION | Axelrod 1984 |
| `tft_invades_allD_cluster_iff` | With `S < P < R < T` and `0 ≤ w < 1`: a `p`-cluster of tit-for-tat invades always-defect iff `minClusterShare R P S w < p`. | BRIDGE | Axelrod 1984, Prop. 6 [verify] |
| `minClusterShare_bounds`, `minClusterShare_antitone_w` | `0 < minClusterShare < 1` for every `0 ≤ w < 1`, and `minClusterShare` strictly decreases as `w` increases. | PROVED | — |
| `self_play_payoff_le_R` | Pure symmetric self-play `(τ, τ)` plays only diagonal pairs `(C, C)` or `(D, D)`, so `V(τ, τ) ≤ R / (1 - w)` for every pure strategy `τ : Strat` when `P ≤ R`. | PROVED | — |
| `nice_collectivelyStable_no_cluster_invasion` | No cluster of any pure strategy `τ : Strat` can invade a collectively stable nice strategy `σ` at any `p ∈ [0, 1]` (general ratchet). | BRIDGE | Axelrod 1984, Prop. 7 [verify] |
| `allD_cannot_invade_tft_by_cluster` | Whenever `(T - R)/(T - P) ≤ w`, clustered defectors cannot invade tit-for-tat for any `p ∈ [0, 1]`, and earn strictly less for every `p ∈ (0, 1]`. | PROVED | cf. Axelrod 1984, Prop. 7 [verify] (TFT-vs-ALLD instance) |
| `canonical_tft_threshold`, `trench_static_stable`, `trench_rotation_unstable` | Canonical payoffs `(5, 3, 1, 0)`: threshold is `2/3`; at `w = 9/10`, TFT is collectively stable with `minClusterShare = 1/21` and uninvadable by defector clusters; at `w = 1/2`, TFT is not collectively stable. | ILLUSTRATION | Axelrod 1984, Ch. 3–4 |
| (Live-and-let-live reading) | Interpreting WWI static trench truces as high-`w` pairwise repeated play and unit rotation / ordered raids as lowering `w` or forcing defection; contrasted conceptually with force-ratio attrition and coalition conflict in the war modules (`Anthro.Power.Lanchester`, `Anthro.Power.WarAltruism`). | THESIS | Axelrod 1984, Ch. 4; Ashworth 1980 [verify] |

Note on `nice_collectivelyStable_no_cluster_invasion`: the self-play bound `V(τ, τ) ≤ R / (1 - w)`
uses pure deterministic symmetric play (no alternating `(D, C) / (C, D)` inside the cluster).
For asymmetric or correlated clusters that can alternate `(D, C)` and `(C, D)`, the additional
Prisoner's Dilemma condition `2 R ≥ T + S` is needed.

---

## 3. Nice Strategies Must Be Provocable (`Signalling.Games.Axelrod.NiceProvocable`)

Source: R. Axelrod, *The Evolution of Cooperation*, Basic Books (1984), Appendix B, Proposition 4
[verify exact proposition number].

| Declaration | Statement in words | Label | Source |
|---|---|---|---|
| `IsNiceMemOne`, `IsProvocableMemOne`, `IsCollectivelyStableMemOne` | Niceness, immediate provocability (`resp D = D`), and collective stability in `CooperationRules.MemOne`. | DEFINITION | — |
| `nice_memOne_collectivelyStable_provocable` | With `R < T` and `0 ≤ w < 1`: every nice, collectively stable `MemOne` strategy has `σ.resp .D = .D` (and equals `TFT`). | PROVED | cf. Axelrod 1984, Prop. 4 [verify] (restricted to `MemOne`) |
| `MemOneFull`, `ofMemOneFull`, `allDFull`, `tftFull`, `wslsFull`, `IsNiceMemOneFull`, `IsProvocableMemOneFull`, `IsCollectivelyStableMemOneFull` | Full deterministic memory-one strategies conditioning on `(ownLast, oppLast)` (16 strategies, 8 nice). | DEFINITION | — |
| `nice_memOneFull_collectivelyStable_provocable` | With `R < T` and `0 ≤ w < 1`: every nice, collectively stable `MemOneFull` strategy must retaliate immediately after the first defection (`σ.resp .C .D = .D`). | PROVED | cf. Axelrod 1984, Prop. 4 [verify] (restricted to `MemOneFull`) |
| `oneShotD`, `delayedGrim` | One-shot defector (`D` at round 0, `C` thereafter) and delayed grim trigger (`C` on rounds 0–1, grim trigger from round 2). | DEFINITION | — |
| `nice_strat_collectivelyStable_eventually_provoked` | Over all history-dependent strategies `Strat`, every nice collectively stable strategy must defect at some round `t ≥ 1` against `oneShotD`. | BRIDGE | Axelrod 1984, Prop. 4 [verify] |
| `delayedGrim_collectivelyStable_not_immediate` | Over full `Strat`, immediate retaliation at round `1` is not required: `delayedGrim` is nice, still plays `C` at round `1` against `oneShotD`, and is collectively stable whenever `(T - R)/(T - P) ≤ w²`. | PROVED | — |

---

## 4. Counter-Results (a): Neutral Drift and Non-ESS (`Signalling.Games.Axelrod.NeutralDrift`)

Sources: R. Boyd & J. P. Lorberbaum, *No pure strategy is evolutionarily stable in the repeated
Prisoner's Dilemma game*, Nature 327 (1987), 58–59; R. Selten, *Evolutionary stability in
extensive two-person games*, Math. Soc. Sci. 5 (1983), 269–363 [verify]; J. Bendor & P. Swistak,
*The evolutionary stability of cooperation*, Amer. Polit. Sci. Rev. 91 (1997), 290–307 [verify].

| Declaration | Statement in words | Label | Source |
|---|---|---|---|
| `allC_ties_tft_vs_tft`, `tft_ties_allC_vs_allC`, `allD_beats_allC` | `V(ALLC, TFT) = V(TFT, TFT) = R/(1-w)`, `V(TFT, ALLC) = V(ALLC, ALLC) = R/(1-w)`, and `V(ALLC, ALLC) < V(ALLD, ALLC) = T/(1-w)`. | PROVED | cf. Boyd & Lorberbaum 1987 |
| `tft_allC_allD_drift_path` | The payoff path `TFT → ALLC (neutral) → ALLD strictly invades ALLC`. | PROVED | cf. Boyd & Lorberbaum 1987 |
| `tft_not_ess_against_allC` | Tit-for-tat fails `CooperationRules.IsESSAgainst` against always-cooperate for every `0 ≤ w < 1`. | PROVED | cf. Boyd & Lorberbaum 1987 |
| `threeStrat`, `threeStratGame` | The 3-strategy symmetric game `{TFT, ALLC, ALLD}` as an upstream `Games.Core.SymmetricGame (Fin 3)`. | DEFINITION | — |
| `tft_not_ess_threeStratGame` | In `{TFT, ALLC, ALLD}`, pure `TFT` is never an upstream `Games.Replicator.IsESS` (proved via `ESS.notESS_of_alternative_best_reply`). | PROVED | cf. Boyd & Lorberbaum 1987 |
| `tf2t` | Tit-for-two-tats. | DEFINITION | — |
| `payoff_tf2t_tft`, `payoff_tft_stft`, `payoff_tf2t_stft` | Its exact payoffs against `TFT` and `STFT`, and `TFT`'s against `STFT`. | PROVED | — |
| `tf2t_beats_tft_against_stft` | With `S < R`: `TF2T` ties `TFT` against `TFT`, and whenever `0 < w < 1` and `(T - R)/(R - S) < w`, `TF2T` strictly outscores `TFT` against `STFT` (`S + w R/(1-w) > (S + w T)/(1 - w²)`). | PROVED | cf. Boyd & Lorberbaum 1987 [verify] |
| `flipAct`, `offPathMutant` | Flip an action; the off-path mutant of `σ`. | DEFINITION | — |
| `no_pure_ess_in_strat` | Every pure strategy `σ : Strat` has a distinct off-path mutant `τ ≠ σ` with identical on-path play, so `V(τ, σ) = V(σ, σ)` and `V(σ, τ) = V(τ, τ)`. | PROVED | cf. Selten 1983 [verify] |

Note on scope: none of these rows is Boyd & Lorberbaum's (1987) theorem, which is why none is
labelled BRIDGE. What is missing is the general argument that no pure strategy is evolutionarily
stable against payoff-distinct pairs of mutants for large enough `w`. What is proved is the
`TFT → ALLC → ALLD` payoff path, non-ESS of `TFT` against `ALLC` (in `CooperationRules` and in the
three-strategy game), and `TF2T` beating `TFT` against `STFT`. `no_pure_ess_in_strat` is the
off-path tie for every `σ : Strat` and every `w`: the mechanism Selten (1983) identified, not
his extensive-form theorem.

---

## 5. Counter-Results (b): Execution Errors, Generous TFT, and WSLS (`Signalling.Games.Axelrod.ErrorsAndWSLS`)

Sources: M. A. Nowak & K. Sigmund, *Tit for tat in heterogeneous populations*, Nature 355 (1992),
250–253 [verify]; M. A. Nowak & K. Sigmund, *A strategy of win-stay, lose-shift that outperforms
tit-for-tat in the Prisoner's Dilemma game*, Nature 364 (1993), 56–58.

Model: four-state Markov chain on realized round outcomes `Outcome := {CC, CD, DC, DD}` with
independent per-move execution error rate `ε ∈ (0, 1)`.

| Declaration | Statement in words | Label | Source |
|---|---|---|---|
| `Outcome`, `swapOutcome`, `sumOutcome`, `effCoop`, `trans`, `IsStationary`, `coopFreq`, `tftStoch`, `gtftStoch`, `wslsStoch`, `reactiveTrans`, `prodDist`, `gtftCoop`, `wslsStat`, `wsls` | Four-state execution-error Markov chain, stationary distribution predicate, stochastic strategy rules, and explicit stationary laws. | DEFINITION | Nowak & Sigmund 1992, 1993 |
| `trans_row_sum`, `coopFreq_prodDist` | Every transition row sums to `1`; cooperation frequency of `prodDist x` is `x`. | PROVED | — |
| `reactive_stationary_iff` | For any symmetric reactive chain with `0 < c < 1` and `0 < d < 1`, the unique stationary distribution is `prodDist (d / (1 - c + d))`. | PROVED | cf. Nowak & Sigmund 1992 [verify] |
| `tft_error_stationary_iff`, `tft_error_coopFreq_half` | For *every* execution error rate `0 < ε < 1`, the unique stationary distribution of `TFT` vs `TFT` is uniform `(1/4, 1/4, 1/4, 1/4)`: mutual cooperation is `1/4` and long-run cooperation frequency is `1/2`. | PROVED | cf. Nowak & Sigmund 1992, 1993 |
| `gtft_error_stationary_iff`, `gtft_error_coopFreq_gt_half`, `gtft_error_limit_one` | For `0 < g ≤ 1` and `0 < ε < 1/2`, `GTFT(g)` vs `GTFT(g)` has unique stationary cooperation frequency `(g + ε(1 - 2g)) / (g + 2ε(1 - g)) > 1/2`, and both cooperation frequency and `π(CC)` converge to `1` as `ε → 0`. | PROVED | cf. Nowak & Sigmund 1992 [verify] |
| `wsls_error_stationary_iff`, `wsls_error_limit_one` | For `0 < ε < 1`, `WSLS` vs `WSLS` has unique closed-form stationary distribution `wslsStat ε` with `π(CD) = π(DC) = (1 - ε)ε`, and both `π(CC)` and `coopFreq` converge to `1` as `ε → 0`. | PROVED | cf. Nowak & Sigmund 1993 |
| `wsls_collectivelyStable_iff`, `wsls_strict_against_allD_iff` | In the error-free repeated PD (`S < P < R < T`, `0 ≤ w < 1`), `WSLS` is collectively stable against all `τ : Strat` iff `(T - R)/(R - P) ≤ w`, and strictly beats `ALLD` iff `(T - R)/(R - P) < w`. | PROVED | cf. Nowak & Sigmund 1993 |
| `wsls_threshold_gt_tft_allD_threshold` | `(T - R)/(T - P) < (T - R)/(R - P)`: against `ALLD`, `WSLS` always requires a strictly higher continuation probability than `TFT`. | PROVED | — |
| `wsls_unstable_canonical` | At canonical payoffs `(5, 3, 1, 0)`, `(T - R)/(R - P) = 1`, so `WSLS` is not collectively stable for any `0 ≤ w < 1`. | ILLUSTRATION | Nowak & Sigmund 1993 |

---

## Where This Runs Counter to the Program's Ontology

**Reading (THESIS).** Axelrod's tournament and its analytical propositions occupy a very specific,
narrow corner of social life: the **flat, pairwise, discrete-round special case**. The tournament
entries were fixed, low-dimensional strategy programs. The propositions proved here quantify over
every pure history-dependent strategy (`Strat := Hist → Act`), but play is still pairwise and
synchronous with a constant `w`: encounters take place in anonymous, unnested dyads; time
is clocked into synchronous discrete rounds with a constant continuation probability `w`; and
actions carry no external record beyond the partner's private memory of the dyad.

This repository's programme models human cooperation differently. In high-dimensional societies
where individuals cannot read one another's internal programmes and encounters are embedded in
nested groups, cooperation is carried by **public codes, hierarchy, costly commitments, and
third-party reputation** (see `docs/COOPERATION.md`, `docs/GAMES.md`, `docs/HIGHD_GAMES.md`,
`docs/CODES.md`, `docs/HONOUR.md`). In that setting, tit-for-tat's celebrated "robustness" is not
a universal law of cooperation; it is a fragile property of the particular tournament ecology:

1. **Neutral drift and lack of evolutionary stability (Section 4; Boyd & Lorberbaum 1987; Bendor &
   Swistak 1997).** Collective stability is only weak Nash equilibrium, not Maynard Smith ESS.
   Because `TFT` never tests a cooperative partner, `ALLC` drifts in neutrally (`allC_ties_tft_vs_tft`,
   `tft_not_ess_threeStratGame`) and opens the population to strict invasion by `ALLD`
   (`allD_beats_allC`). Even among discriminating strategies, `TF2T` ties `TFT` on path and,
   when `S < R`, `0 < w < 1` and `(T - R)/(R - S) < w`, strictly beats it against suspicious
   challengers (`STFT`) (`tf2t_beats_tft_against_stft`).
   Bendor & Swistak (1997) [verify] further show that when pure ESS fails, stability in repeated
   games depends sensitively on strategy-space restrictions and weaker set-valued notions rather
   than any single winning rule.
2. **Collapse under execution mistakes (Section 5; Nowak & Sigmund 1992, 1993).** A single mistake
   between two `TFT` players locks them into alternating retaliation. In the four-state Markov
   chain, *any* strictly positive per-move error rate `ε > 0` — however tiny — collapses `TFT`'s
   stationary mutual cooperation to `1/4` and its cooperation frequency to `1/2`
   (`tft_error_stationary_iff`, `tft_error_coopFreq_half`). Restoring cooperation under mistakes
   requires either forgiveness (`GTFT`, `gtft_error_limit_one`) or self-correcting error recovery
   (`WSLS`, `wsls_error_limit_one`), and `WSLS` in turn pays a price in exploitability by `ALLD`,
   demanding the strictly tighter threshold `w ≥ (T - R)/(R - P)` (`wsls_collectivelyStable_iff`,
   `wsls_threshold_gt_tft_allD_threshold`) and failing altogether at Axelrod's own canonical
   payoffs `(5, 3, 1, 0)` (`wsls_unstable_canonical`).
3. **No global clock, no fixed program.** Real human interactions lack a uniform exogenous `w` and
   perfectly observable binary moves; when records are coarse or third-party norms mediate
   retaliation (as in image scoring vs. standing in `Signalling.Games.IndirectReciprocity`, or
   priced commitments in `Signalling.Games.PricedRecord`), dyadic reciprocity alone neither
   explains nor stabilises large-scale order.

### What Axelrod Gets Right

Rejecting the tournament ontology does not discard its real mathematical content. Two structural
insights proved above survive beyond the dyadic tournament and align directly with this programme:

1. **The shadow of the future (`w`).** Across `TFT` (`tft_collectivelyStable_iff`), grim trigger
   (`GrimTrigger.grim_isSPE_iff`), and `WSLS` (`wsls_collectivelyStable_iff`), sustaining
   cooperation without an external enforcer requires that future interaction weight `w` exceed an
   exact payoff ratio — the ratio of immediate temptation gain `T - R` to the future punishment
   loss (`T - P`, `R - S`, or `R - P`). Shortening horizons (high turnover) breaks stability
   mechanically (`trench_rotation_unstable`).
2. **Assortment / clustering breaks the defection trap.** Unconditional defection is always
   collectively stable against isolated mutants (`allD_collectivelyStable`), yet a small cluster
   of conditional cooperators meeting one another with share `p > minClusterShare R P S w` invades
   `ALLD` (`tft_invades_allD_cluster_iff`), with the required share shrinking monotonically as `w`
   rises (`minClusterShare_antitone_w`). Once established above threshold, clustered defectors
   cannot reverse cooperation (`nice_collectivelyStable_no_cluster_invasion`,
   `allD_cannot_invade_tft_by_cluster`). That assortment logic — the same structural mechanism that
   reappears in kin selection, network reciprocity, and group assortment (`docs/COOPERATION.md`) —
   is genuine.
