# Economics, part 4: closing gaps; bargaining, cooperative games, reputation

Continues `docs/ECONOMICS.md`, `ECONOMICS2.md` and `ECONOMICS3.md`. Library:
`lean/FortyTwo/Economics/` (aggregator `lean/FortyTwo/Economics.lean`; every module is listed in
`lean/FortyTwoAudit.lean`). No `sorry`, `axiom` or `native_decide`; `#print axioms` on each
headline theorem shows only `propext`, `Classical.choice` and `Quot.sound`. Labels as before:
**BRIDGE** = classical result, stated faithfully and re-proved; **PROVED** = new as stated here;
DEFINITION; PROVED-WEAKER; CONDITIONAL; NAMED PREMISE; ILLUSTRATION; THESIS. Individuals act
throughout: depositors, traders, bargainers, players, buyers, managers and owners. Firms and banks
are arrangements among persons, never agents.

## 1. Deposit insurance financed by a withdrawal tax (`FortyTwo.Economics.BankRuns`, extended)

Closes the gap left in `ECONOMICS3.md` section 2, where insurance was only modelled by
guaranteed payoffs. The tax is withheld at source: a withdrawer's claim `r₁` is reduced by
`tax f = r₁ - λ r₁ / f` when the fraction withdrawing is `f > λ` (zero for `f ≤ λ`), so only the
net amount is liquidated and the rest stays invested for those who wait. Both payoffs are then
computed from this accounting.

| Declaration | Statement in words | Label | Source |
|---|---|---|---|
| `tax`, `earlyTax`, `liquidated`, `lateTax`, `RunEqTax` | The withdrawal tax; after-tax date-1 receipt; amount liquidated; date-2 receipt of those who wait; self-fulfilling run under the tax. | DEFINITION | Diamond and Dybvig (1983) |
| `liquidated_eq` | For `f ≥ λ`, exactly `λ r₁` is liquidated whatever `f`. | PROVED (helper) | |
| `tax_insurance_eliminates_run` | If `λ r₁ < 1` and `r₁ < R(1 - λ r₁)/(1 - λ)`, then at every `λ ≤ f < 1` waiting is strictly better than withdrawing; no self-fulfilling run exists; at `f = λ` nobody is taxed and waiting is strictly better (no-run is an equilibrium). | BRIDGE | Diamond and Dybvig (1983), section on deposit insurance [verify: their tax is on all date-1 wealth] |

Limits. Diamond and Dybvig levy the tax on date-1 wealth and use the revenue to pay those who
wait; withholding at source is an equivalent accounting only if the tax revenue earns the long
return `R`, as the un-liquidated investment does here. The impatient are taxed too when `f > λ`
(as in their scheme). The earlier `insurance_eliminates_run` remains an ILLUSTRATION.

## 2. Slow reputations (`FortyTwo.Economics.Reputation`)

Buyers hold a `Beta(a, b)` belief about a product's reliability and see one outcome per period;
prior strength `a + b` counts the past outcomes the belief is worth. The decisions to invest
belong to the owners and the managers they hire.

| Declaration | Statement in words | Label | Source |
|---|---|---|---|
| `sum_mul_choose` | `∑_k k · C(n,k) x^k y^(n-k) = n x (x+y)^(n-1)`. | PROVED (helper) | binomial identity |
| `postMean`, `expMean`, `threshold`, `repairTime`, `recordA`, `recordB` | Posterior mean; its expectation; the repair threshold; first period the expected mean exceeds `m`; prior after a record of length `L`. | DEFINITION | |
| `expected_posterior_mean` | If reliability is now `θ'`, the expected posterior mean after `n` periods is exactly `(a + θ' n)/(a + b + n)`. | BRIDGE | binomial mean, standard (`postMean` is the Beta–Bernoulli posterior mean by definition) |
| `repair_iff` | With prior mean at most `m < θ'`, the expected posterior mean exceeds `m` iff `n ≥ ⌊((a+b)m - a)/(θ'-m)⌋ + 1`. | PROVED-WEAKER (asked: expected time until the random posterior mean exceeds `m`; proved: first period the expected posterior mean does) | |
| `repair_threshold_scales` | With prior mean `μ₀` and strength `s`, the threshold is `s (m - μ₀)/(θ' - m)`: proportional to prior strength. | PROVED | |
| `threshold_record` | A record of `L` periods with success share `θb` adds `L (m - θb)/(θ' - m)` to the threshold. | PROVED (helper) | |
| `repairTime_mono_record` | With `θb ≤ m < θ'`, the repair time is monotone in the length of the bad record. | PROVED | |
| `repairTime_ge_record` | With prior mean at most `m` (`a₀ ≤ (a₀+b₀) m`) and `m < θ'`, the repair time after a record of length `L` is at least `L (m - θb)/(θ' - m)` (a lower bound only). | PROVED | |
| `premiumPV`, `premiumPV_eq` | Present value of `π` per period from `T` on; for `0 ≤ δ < 1` it equals `δ^T π/(1-δ)`. | DEFINITION; PROVED (helper) | |
| `pays_iff` | For `0 ≤ δ < 1`: investment `I` now, premium `π` from period `T`, pays iff `I < δ^T π/(1-δ)`. | BRIDGE | delayed perpetuity, standard |
| `pays_iff_record` | For `0 ≤ δ < 1`: `pays_iff` at `T` = the repair time after a bad record of length `L`. | PROVED | |
| `managerPV`, `manager_pv` | Tenure-`H` manager's value `∑_{t=T}^{H-1} δ^t π`; for `δ < 1`, equal to `π(δ^T - δ^H)/(1-δ)` if `T ≤ H`, else 0. | DEFINITION; PROVED | |
| `manager_never_invests` | If `H ≤ T` the manager declines any investment with `I > 0`. | PROVED | |
| `horizon_gap` | For `0 ≤ δ < 1`: owners' value minus the manager's is exactly `δ^{max T H} π/(1-δ)`. | PROVED | |
| `underinvestment` | For `0 ≤ δ < 1`: if `H ≤ T` and `0 < I < δ^T π/(1-δ)`, the owners gain but the manager declines. | PROVED | |
| `rename_threshold` | A rename linked with weight `λ` (prior `Beta(λa, λb)`) scales the threshold by `λ`: effective strength `λ(a+b)`. | CONDITIONAL (on the NAMED PREMISE below) | |
| `rename_full_link` | A fully linked rename leaves the posterior and the repair time unchanged. | ILLUSTRATION (immediate from `1 * a = a`) | |
| `rename_mono` | After a bad record, the repair time is monotone in the link weight: a rename helps only as far as the link is broken. | CONDITIONAL (on the NAMED PREMISE below) | |
| (modelling choice) | A partial link is a discounted ("power") prior `Beta(λa, λb)`. A probability-`λ` mixture of the old prior and a fresh one is not a Beta distribution, so this is a premise, not a derivation. | NAMED PREMISE | power priors, Ibrahim and Chen (2000) [verify] |
| (reading) | Names as tradable reputation assets: when ownership changes are unseen, a good name is worth buying (Tadelis 1999). Not formalised here; the rename theorems are about linking, not about a market in names. | THESIS | Tadelis (1999), AER 89(3) 548–563 |

Scope. The "expected number of periods" is the first period in which the *expected* posterior
mean exceeds `m`; the expected first-passage time of the random posterior is not computed. A
bad record is entered through its expected success count `θb L` (not a random draw).

Prior art. Mathlib has the Beta distribution (`Mathlib/Probability/Distributions/Beta.lean`) but
no conjugate updating, reputation or perpetuity results. Web: Tadelis (1999), doi
10.1257/aer.89.3.548, confirmed bibliographically (abstract only). A web search for Lean
formalisations of reputation found EconLib4 (edu-ap.github.io/EconLib4), whose mechanism-design
module has reputation systems with Bayesian updating after Milgrom and Roberts; whether it uses
Beta–Bernoulli updating was not checked [verify]. Nothing found on repair time, horizons or
renaming.

## 3. The Shapley value (`FortyTwo.Economics.Shapley`)

Players are individuals; a game `v` gives each coalition's worth, with `v ∅ = 0`. The axioms are
stated for games with `v ∅ = 0`; additivity is used only for sums of games, never for scalar
multiples (no homogeneity axiom is assumed).

| Declaration | Statement in words | Label | Source |
|---|---|---|---|
| `Game`, `Efficient`, `Symmetric`, `NullPlayer`, `Additive`, `Axioms` | The game; the four axioms (efficiency: values sum to `v N`; symmetry: players interchangeable in `v` receive the same; null player: one who adds nothing gets 0; additivity). | DEFINITION | Shapley (1953) |
| `weight`, `shapley` | The formula `φ_i(v) = ∑_{S ∌ i} |S|!(n-|S|-1)!/n! · (v(S∪{i}) - v S)`. | DEFINITION | Shapley (1953) |
| `weight_join`, `weight_leave`, `weight_coeff` | `k w(k-1)` and `(n-k) w(k)` both equal `k!(n-k)!/n!`; their difference is `[k=n] - [k=0]`. | PROVED (helper) | |
| `sum_insert_reindex`, `sum_mem_count`, `sum_notMem_count`, `swap_invariant` | Reindexing and counting lemmas; swapping interchangeable players leaves `v` unchanged. | PROVED (helper) | |
| `shapley_efficient`, `shapley_symmetric`, `shapley_null`, `shapley_additive` | The formula satisfies each axiom (efficiency needs at least one player). | PROVED (parts of the BRIDGE below) | |
| `shapley_axioms` | The Shapley formula satisfies all four axioms. | BRIDGE | Shapley (1953) |
| `unanimity` | Unanimity game `c u_T`: worth `c` for coalitions containing `T`. | DEFINITION | |
| `value_unanimity` | The axioms force value `c/|T|` on members of `T`, `0` on others. | PROVED | standard step |
| `value_sum` | The value of a finite sum of games is the sum of values. | PROVED (helper) | |
| `dividend`, `dividend_eq`, `sum_dividend`, `dividend_empty` | Harsanyi dividends by recursion `d S = v S - ∑_{T ⊊ S} d T`; `v S = ∑_{T ⊆ S} d T`. | DEFINITION; PROVED (helpers) | Harsanyi (1959) [verify] |
| `decompose` | Every game is `∑_T d_T u_T`. | PROVED | standard |
| `value_eq_dividends` | Any value with the four axioms gives `i` the sum of `d_T/|T|` over `T ∋ i`. | BRIDGE | Harsanyi (1959) [verify] |
| `shapley_unique` | Any value with the four axioms equals the Shapley formula (on a nonempty player set). | BRIDGE | Shapley (1953) |

Prior art. Mathlib has no Shapley value (`grep -ri shapley` over Mathlib, Archive and
Counterexamples: no hits). Mathlib supplies the Möbius inversion of incidence algebras
(`Mathlib/Combinatorics/Enumerative/IncidenceAlgebra.lean`), not used here because the
dividends are defined by recursion. Web search found no proof-assistant formalisation of
Shapley uniqueness; there are only paper proofs, such as Dubey (1975), doi 10.1007/BF01780630,
and a 2025 rigorous treatment of Shapley explanations, arXiv 2510.03281.

## 4. Bondareva–Shapley, easy direction (`FortyTwo.Economics.Bondareva`)

| Declaration | Statement in words | Label | Source |
|---|---|---|---|
| `Core`, `BalancedWeights`, `Balanced` | Core: divisions of `v N` with `∑_{i∈S} x_i ≥ v S` for all `S`; balanced weights: nonnegative, each player's coalitions weigh 1; balanced game: `∑ λ_S v S ≤ v N` for all balanced weights. | DEFINITION | Bondareva (1963), Shapley (1967) [verify] |
| `balanced_of_core_nonempty` | A nonempty core implies the game is balanced. | PROVED-WEAKER (the easy half of the iff) | Bondareva (1963), Shapley (1967) [verify] |

Not proved: the converse (balanced implies nonempty core). Mathlib has Farkas' lemma for
proper, that is closed, cones (`ProperCone.hyperplane_separation` in
`Mathlib/Analysis/Convex/Cone/Dual.lean`, and an inner-product version in `InnerDual.lean`). It has
no lemma that a finitely generated cone is closed. `Mathlib/Geometry/Convex/Cone/DualFinite.lean`
defines dually finitely generated cones but notes that FG = DualFG (Minkowski–Weyl) is not yet
proved. It also has no finite-dimensional LP duality: grep over `Mathlib/Analysis/Convex/Cone`
and `Mathlib/Geometry/Convex/Cone` for `isClosed` with `FG`, `closed_of_fg` and `PointedCone`
closedness gave no hits. So the LP route was out of reach in this round. Prior art: no Mathlib
result on cores or balancedness (`grep -ri "Bondareva\|balanced game"`: no hits). A web search
found no proof-assistant formalisation of Bondareva–Shapley. It did turn up EconCSLib (arXiv
2606.16144), a Lean library; whether it covers cores is unverified.

## 5. Nash bargaining, two bargainers (`FortyTwo.Economics.NashBargaining`)

| Declaration | Statement in words | Label | Source |
|---|---|---|---|
| `Problem` | A compact convex feasible set `U ⊆ ℝ²`, a disagreement point `d ∈ U`, and some agreement strictly better than `d` for both bargainers. | DEFINITION | Nash (1950) |
| `gain`, `IsNash` | The Nash product `(u₁-d₁)(u₂-d₂)`; `z` maximises it over feasible `u ≥ d`. | DEFINITION | |
| `exists_nash` | A maximiser exists. | PROVED | extreme value theorem |
| `nash_pos` | At a maximiser both gain strictly. | PROVED (helper) | |
| `nash_unique` | The maximiser is unique. | PROVED | |
| `nash_support` | At the maximiser `z`, every feasible `u` satisfies `(u₁-d₁)/(z₁-d₁) + (u₂-d₂)/(z₂-d₂) ≤ 2`. | PROVED | standard step |
| `aff`, `Problem.map` | Positive affine rescaling of each bargainer's utility, and the rescaled problem. | DEFINITION | |
| `Axioms` | Feasibility; strong Pareto efficiency; symmetry; scale invariance; independence of irrelevant alternatives. | DEFINITION | Nash (1950) |
| `triangle` | The symmetric comparison problem `v₁ + v₂ ≤ 2`, `v ≥ (-C,-C)`, `d = 0`. | DEFINITION | |
| `nash_characterization` | Any solution satisfying the axioms picks the maximiser of the Nash product in every problem. | BRIDGE | Nash (1950) |
| `solution_unique` | Any two solutions satisfying the axioms agree everywhere. | BRIDGE | Nash (1950) |
| `nashSol`, `nashSol_spec` | The Nash solution (the maximiser); it maximises the Nash product. | DEFINITION; PROVED (helper) | |
| `nashSol_axioms` | The Nash solution satisfies all the axioms, so `Axioms` is satisfiable and the characterization is not vacuous. | BRIDGE | Nash (1950) |

Only the two-bargainer case is done, as asked.

Prior art. No bargaining results in Mathlib (`grep -ri "bargain"`: no hits in Mathlib, Archive
or Counterexamples). The proof follows the textbook route: rescale to `d = 0`, `z = (1,1)`,
embed in a symmetric problem, then apply symmetry, Pareto and IIA. A web search found no
proof-assistant formalisation of the Nash bargaining solution, only lecture-note proofs (for
example eml.berkeley.edu/~kariv/209A_bargaining.pdf).

## 6. Kiyotaki–Wright: the decision rule from the Bellman equations (`FortyTwo.Economics.KiyotakiWright`, extended)

This closes the gap left in `ECONOMICS3.md` section 4, where the marketability rule was a NAMED
PREMISE. A trader who holds one of two goods `g`, `h` she does not consume, discounts at
`β ∈ (0,1)`, and swaps `g` for `h` when offered, has values `V_g`, `V_h` solving two Bellman
equations. They depend on the storage costs, the marketabilities `m_g`, `m_h`, the chance `q`
of being offered a swap, and her production good (`i + 1` in model A, fixed in `SwapOptimal`).

| Declaration | Statement in words | Label | Source |
|---|---|---|---|
| `Bellman` | The two policy-evaluation Bellman equations. | DEFINITION | Kiyotaki and Wright (1989), model A |
| `bellman_exists` | They have a solution for every production good (the results are not vacuous). | PROVED | |
| `bellman_rule` | For every solution, `V_g < V_h` iff `c_h - c_g < β (m_h - m_g) u`, whatever `q` and the production good. | PROVED | |
| `SwapOptimal`, `EquilibriumBellman` | Swapping `j` for `j'` is strictly Bellman-optimal for type `i`; an equilibrium in which each type accepts exactly the strictly Bellman-optimal swaps. | DEFINITION | |
| `mkt_mem` | Marketabilities lie in `[0,1]`. | PROVED (helper) | |
| `bestResponse_iff_bellman` | The marketability rule at utility `β u` holds iff every accepted swap, and no refused one, is strictly Bellman-optimal. | PROVED | |
| `fundamental_iff_bellman` | The fundamental profile is a Bellman equilibrium iff `c 2 - c 1 > β u / 6`. | PROVED | KW (1989) [verify threshold] |
| `speculative_iff_bellman` | The speculative profile is a Bellman equilibrium iff `c 2 - c 1 < (√2 - 1) β u / 3`. | PROVED | KW (1989) [verify threshold] |
| `medium_of_exchange_iff_bellman` | Among the two profiles, good `2` is accepted as a medium of exchange in some Bellman equilibrium iff `c 2 - c 1 < (√2 - 1) β u / 3`. | PROVED | |

The economics3 results `fundamental_iff`, `speculative_iff` and `medium_of_exchange_iff` stay
CONDITIONAL. They use the rule at undiscounted utility `u`, which remains a NAMED PREMISE
(`BestResponse`). The Bellman derivation needs `β < 1`, and it gives the rule at `β u`. The
`_bellman` theorems are the unconditional versions. Remaining premise: a policy that satisfies the Bellman optimality condition is
optimal (the one-shot deviation principle for discounted problems). This is standard and is not
re-proved.

Threshold check. The original paper (JPE 97(4), 927–954) was not accessible. MIT 14.461 (2009)
lecture notes, seen only as search-extracted text because the PDF link returned 404, state:

* a speculative equilibrium iff `c13 - c12 < (√2 - 1) β u₁`;
* a fundamental equilibrium iff `c13 - c12 > 0.5 β u₁`;
* neither in between;
* the same steady state `(√2/2, √2 - 1, 1)` as derived here.

Our thresholds carry an extra factor `1/3`. That is the chance of meeting a given type in our
matching (`mkt` includes it). The notes seem to absorb it into their marketabilities `p_ij`. The
ratio of the thresholds and the steady states agree. The factor-`1/3` normalisation remains
[verify] against the original.

## Label counts (economics4 additions)

| Label | Count |
|---|---|
| BRIDGE | 9 (`tax_insurance_eliminates_run`, `expected_posterior_mean`, `pays_iff`, `shapley_axioms`, `value_eq_dividends`, `shapley_unique`, `nash_characterization`, `solution_unique`, `nashSol_axioms`) |
| PROVED | 19 headline, plus 4 parts of the Shapley BRIDGE and 18 helpers |
| PROVED-WEAKER | 2 (`balanced_of_core_nonempty`, `repair_iff`) |
| CONDITIONAL | 2 new (`rename_threshold`, `rename_mono`, on the power-prior premise); the three economics3 KW results remain CONDITIONAL on the undiscounted rule |
| ILLUSTRATION | 1 (`rename_full_link`) |
| NAMED PREMISE | 1 in the doc (the discounted-prior model of a partial rename link); `BestResponse` at undiscounted `u` remains a NAMED PREMISE |
| THESIS | 1 in the doc (names as tradable reputation assets) |
| DEFINITION | 37 |

## Where this runs counter to the program's ontology

The frameworks formalised here are the standard ones, and each makes simplifications that the
program does not share. They are stated plainly so that a reader does not take the theorems as
support for them.

* **Characteristic functions and fixed utility sets.** Shapley, Bondareva–Shapley and Nash
  bargaining summarise what persons can do together by one number per coalition, or by a fixed
  feasible set. What a group can achieve depends on how its members interact, not only on who
  is in it, and the feasible set changes as the persons bargain. What these frameworks get
  right: given such a summary, the axioms pin down the division exactly, and the theorems say
  which axioms carry the weight.
* **Clocked rounds and random pairwise meetings.** Kiyotaki–Wright has traders meet one other
  trader at a time, at random, in discrete periods, with fixed storage costs; Diamond–Dybvig
  has two dates. Trade among people is structured by who knows and trusts whom, and runs
  continuously. What these models get right: a medium of exchange and a self-fulfilling run
  can each arise from individual best responses alone.
* **A fixed reliability parameter.** The reputation model gives a product one reliability `θ`
  and buyers a Beta belief over it, updated once per period. Reliability comes from the work
  of many persons and changes with them; the variation in outcomes is part of the record
  buyers read, not a draw around a fixed true value. What it gets right: a belief worth many
  past outcomes moves slowly, and repair time scales with prior strength.

None of these counter-points is formalised in this round.

## Not done

* Bondareva–Shapley converse (balanced implies nonempty core): needs closedness of finitely
  generated cones or LP duality, which this Mathlib lacks.
* Reputation: the expected first-passage time of the random posterior. The repair time here is
  the first period at which the expected posterior mean exceeds the target.
* Kiyotaki–Wright: the paper's thresholds are unchecked against the original. The one-shot
  deviation principle is not re-proved.
