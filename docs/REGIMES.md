# Regime change in Lean 4: democratisation, protest cascades and coups

Lean library: [`lean/Anthro/Regimes/`](../lean/Anthro/Regimes/), aggregator
[`lean/Anthro/Regimes.lean`](../lean/Anthro/Regimes.lean). Namespaces
`Unification.Anthro.Regimes.{Democratisation, Tipping, Coups}`. Build with
`cd lean && lake build Anthro.Regimes`.

Every module ends with an axiom audit: each declaration depends only on `propext`,
`Classical.choice` and `Quot.sound`. No `sorry`, `admit`, `native_decide` or custom axioms. Every
module is listed in `exportedModules` in `lean/FortyTwoAudit.lean`.

Scope: the actors are persons: members of an elite, citizens, protesters, officers, a leader.
"The state" is never an agent. No international war is modelled. The labels follow the legend in
[`SELECTORATE.md`](SELECTORATE.md).

## Sources

* D. Acemoglu and J. A. Robinson (2006), *Economic Origins of Dictatorship and Democracy*,
  Cambridge University Press, doi 10.1017/CBO9780511510809 (Crossref gives the online date as
  December 2005).
* D. Acemoglu and J. A. Robinson (2001), "A theory of political transitions", *American Economic
  Review* 91(4):938–963, doi 10.1257/aer.91.4.938.
* D. Acemoglu and J. A. Robinson (2000), "Why did the West extend the franchise? Democracy,
  inequality, and growth in historical perspective", *Quarterly Journal of Economics*
  115(4):1167–1199, doi 10.1162/003355300555042.
* M. Granovetter (1978), "Threshold models of collective behavior", *American Journal of
  Sociology* 83(6):1420–1443, doi 10.1086/226707.
* T. Kuran (1991), "Now out of never: the element of surprise in the East European revolution of
  1989", *World Politics* 44(1):7–48, doi 10.2307/2010422.
* J. T. Quinlivan (1999), "Coup-proofing: its practice and consequences in the Middle East",
  *International Security* 24(2):131–165, doi 10.1162/016228899560202.
* F. W. Lanchester (1916), *Aircraft in Warfare: The Dawn of the Fourth Arm*, Constable (no DOI)
  [verify].

DOIs checked against Crossref on 9 Dec 2026.

---

## 1. Democratisation as a credible commitment (`Democratisation.lean`)

Stylised from Acemoglu and Robinson. The elite are a share `δ` of the population with income
share `θ` (`0 < δ < θ < 1`, mean income `1`). Values are normalised discounted streams with
`β ∈ (0, 1)`. The revolution threat is present now; revolution destroys a share `μ` of income and
gives citizens `(1 - μ)/(1 - δ)` for ever and the elite `0`. Democracy gives everyone `1` for
ever. A concession redistributes fully now and, later, only in periods when the threat recurs
(probability `q`). Citizens revolt iff revolution is strictly better.

NAMED PREMISES: (a) the median person is a citizen (this needs `δ ≤ 1/2`, which `Valid` does
not impose) and (a') there is no deadweight cost of redistribution, so that citizen's ideal is
full redistribution; (b) non-credibility: the elite redistribute in a later period only if the
threat recurs then; (c) no repression option; (d) one decision period.

| Claim | Declaration | Status |
|---|---|---|
| Parameters, standing assumptions, elite options, incomes, citizens' and elite values, revolution, `μ* = δ + β·(1 - q)·(θ - δ)` | `Params`, `Valid`, `Action`, `yP`, `yR`, `citizenValue`, `Revolts`, `eliteBase`, `eliteValue`, `muStar` | DEFINITION |
| Unfoldings of the elite payoff | `eliteValue_of_revolts`, `eliteValue_of_not` | DEFINITION |
| Elite payoffs are nonnegative; `1 - δ > 0`; `θ/δ > 1`; an unopposed concession is worth at least democracy to the elite | `eliteValue_nonneg`, `one_sub_δ_pos`, `θ_div_δ_gt_one`, `concede_base_ge_one` | PROVED |
| **Threat**: citizens revolt against the status quo iff `μ < θ` | `threat_iff` | PROVED |
| **Non-credibility**: a concession fails to stop revolution iff `μ < μ*` | `noncredible_iff` | PROVED |
| **Democracy accepted** iff `δ ≤ μ` | `democracy_accepted_iff` | PROVED |
| `μ* ≤ θ` | `muStar_le_θ` | PROVED |
| **Democratisation is the elite's strict best response iff the threat is present, promises are not credible and democracy is accepted; equivalently iff `δ ≤ μ < δ + β·(1 - q)·(θ - δ)`** | `democratise_best_iff` | CONDITIONAL (premises a–d; cf. Acemoglu and Robinson 2001, 2006) |
| More frequent threats narrow the window: `q₁ < q₂ ⇒ μ*(q₂) < μ*(q₁)` | `muStar_strictAnti_q` | PROVED |
| At `q = 1` (promises fully credible) the window is empty | `credible_no_democratisation` | PROVED |
| **Link to the selectorate model**: for `N > 0`, `δ ≤ 1/2` (not implied by `Valid`), `p > 0`, `R ≥ 0`, moving the winning coalition from the elite (`δ·N`) to a majority (`N/2`) weakly lowers a leader's slack | `democratisation_lowers_slack` | PROVED (application of `Selectorate.Loyalty.slack_anti_W`) |
| Franchise extensions in history happened for this reason | — | THESIS |

The condition has a lower bound as well as an upper one. Democratisation needs `δ ≤ μ`: if
revolution is cheaper than that, citizens prefer revolution even to democracy, and the elite gain
nothing by democratising (all three options pay `0`).

## 2. Protest thresholds, tipping and preference falsification (`Tipping.lean`)

`n` persons, numbered `0, …, n-1`; person `i` joins once at least `t i` persons are in.
`joiners n t r` counts those whose threshold is met at `r` (the threshold distribution function,
unnormalised). Starting from nobody, everyone updates together; the equilibrium is the state after
`n + 1` steps.

| Claim | Declaration | Status |
|---|---|---|
| Joiners at `r`, equilibrium, private opposition (`t i ≤ n`) | `joiners`, `equilibrium`, `privateOpposition` | DEFINITION |
| `joiners` is monotone and at most `n`; the process rises; it stays below every fixed point; at each step it is fixed or has risen at least once per step | `joiners_mono`, `joiners_le`, `iterate_mono`, `iterate_le_fixed`, `iterate_fixed_or_ge` | PROVED |
| The equilibrium is a fixed point | `equilibrium_fixed` | PROVED |
| **The equilibrium is the least fixed point of the threshold distribution function** | `equilibrium_isLeast` | BRIDGE (Granovetter 1978: equilibrium at the first crossing of the distribution function with the diagonal) |
| The process is constant from step `n + 1` on | `iterate_stable` | PROVED |
| Thresholds `0, 1, …` and the same with person `1` raised from `1` to `2` (one change, by one) | `uniformThresholds`, `perturbedThresholds`, `perturbed_one_change` | DEFINITION |
| Equilibrium `n` under the first, `1` under the second (`n ≥ 1`) | `equilibrium_uniform`, `equilibrium_perturbed`, `granovetter_example` | BRIDGE (Granovetter's example, for every `n`) |
| His hundred-person case: participation share `1` versus `1/100` | `granovetter_hundred` | ILLUSTRATION |
| **Public participation never exceeds private opposition** | `public_le_private` | PROVED (cf. Kuran 1991) |
| Both distributions have `n` private opponents; the gap between private opposition and public participation is `0` in one and `n - 1` in the other | `falsification_example` | ILLUSTRATION |
| Revolutions surprise observers because of preference falsification | — | THESIS |

Clarification: "from near 0 to near 1" is exact here as a fall from `1` to `1/n` when person
`1`'s threshold is raised from `1` to `2` (the share `1/n` is near `0` only for large `n`); read
the other way, lowering that threshold takes participation from `1/n` to `1`.

## 3. Coups as coordination, and the price of coup-proofing (`Coups.lean`)

A leader's `N` armed officers either join a coup or defend her. With one force, the coup succeeds
iff conspirators are a strict majority. With `m` counterbalancing forces of `s` officers each, a
force not captured defends the leader, so the coup needs a strict majority in every force.

NAMED PREMISES: (a) each force can stop a coup on its own; (b) counterbalanced forces fight an
armed opponent piecemeal, so square-law strength is `e·Σ kᵢ²` (dynamics in
`Anthro.Power.Lanchester`).

| Claim | Declaration | Status |
|---|---|---|
| Success in one force; success in `m` forces; square-law strength of separate forces | `UnifiedSucceeds`, `SplitSucceeds`, `squareStrength` | DEFINITION |
| One force of `N ≥ 1`: exactly `⌊N/2⌋ + 1` conspirators needed | `unified_threshold` | PROVED |
| `m` forces of `s ≥ 1`: exactly `m·(⌊s/2⌋ + 1)` needed | `split_threshold` | CONDITIONAL (premise a) |
| For `e ≥ 0`, any split has square-law strength at most that of the whole force | `piecemeal_le_concentrated` | CONDITIONAL (premise b; cf. Lanchester's concentration principle) |
| **Trade-off**: for `m ≥ 1` forces of even size `s ≥ 2`, the least number of conspirators rises by exactly `m - 1` (from `N/2 + 1`), and square-law strength is divided by exactly `m` | `coup_proofing_tradeoff` | CONDITIONAL (premises a, b; cf. Quinlivan 1999) |
| Leaders coup-proof at the expense of military effectiveness | — | THESIS |

Scope note: the exact rise `m - 1` is proved for even `s`. For odd `s` the threshold is still
`split_threshold`'s `m·(⌊s/2⌋ + 1)`, but the difference from the one-force threshold is not stated
as a theorem here.

## 4. Median voter link

The assemblies branch, which proves Black's median voter theorem, had not landed on `origin/main`
when this was written (checked 9 Dec 2026). `Selectorate.Forecast.forecast_focal` therefore still
uses its own weighted-median proof (`median_unbeaten`). Once assemblies lands, re-derive it from
that theorem.

## Where this runs counter to the program's ontology

- **Two aggregate classes and one decision period.** The democratisation model has two classes
  with fixed incomes, a single decision, and a recurring threat that is an exogenous probability
  `q`. Real transitions involve many groups, repeated bargaining and endogenous organisation of
  the threat. Where the window `δ ≤ μ < μ*` is quoted, it is a result about this stylised
  structure, not a forecast.
- **Clocked rounds and a scalar threshold.** The tipping model updates all persons together in
  discrete rounds, each person has one threshold, and the network of who observes whom is flat
  (everyone sees the count). Counter-results from the literature: threshold cascades depend on
  who is connected to whom, so a fixed threshold distribution does not fix the outcome
  (Watts, *A simple model of global cascades on random networks*, Proc. Natl. Acad. Sci. 99
  (2002) [verify]). Not formalised here.
- **Natural variation in thresholds is treated as given.** Thresholds are fixed numbers; the
  model has no account of how they form or move, which is what the source's own example turns on
  (one person's threshold changing a whole outcome).
- **Low-dimensional proxies.** A single cost share `μ`, a single count of participants and a
  square-law strength stand in for processes with many dimensions (grievance, information,
  coordination, command structure). The coup model's square law is Lanchester's attrition
  rule, marked unverified above, applied to a coordination problem it was not written for.

What the source gets right: the commitment problem is real, and the three models identify
sharp, checkable conditions (the window for concession, the first crossing for protest, the
`m - 1` price of splitting). They are theorems about their models, and the label on each row says
how far the claim reaches.
