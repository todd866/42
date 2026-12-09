# Loss of Cooperation Through the Hardening of Defences

Library: `lean/FortyTwo/Economics/Hardening/` (aggregator `lean/FortyTwo/Economics/Hardening.lean`,
imported by `lean/FortyTwo/Economics.lean`; all five modules registered in `lean/FortyTwoAudit.lean`).
Build target: `cd lean && nice -n 10 lake build FortyTwo.Economics.Hardening`.
No `sorry`, `admit`, `axiom`, `native_decide`, or `maxHeartbeats 0`; `#print axioms` on every
headline theorem reports only `[propext, Classical.choice, Quot.sound]`.

Persons act throughout: note holders, depositors, land purchasers, bank officers, assayers, and
clearing clerks. Banks, clearinghouses, and states are never agents in theorem statements; they
appear only as balance-sheet arrangements (`IssuerLedger`) or public rules (`shockedGame`,
`publicSpecieLabel`) through which persons act.

Labels follow the repository convention: **PROVED** = proved here with the Lean statement matching
the prose claim; **CONDITIONAL** = proved subject to an explicit unproved/assumed premise listed in
the row; **ILLUSTRATION** = direct specialisation or one-line algebraic rewrite (`max_comm`,
existing lemma applied to a specific distribution) rather than a new structural theorem;
**BRIDGE** = classical published result stated faithfully and re-proved; **DEFINITION** =
structure, function, or predicate; **THESIS** = historical, empirical, or interpretive reading not
proved by the Lean kernel. `[verify]` marks details not directly verified against the primary page.

---

## Core Idea and Spine Connections

Credit is a complex, high-dimensional channel carried by identity, reputation, local knowledge,
and bilateral future obligations. Specie is a simple, one-dimensional, publicly verifiable
channel. When trust falls, persons harden their defences by demanding settlement in the simple
channel. Cooperation that only the complex channel could carry is lost (negative-sum relative to
all-credit). Complexity does not vanish: valuation, variance, and measurement concentrate behind
the simple channel (assaying, reserve ratios, clearing, central banking), creating a single point
of failure.

The first three modules reuse existing modules on `main` (carrying a transitive import into `whole`
via `Anthro.PoliticalEconomy.ChannelSaturation`, whose `overflowRate_*` lemmas used here are pure
`max` and division algebra rather than `Unification.Landauer` theorems); `Concentration` directly
imports and applies theorems from `whole` (`Unification.Landauer` and
`Unification.MeasurementCentre`):

| Module | Reuses in `42` | Relation to `whole` (`nine-fourths`) |
|---|---|---|
| `FortyTwo.Economics.Hardening.Saturation` | `Anthro.PoliticalEconomy.ChannelSaturation` (`overflowRate`, `overflowRate_eq_zero_of_le`, `overflowRate_eq_sub`, `excessRatio`, `excessRatio_eq_load_sub_one`) | Import/reuse (`max`/division algebra; transitive import into `whole` via `ChannelSaturation`) |
| `FortyTwo.Economics.Hardening.Complementarity` | `FortyTwo.Economics.BankRuns` (`Bank`, `two_equilibria`, `early`, `late`, `lateStar`); `Hardening.Saturation` | Import/reuse (transitive import into `whole` via `Hardening.Saturation` → `ChannelSaturation`) |
| `FortyTwo.Economics.Hardening.PublicSignal` | `Signalling.Games.FocalPoints` (`Focal`, `rule`, `rule_coordinates`, `code_value`); `Hardening.Complementarity` | Import/reuse (transitive import into `whole` via `Hardening.Complementarity` → `Hardening.Saturation`) |
| `FortyTwo.Economics.Hardening.Concentration` | `Hardening.Saturation`; `Anthro.PoliticalEconomy.ChannelSaturation` | Direct theorem use: `Unification.Landauer` (`ProbDist.pi`, `shannonEntropy_pi`, `shannonEntropy_pointMass`) and `Unification.MeasurementCentre` (`blockProb`, `shannonEntropy_eq_blockProb_add_inner`) |

---

## 1. Saturation Shortfall and the Per-Issuer Kink (`FortyTwo.Economics.Hardening.Saturation`)

Setting. Note holders and depositors present outstanding credit claims `N` for settlement through
specie of capacity `C`. Any feasible settlement `s` satisfies `s ≤ N` and `s ≤ C`, leaving forced
default or suspension `N - s`. Per issuer, bank officers manage specie reserve `reserve` against
outstanding claims `claims` (`IssuerLedger`).

| Declaration | Statement in words | Label | Source / Notes |
|---|---|---|---|
| `minShortfall`, `IssuerLedger`, `issuerLoss`, `issuerLossRatio` | Minimum forced shortfall `max 0 (N - C)` (claims-first `(N, C)`; upstream `Unification.Saturation.forcedLoad C N` takes capacity first `(C, N)`); issuer balance-sheet summary `(claims, reserve)`; per-issuer loss `minShortfall claims reserve`; loss normalised by reserve. | DEFINITION | Upstream `Unification.Saturation` is absent from `42`'s pinned `whole` revision (`v2026.12.07-42`) |
| `minShortfall_eq_overflowRate` | `minShortfall N C = ChannelSaturation.overflowRate N C` (`max_comm 0 (N - C)`). | ILLUSTRATION | One-line `max_comm` reuse link to `Anthro.PoliticalEconomy.ChannelSaturation` |
| `saturation_shortfall_ge` | Any scalar settlement `s ≤ N`, `s ≤ C` leaves forced default/suspension `N - s ≥ max 0 (N - C)`. | PROVED | Local scalar-settlement corollary (distinct from upstream `Unification.Saturation.ChannelLoad.overflow_ge_forcedLoad`, which bounds overflow on a multi-channel `ChannelLoad` using capacity-first `forcedLoad C N`) |
| `saturation_shortfall_eq_iff` | Forced shortfall equals `max 0 (N - C)` iff scalar settlement saturates `s = min N C`. | PROVED | Local scalar-settlement corollary (distinct from upstream `ChannelLoad.overflow_eq_sub_totalCap_iff`, where `overflow = N - C` iff every bounded channel is full) |
| `minShortfall_zero_of_le`, `minShortfall_eq_sub_of_ge` | Minimum shortfall is `0` for `N ≤ C` and equals `N - C` for `C ≤ N`. | PROVED | **UPSTREAM-MOVE**: local scalar copies of `Unification.Saturation.forcedLoad_eq_zero_of_le` and `forcedLoad_eq_sub_of_ge` with swapped arguments `(N, C)` vs `(C, N)` (pending `whole` bump past `v2026.12.07-42`); `minShortfall_zero_of_le` reuses `ChannelSaturation.overflowRate_eq_zero_of_le` |
| `minShortfall_pos_of_gt` | For `C < N`, minimum shortfall equals `N - C` and is strictly positive. | PROVED | Reuses `ChannelSaturation.overflowRate_eq_sub` |
| `minShortfall_slope_one_above` | For `C ≤ N₁, N₂`, `minShortfall N₂ C - minShortfall N₁ C = N₂ - N₁` (slope `1` above capacity). | PROVED | **UPSTREAM-MOVE**: local scalar copy of `Unification.Saturation.forcedLoad_slope_above` with swapped arguments `(N, C)` vs `(C, N)` |
| `minShortfall_kink_at_capacity` | One-step difference-quotient kink at `N = C`: for every `h > 0`, left difference quotient is `0` and right difference quotient is `1`. | PROVED | States one-step difference quotients, not non-differentiability (upstream `Unification.Saturation.forcedLoad_not_differentiableAt` proves `¬ DifferentiableAt ℝ (forcedLoad C) C`) |
| `issuer_forced_default_ge` | Every feasible settlement on `L : IssuerLedger` leaves default/suspension at least `issuerLoss L`. | PROVED | |
| `issuerLoss_zero_of_le_reserve`, `issuerLoss_eq_sub_of_ge_reserve` | Per issuer, losses are `0` when `claims ≤ reserve` and equal `claims - reserve` above reserve. | PROVED | |
| `issuerLoss_slope_one_above_reserve` | At fixed reserve, per-issuer losses rise with exact slope `1` in claims above reserve. | PROVED | |
| `issuerLoss_ratio_kink` | For `reserve > 0`, `issuerLossRatio L = max 0 (claims / reserve - 1)`: identically `0` for `claims / reserve ≤ 1` and equal to `claims / reserve - 1 = ChannelSaturation.excessRatio claims reserve` above `1`. | PROVED | Testable kink in notes-to-specie ratio |
| `pooling_reduces_shortfall`, `pooling_strictly_reduces_shortfall` | Pooling specie reserves across issuers weakly reduces aggregate forced shortfall, and strictly reduces it whenever one issuer holds surplus specie (`claims < reserve`) while another faces shortfall (`reserve < claims`). | PROVED | Clearinghouse / reserve-pooling corollary |

---

## 2. Hardening Complementarity (`FortyTwo.Economics.Hardening.Complementarity`)

Setting. `n ≥ 2` persons (`Fin G.n`) choose `Action.credit` or `Action.specie`. When fraction `x`
of the other `n - 1` persons harden, `credit` pays `uC - d * x` (`d > 0`) and `specie` pays `uS`.
The module also extends `FortyTwo.Economics.BankRuns.Bank` (Diamond and Dybvig 1983) and links
reserve-drain erosion to `Hardening.Saturation.minShortfall`.

| Declaration | Statement in words | Label | Source / Notes |
|---|---|---|---|
| `Action`, `HardeningGame`, `otherHardeners`, `otherHardenFrac`, `actionPayoff`, `personPayoff`, `totalPayoff`, `hardeningGain`, `tippingFraction`, `allCredit`, `allSpecie`, `IsNashEq`, `IsStrictNashEq`, `ddTippingFraction`, `reserveDrainCreditPayoff` | Actions (`credit`, `specie`); symmetric `n`-person game parameters; count/fraction of other hardeners; individual and total payoffs; hardening gain; tipping fraction `(uC - uS) / d`; pure profiles and Nash predicates; Diamond–Dybvig tipping fraction; reserve-drain credit payoff. | DEFINITION | Strategic-complementarity structure cf. Cooper and John (1988), DOI `10.2307/1885539` |
| `denom_pos`, `otherHardeners_update_self`, `otherHardenFrac_update_self`, `personPayoff_update_self`, `otherHardenFrac_allCredit`, `otherHardenFrac_allSpecie`, `otherHardenFrac_mem_Icc`, `IsStrictNashEq.toNashEq` | Counting, self-update invariance, boundary fractions (`0` and `1`), unit-interval bounds, and strict-to-weak Nash implication. | PROVED (helper) | |
| `hardeningGain_eq`, `strategic_complements_strictMono`, `strategic_complements_profile`, `bestResponse_monotone` | Choices are strategic complements: the marginal gain to hardening (`uS - uC + d * x`) strictly increases in the fraction and count of other persons who harden, making the best-response correspondence monotone. | PROVED | |
| `allCredit_strictNash`, `allSpecie_strictNash`, `two_strict_equilibria` | When `uS < uC` and `uC - d < uS`, both `allCredit` and `allSpecie` are strict Nash equilibria (hence Nash equilibria). | PROVED | |
| `equilibrium_personPayoffs`, `allSpecie_pareto_dominated`, `allSpecie_negative_sum` | Under `uS < uC`, every person receives strictly less at `allSpecie` than at `allCredit`, and total welfare falls by exact amount `n * (uC - uS) > 0` (negative-sum relative to all-credit). | PROVED | |
| `any_hardener_strictly_pareto_dominated`, `allCredit_unique_welfare_maximizer` | Under `uS < uC`, even a single hardener strictly lowers every person's payoff below `uC`, so `allCredit` uniquely maximises total welfare across all profiles. | PROVED | |
| `tippingFraction_mem_Ioo`, `specie_bestResponse_iff`, `specie_strictBestResponse_iff`, `credit_strictBestResponse_iff` | Under `uS < uC` and `uC - d < uS`, `tippingFraction G = (uC - uS) / d ∈ (0, 1)`; hardening is a weak (strict) best response iff the fraction of other hardeners is `≥` (`>`) `tippingFraction G`, and credit is the unique strict best response iff `<`. | PROVED | |
| `dd_late_strictAnti`, `dd_tipping_iff`, `dd_two_equilibria_and_negative_sum` | In `BankRuns.Bank` (Diamond and Dybvig 1983), when `1 < r₁`, `late f` strictly falls in `f` on `f r₁ ≤ 1` (`f₂ < 1`); on `f r₁ ≤ 1, f < 1`, early withdrawal is a best response iff `ddTippingFraction B ≤ f`; under the multiplicity condition `1 < r₁ ≤ R / (1 + λ (R - 1))` together with the explicit strict solvency hypothesis `λ r₁ < 1` (`Bank.two_equilibria` gives only `λ r₁ ≤ 1`), both equilibria hold, `λ ≤ ddTippingFraction B < 1 / r₁`, and no-run aggregate consumption exceeds full-liquidation consumption `1` by `(R - 1)(1 - λ r₁) > 0`. | PROVED | Extends `FortyTwo.Economics.BankRuns` (cf. Diamond and Dybvig 1983, DOI `10.1086/261155`) |
| `reserveDrain_payoff_strictAnti_above_reserve` | When credit payoff erodes linearly with `minShortfall D C` (`α > 0`), payoff equals `uC` at `D = C` and falls strictly with slope `-α` for hardening demand `C < D₁ < D₂`. | PROVED | Reuse link to `Hardening.Saturation` |

*Note on war modules:* No dedicated war negative-sum module was present on `origin/main` (only
`Anthro.Power.Lanchester`, `Anthro.Power.WarAltruism`, and `Signalling.Games.WarOfAttrition`), so
Pareto dominance and the negative-sum gap are proved directly in `allSpecie_pareto_dominated`,
`allSpecie_negative_sum`, and `dd_two_equilibria_and_negative_sum`.

---

## 3. Public Signals and Focal-Point Tipping (`FortyTwo.Economics.Hardening.PublicSignal`)

Setting. A public announcement requiring specie for a designated class of payments imposes a cost
`c > 0` on remaining in credit (`shockedGame G c`), and acts as a shared low-dimensional code
(`publicSpecieLabel i₀`) over `N ≥ 3` settlement conventions (one publicly singled-out specie
convention and at least two unlabelled complex/local credit conventions).

| Declaration | Statement in words | Label | Source / Notes |
|---|---|---|---|
| `shockedGame`, `inCreditBasin`, `inSpecieBasin`, `bestResponseStep`, `publicSpecieLabel` | Shocked hardening game (`uC - c`); credit and specie basins of attraction; synchronous best-response step; Boolean public-announcement label singling out `i₀ : Fin N`. | DEFINITION | |
| `tippingFraction_shift`, `tippingFraction_strictAnti_cost`, `tippingFraction_multiShock` | Credit-cost shock `c` (or finite sum of shocks `∑ k, c k`) shifts `tippingFraction` downward by exact amount `c / d` (`(∑ k, c k) / d`). | PROVED | |
| `basin_flip_band`, `exists_moderate_tipping_signal` | Every fraction `x ∈ (tippingFraction G - c / d, tippingFraction G)` flips from `inCreditBasin G` to `inSpecieBasin (shockedGame G c)`; for any `x ∈ (0, tippingFraction G)` there exists a moderate `c > 0` preserving both strict equilibria while flipping `x` into the hardened basin. | PROVED | |
| `profile_basin_flip` | If every person observes `otherHardenFrac s i` in the flip band, synchronous best-response updating sends `s` to `allCredit` before the announcement and to `allSpecie` after it. | PROVED | |
| `specie_strictly_dominant_of_large_shock` | If `uC - uS < c`, the tipping fraction turns negative, `allCredit` ceases to be a Nash equilibrium, and `specie` strictly dominates `credit` for every person under every profile. | PROVED | |
| `marginal_shock_tips_with_background` | Two shocks (`c_bg` and `c_pub`), neither sufficient alone to leave the credit basin, cross the tipping threshold together when `tippingFraction G - (c_bg + c_pub) / d < x`. | PROVED | Formalises "one shock among several" |
| `publicSpecieLabel_focal` | For `N ≥ 3` conventions, `publicSpecieLabel i₀` makes `i₀` the unique focal convention in the sense of `Signalling.Games.FocalPoints.Focal`. | PROVED | Uses `Signalling.Games.FocalPoints` (`N ≥ 3` required because `N = 2` makes both Boolean labels unique) |
| `publicSignal_selects_focal_convention` | Under `publicSpecieLabel i₀` (`N ≥ 3`), the unique focal rule `FocalPoints.rule` picks `i₀`, is code-invariant, coordinates with probability `1 > 1 / N` (vs `1 / N` without a code), forms a strict pure Nash equilibrium, and selects `(i₀, i₀)` even when an unlabelled credit convention `j` pays strictly more (`d i₀ < d j`). | PROVED | Directly invokes `FocalPoints.rule_coordinates` and `FocalPoints.code_value` (cf. Schelling 1960) |

---

## 4. Measurement Concentration (`FortyTwo.Economics.Hardening.Concentration`)

Setting. Compares `k` independent settlement/valuation/information channels against a single
concentrated one-dimensional channel across three formal models: settlement capacity, independent
channel variance, and finite Shannon entropy (`Unification.Landauer`, `Unification.MeasurementCentre`).

| Declaration | Statement in words | Label | Source / Notes |
|---|---|---|---|
| `uniformCap`, `concentratedCap`, `totalCap`, `failChannel`, `lostFraction`, `portfolioVar`, `channelVarShare`, `uniformWeight`, `concentratedWeight`, `multiChannelDist`, `failOneInfoChannel` | Uniform (`C / k`) vs concentrated (`C` on `i₀`) capacity vectors; single-channel failure and lost fraction; portfolio variance `σ² ∑ w_i²` and variance share; `k`-channel product distribution (`Landauer.ProbDist.pi`) and single-channel failure (`ProbDist.pointMass`). | DEFINITION | |
| `totalCap_uniform`, `totalCap_concentrated`, `totalCap_failChannel` | Both capacity profiles sum to `C`; failing channel `j` reduces total capacity by `cap j`. | PROVED (helper) | |
| `uniform_single_failure` | With `k ≥ 1` symmetric channels (`C > 0`), failing one channel removes fraction `1 / k` of capacity, leaving `C (1 - 1 / k) > 0` for `k ≥ 2`. | PROVED | |
| `concentrated_single_failure_spof` | With capacity `C > 0` concentrated on one channel `i₀`, failing `i₀` removes fraction `1` (`100%`), leaving `0` (single point of failure). | PROVED | |
| `spof_vs_k_channels_shortfall` | For `k ≥ 2` and demand `0 < N ≤ C (1 - 1 / k)`, losing one of `k` channels causes zero shortfall (`minShortfall = 0`), while losing the concentrated channel causes total forced default `N > 0`. | PROVED | Combines `Concentration` with `Hardening.Saturation` |
| `portfolioVar_uniform`, `portfolioVar_concentrated` | Uniform weights give variance `σ² / k` (variance share `1 / k` each); concentrated weight on `i₀` gives variance `σ²` (variance share `1` on `i₀`, `0` elsewhere). | PROVED | |
| `portfolioVar_bounds`, `concentrated_var_k_fold_larger` | Across all nonnegative normalised weights (`∑ w_i = 1`), `σ² / k ≤ portfolioVar σ² w ≤ σ²`; 1D concentration is strictly `k`-fold larger than uniform for `k ≥ 2`, `σ² > 0`. | PROVED | |
| `multiChannel_entropy_eq`, `multiChannel_single_failure_entropy` | Total Shannon entropy of `k` independent identical channels is `k H`; collapsing one channel to a point mass drops entropy to `(k - 1) H`, removing exact fraction `1 / k` (`> 0` left for `k ≥ 2`). | PROVED | Uses `Unification.Landauer.shannonEntropy_pi` and `shannonEntropy_pointMass` |
| `concentrated_info_failure_removes_all` | Given an arbitrary distribution `q` assumed to satisfy `shannonEntropy q = k * shannonEntropy p` (premise not derived from `multiChannelDist` or `concentratedCap`; any positive-entropy distribution loses fraction `1` under a point mass), replacing `q` by `ProbDist.pointMass ω₁` drops entropy to `0`, removing fraction `1 > 1 / k` (`k ≥ 2`). | CONDITIONAL | Premise: `hq : shannonEntropy q = k * shannonEntropy p`. Uses `Unification.Landauer.shannonEntropy_pointMass` |
| `readout_entropy_decomposition` | Specialises `Unification.MeasurementCentre.shannonEntropy_eq_blockProb_add_inner` to `multiChannelDist k p` for an arbitrary finite readout codomain `κ`: `k * shannonEntropy p` equals `shannonEntropy (blockProb ... blk)` plus the weighted within-block conditional entropy `innerEntropy`. | ILLUSTRATION | Direct specialisation of `Unification.MeasurementCentre.shannonEntropy_eq_blockProb_add_inner` |

---

## Label Counts

| Label | Count | Declarations / Entries |
|---|---:|---|
| DEFINITION | 35 | 4 (`Saturation`) + 15 (`Complementarity`) + 5 (`PublicSignal`) + 11 (`Concentration`) |
| PROVED (headline) | 53 | 14 (`Saturation`, incl. 3 `UPSTREAM-MOVE` scalar copies of `forcedLoad_*`) + 20 (`Complementarity`, incl. 3 Diamond–Dybvig extensions) + 10 (`PublicSignal`) + 9 (`Concentration`) |
| PROVED (helper) | 11 | 8 (`Complementarity`) + 3 (`Concentration`) |
| BRIDGE | 0 | Classical `BankRuns.two_equilibria` and `FocalPoints.no_code_coord` are imported as existing BRIDGEs rather than re-declared; our theorems extend them |
| PROVED-WEAKER | 0 | |
| CONDITIONAL | 1 | `concentrated_info_failure_removes_all` (premise `shannonEntropy q = k * shannonEntropy p`) |
| NAMED PREMISE | 0 | |
| ILLUSTRATION | 2 | `minShortfall_eq_overflowRate` (`max_comm`); `readout_entropy_decomposition` (specialisation of `shannonEntropy_eq_blockProb_add_inner`) |
| THESIS | 3 | Worked Panic of 1837 reading; antebellum empirical kink identification; measurement concentration into clearing/central-banking institutions (below) |

---

## Worked Historical Reading: The Panic of 1837 (THESIS)

**Status: THESIS.** Nothing in `FortyTwo.Economics.Hardening.*` proves any historical claim about
the United States economy in 1836–1837. The Lean theorems establish structural properties of the
formal models; mapping those structures onto antebellum credit networks, specie flows, and the
Panic of 1837 is an interpretive reading subject to historical evidence and competing explanations.

### The hardening reading

In the mid-1830s, antebellum U.S. commerce relied heavily on a multi-channel credit system:
officers of hundreds of state-chartered banks issued banknotes circulating at locally negotiated
discounts,
merchants settled trade through bills of exchange and personal credit endorsements, and clearing
depended on local knowledge of issuers, borrowers, and cotton-trade counterparties. Specie (gold
and silver coin) functioned as the one-dimensional, publicly verifiable settlement channel.

Under the hardening lens:
1. **Credit-to-specie complementarity (`Complementarity`):** As long as note holders, depositors,
   and merchants accepted banknotes and bills at near par, credit carried transactions far beyond
   physical specie stocks (`uC > uS`). Once a sufficient fraction of claimants demanded specie
   redemption, reserve drain lowered the expected value of staying in credit (`uC - d * x < uS`),
   turning individual caution into a self-reinforcing run (`two_strict_equilibria`,
   `allSpecie_negative_sum`).
2. **One shock among several, not the sole cause (`PublicSignal`):** On 11 July 1836, Treasury
   officials under President Andrew Jackson issued the **Specie Circular**, directing land-office
   receivers to accept only gold and silver (with a brief exception for actual settlers) for
   public-land purchases. In `PublicSignal`, this acts both as a credit-cost shock (`c_pub > 0`
   lowering `tippingFraction`) and as a salient public label (`publicSpecieLabel`) distinguishing
   specie from all banknote conventions. Crucially, `marginal_shock_tips_with_background` models
   the Circular as **one shock among several**, not the single cause: when background reserve
   pressure (`c_bg`) is already elevated, a public announcement that would have been absorbed on
   its own can push the system across the tipping threshold.
3. **Forced suspension (`Saturation`):** When New York bank officers suspended specie payments in
   May 1837 (followed across the country), aggregate redemption demand exceeded specie reserves
   (`N > C`), making suspension or default arithmetically unavoidable (`saturation_shortfall_ge`).
4. **Measurement concentration (`Concentration`):** After the crisis, complexity did not vanish
   from the monetary system; it concentrated around the specie channel in the form of tighter
   statutory reserve ratios, banknote-reporter tables and assaying, clearinghouse arrangements
   (later institutionalised in the New York Clearing House in 1853), and eventually central
   reserve pooling (`pooling_strictly_reduces_shortfall`) — shifting vulnerability onto systemic
   reserve hubs (`concentrated_single_failure_spof`).

### Historiography and the strongest objection (Temin 1969 vs. Rousseau 2002)

* **Strongest objection — the international-causes view: Peter Temin (1969), *The Jacksonian
  Economy* (New York: W. W. Norton & Company).** Temin challenged the traditional domestic-policy
  narrative that blamed Andrew Jackson's Bank War, the Deposit Act of 1836, and the Specie
  Circular for the inflation of 1835–1836 and the Panic of 1837. In Temin's account, the antebellum
  boom was driven primarily by international silver inflows (Mexican silver retained in the United
  States as merchants trading with China switched to bills on London for opium-related trade) and
  British capital inflows, while the crisis of 1837 was triggered externally when the directors of
  the Bank of England raised its discount rate in 1836 and curtailed credit to Anglo-American
  merchant houses, causing cotton prices to
  collapse and reversing specie flows back toward Britain. Under Temin's reading, the Specie
  Circular had little aggregate effect on the national specie stock or the panic's timing. Any
  hardening reading must take Temin's evidence seriously: domestic policy alone cannot explain the
  simultaneous Anglo-American credit contraction or the collapse in cotton prices.
* **Re-evaluating domestic specie drains: Peter L. Rousseau (2002), "Jacksonian Monetary Policy,
  Specie Flows, and the Panic of 1837", *The Journal of Economic History* 62(2), 457–488, DOI
  `10.1017/S0022050702000566` (verified on Crossref; earlier NBER Working Paper 7528, DOI
  `10.3386/w7528`).** Using higher-frequency balance-sheet and specie-flow series for New York
  and regional banks, Rousseau argues that Jacksonian fiscal operations — specifically the
  supplemental interbank transfers of federal surpluses mandated by the Deposit Act of 1836 and
  the interior specie drain reinforced by the Specie Circular — substantially depleted New York
  City banks' specie reserves between autumn 1836 and spring 1837, leaving the eastern financial
  centre vulnerable when British credit tightened.
* **Synthesis in our model:** `tippingFraction_multiShock` and `marginal_shock_tips_with_background`
  accommodate both Temin (1969) and Rousseau (2002) without claiming exclusivity for the Circular.
  External tightening by Bank of England directors and falling cotton prices supply major background
  pressure
  `c_bg` (raising counterparty risk and draining coastal reserves); domestic fiscal transfers and
  the Specie Circular supply an additional shock `c_pub` and a public focal signal. Whether
  `c_bg` alone would have crossed the tipping threshold without `c_pub` is an empirical question
  for antebellum historiography, not something settled by the formal model.

---

## Testable Kink Prediction and Data Availability (THESIS)

**Empirical prediction (`issuerLoss_ratio_kink`, THESIS when mapped to historical banks).**
For each note-issuing bank arrangement `i` with pre-panic notes and deposits `N_i` and specie
reserves `R_i > 0`, forced redemption shortfall per unit of specie under a hardening shock is
threshold-linear in the notes-to-specie ratio `N_i / R_i`:

`loss_i / R_i = max 0 (N_i / R_i - 1)`

— zero when `N_i / R_i ≤ 1`, and rising with unit slope above the threshold `N_i / R_i = 1` (with
a sharp kink at `N_i / R_i = 1`, `minShortfall_kink_at_capacity`). In empirical cross-sections
around 1837, a real-world test would compare failure/suspension incidence, note-discount losses,
or forced asset liquidation against pre-panic `(notes + deposits) / specie` (controlling for
interbank balances, state suspension laws, and regional cotton exposure, since statutory
suspension of convertibility truncates actual asset liquidation even when `N_i > R_i`).

**Candidate dataset: Warren E. Weber's antebellum state-bank balance-sheet data.**
* **Dataset:** Warren E. Weber, *Balance Sheets for U.S. Antebellum State Banks* (1800–1860;
  companion census 1782–1861 documented in W. E. Weber, "Early State Banks in the United States:
  How Many Were There and When Did They Exist?", *The Journal of Economic History* 66(2), 2006,
  DOI `10.1017/S0022050706000180`, verified on Crossref; Federal Reserve Bank of Minneapolis
  Working Paper 634, DOI `10.21034/wp.634`).
* **Availability:** Openly accessible online through the Federal Reserve Bank of Minneapolis
  Research Database collection `wd375w37w`
  (`https://researchdatabase.minneapolisfed.org/collections/wd375w37w`).
* **Licence status:** Provided publicly for academic and research use with attribution under
  Federal Reserve Bank of Minneapolis institutional terms. No explicit standard open-data licence
  (such as CC-BY or CC0) was confirmed from machine-readable metadata (`researchdatabase.minneapolisfed.org`
  returned HTTP 403 to automated non-browser checks, and DataCite held no rights record for the
  collection handle); therefore item-level redistribution rights are marked `[verify]` and no data
  files were downloaded or bundled in this repository.

---

## Where This Runs Counter to the Program's Ontology

The formal modules here reuse and extend standard economic models (`BankRuns`, `FocalPoints`,
symmetric `n`-person games, scalar balance sheets). Those models carry simplifications that run
counter to the wider programme's ontology, and they are stated plainly here:

* **Money and credit as flat scalars.** Standard bank-run theory (Diamond and Dybvig 1983,
  formalised in `FortyTwo.Economics.BankRuns`) treats deposits as a single homogeneous scalar unit
  paying `r₁` at date 1 or `R(1 - f r₁)/(1 - f)` at date 2, and `HardeningGame` / `IssuerLedger`
  similarly compress credit into `uC`, `d`, `N`, and `C`. In reality, credit is a high-dimensional
  web of particular obligations, personal reputations, collateral customs, and local knowledge
  (compare `Anthro.PoliticalEconomy.DebtCodeLayer`, where scalar debt discards non-quantified
  dimensions of obligation). Reducing credit to a scalar payoff hides *what* cooperation is lost
  when settlement hardens: not just a higher return `uC - uS`, but the collapse of relational
  information that cannot be represented in a one-dimensional specie ledger.
* **Anonymous aggregate fractions and clocked rounds.** Both `BankRuns` (a continuum with
  withdrawal fraction `f` across two dates) and `HardeningGame` (simultaneous choice responding to
  `otherHardenFrac s i`, plus synchronous `bestResponseStep`) replace structured, continuous-time
  social networks with anonymous averages and clocked updates. In antebellum banking, runs
  propagated along specific correspondent chains, postal routes, and merchant networks rather than
  uniformly across an anonymous population.
* **Fixed payoff parameters and clean channel independence.** `Concentration` models the credit
  regime as `k` independent equal-variance or product-distribution channels (`ProbDist.pi`). Real
  credit channels are correlated, overlapping, and adaptive rather than strictly independent;
  conversely, specie settlement is never purely zero-friction or completely unmediated.
* **What the standard models get right.** Despite flattening money into a scalar, Diamond–Dybvig
  and strategic-complementarity models isolate three structural facts cleanly: (1) self-fulfilling
  runs and negative-sum hardening equilibria arise from individual best responses alone, without
  invoking panic or irrationality (`two_strict_equilibria`, `allSpecie_negative_sum`);
  (2) liquidity transformation (`r₁ > 1`) creates an exact tipping threshold (`ddTippingFraction`,
  `tippingFraction`) that small shocks can cross; and (3) finite settlement capacity imposes a hard
  threshold-linear accounting floor (`minShortfall`, `issuerLoss_ratio_kink`) independent of
  institutional detail.

---

## References (Crossref verification status)

* D. W. Diamond and P. H. Dybvig (1983), "Bank Runs, Deposit Insurance, and Liquidity",
  *Journal of Political Economy* 91(3), 401–419, DOI `10.1086/261155` (verified on Crossref).
* R. Cooper and A. John (1988), "Coordinating Coordination Failures in Keynesian Models",
  *The Quarterly Journal of Economics* 103(3), 441–463, DOI `10.2307/1885539` (verified on Crossref).
* P. Temin (1969), *The Jacksonian Economy*, New York: W. W. Norton & Company.
* P. L. Rousseau (2002), "Jacksonian Monetary Policy, Specie Flows, and the Panic of 1837",
  *The Journal of Economic History* 62(2), 457–488, DOI `10.1017/S0022050702000566` (verified on
  Crossref; NBER WP 7528, DOI `10.3386/w7528`).
* W. E. Weber (2006), "Early State Banks in the United States: How Many Were There and When Did
  They Exist?", *The Journal of Economic History* 66(2), 433–455, DOI
  `10.1017/S0022050706000180` (verified on Crossref; Minneapolis Fed WP 634, DOI `10.21034/wp.634`);
  dataset *Balance Sheets for U.S. Antebellum State Banks* (1800–1860), Federal Reserve Bank of
  Minneapolis Research Database (`wd375w37w`).
* T. C. Schelling (1960), *The Strategy of Conflict*, Cambridge, MA: Harvard University Press.
