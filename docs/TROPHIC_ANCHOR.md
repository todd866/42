# Apex predators as anchors of inland ecosystems: trophic cascades, drying feedback, glacial amplification, and co-adaptation

Lean library: [`lean/Anthro/Ecology/TrophicAnchor/`](../lean/Anthro/Ecology/TrophicAnchor/), aggregator
[`lean/Anthro/Ecology/TrophicAnchor.lean`](../lean/Anthro/Ecology/TrophicAnchor.lean).
Namespaces `Anthro.Ecology.TrophicAnchor.{TrophicChain, DryingFeedback, GlacialForcing, AfricaContrast}`.
Build with `cd lean && nice -n 10 lake build Anthro.Ecology.TrophicAnchor`.

Every module ends with an axiom audit confirming that every declaration depends solely on
`propext`, `Classical.choice`, and `Quot.sound` (zero `sorry`, `admit`, `native_decide`, or
custom axioms), and every module is listed in `exportedModules` in `lean/FortyTwoAudit.lean`.

## Spine and reuse

* `TrophicChain.lean` imports `Unification.StateFormation.Yield` from the upstream `whole`
  library (`nine-fourths`), expressing vegetation regeneration and grazing drawdown directly as
  `LogisticReservoir.netDrift`, `eqReservoir`, `netDrift_eq_zero_iff`, `eqReservoir_pos_iff`,
  and `eqReservoir_strictAnti`.
* `DryingFeedback.lean` imports `Anthro.Appetite.SetPoint` (`exists_unique_eq`, `stable_sign`)
  for equilibrium uniqueness and stability on the dry and wet plateaus, and couples directly to
  `TrophicChain`. Existing hysteresis modules in `42` (`FortyTwo.Law.Enforcement.{Lockin, Trust}`)
  sit above `Anthro` in the import graph and model discounted belief-updating payoffs, while
  `Anthro.Regimes.Tipping` models finite discrete threshold counts on `ℕ`; neither is duplicated
  here.
* `GlacialForcing.lean` couples directly to `DryingFeedback`.
* `AfricaContrast.lean` imports `Unification.Anthro.ErrorManagement` (`emtThreshold`, `actCost`,
  `noActCost`, `emt_act_optimal_iff`, `emt_act_strict_optimal_iff`) from `whole` and couples to
  `TrophicChain`.

Scope and ontology: **persons act; species are populations in equations, not agents.** In
`TrophicChain`, vegetation, herbivores, and predators are population densities governed by
coupled differential equations. In `AfricaContrast`, human hunters (persons) make engagement
decisions governed by asymmetric encounter costs, while predator wariness is a population-level
parameter in those equations.

## The thesis (THESIS)

> **THESIS:** Large predators anchored inland ecosystems, and social/ecological complexity
> evolved on the coasts. Once persons could hold the interior, the sequence ran:
> 1. apex predators were removed first;
> 2. megaherbivores followed;
> 3. fuel accumulated and fire increased (the under-grazing/charcoal stage seen in Gill et al. 2009 and Rule et al. 2012);
> 4. small-animal release followed (`THESIS`; no formal theorem here);
> 5. vegetation loss crossed drying feedbacks and amplified the last glacial.
> On this view the Anthropocene began at least 100,000 years ago.

This document separates what is proved inside four explicit mathematical models (`PROVED` /
`DEFINITION` / `ILLUSTRATION`) from the empirical hypothesis (`THESIS`), states the strongest
empirical objections alongside allied evidence, and specifies the sediment-core test that
discriminates the two trophic removal sequences.

---

## Stages of the thesis, strongest objections, and allied literature

All DOIs below were verified against Crossref (`api.crossref.org`) on 9 Dec 2026.

### Under-grazing and fire as a stage of the thesis

At Appleman Lake (Indiana), *Sporormiella* dung-fungus spores declined before novel
broadleaf–conifer plant assemblages and a sharp charcoal rise, indicating biomass and fuel
accumulation after megaherbivore loss (Gill et al. 2009). At Lynch's Crater (northeastern
Australia), *Sporormiella* collapse around 41 ka was followed by sclerophyll expansion and
elevated charcoal, again pointing to released vegetation and increased fire (Rule et al. 2012).
In the formal chain, `TrophicChain.seq_pred_first` proves that even when predators are removed
first (`intact → predRemoved → bothRemoved`), the subsequent megaherbivore removal still yields a
strict vegetation and fuel rebound (`V 1 < V 2`). The Gill/Rule fire signature therefore matches
the third stage (the `V 1 < V 2` limb of `seq_pred_first`, or `V 0 < V 1` where megaherbivores
declined first under `seq_mega_first`), while `remove_both_lowers_veg_iff` compares only the final
equilibrium `V 2` to intact `V 0`. Small-animal release after that fire stage remains `THESIS`
(no formal theorem here).

### Strongest objections to the THESIS

1. **The Last Glacial Maximum (LGM) is comparable in magnitude to earlier glacials (MIS 12 and
   MIS 16) that predate modern human global dispersal.**
   In the LR04 global benthic $\delta^{18}\text{O}$ stack (Lisiecki & Raymo 2005), MIS 12
   (~430 ka) and MIS 16 (~630 ka) reach ice-volume maxima comparable to or exceeding the LGM
   (MIS 2). Likewise, the 800 ka EPICA Dome C Antarctic ice core (EPICA Community Members 2004)
   and its mineral-dust record (Lambert et al. 2008) show glacial cooling and high dust fluxes
   during MIS 12 and MIS 16 broadly comparable to MIS 2. Any Late Pleistocene human land-cover
   effect therefore cannot be the primary cause of glacial cycles; at most it can modulate or
   amplify an existing glacial stage (`GlacialForcing.land_share_lt_one`).

2. **Orbital pacing drives the timing of glacial–interglacial cycles.**
   Spectral analysis of marine records established that variations in Earth's eccentricity,
   obliquity, and precession pace the Pleistocene ice ages (Hays, Imbrie & Shackleton 1976).
   Global-mean LGM radiative forcing relative to pre-industrial is dominated by greenhouse gases
   ($\approx -2.8\text{ W m}^{-2}$) and continental ice sheets/albedo
   ($\approx -3.2\text{ W m}^{-2}$), with vegetation ($\approx -1.1\text{ W m}^{-2}$) and
   mineral dust ($\approx -0.1$ to $-1.9\text{ W m}^{-2}$ depending on direct vs. indirect
   aerosol treatment) forming the smaller human-accessible land-cover share out of a total
   forcing of roughly $-6.5$ to $-9.5\text{ W m}^{-2}$ (Köhler et al. 2010).

3. **Africa is a partial contrast, not zero extinction.**
   While Africa retained far more of its large-carnivore and megaherbivore guilds than the
   Americas or Australia — consistent with long co-evolution between human hunters and African
   fauna (Koch & Barnosky 2006) — continental Africa still lost at least two dozen large mammal
   species across the Late Pleistocene and Holocene, concentrated among specialized grazers
   (Faith 2014). The co-adaptation mechanism in `AfricaContrast` accounts for higher predator
   persistence under gradual co-evolution, not for total immunity of all African guilds.

### Allied literature

* **Australian monsoon and vegetation–moisture feedback:** Miller et al. (2005, *Science*;
  2005, *Geology*) combined eggshell isotopic records with climate-model experiments to argue
  that human-driven vegetation change after ~50 ka reduced interior moisture recycling and
  weakened the Australian summer monsoon.
* **Megafaunal extinction and greenhouse-gas feedback:** Smith, Elliott & Lyons (2010) estimated
  that Late Pleistocene megaherbivore extinction sharply reduced ruminant/herbivore methane
  emissions, contributing to abrupt Younger Dryas cooling.
* **Pleistocene Anthropocene and deep human niche construction:** Braje & Erlandson (2013a,
  2013b) argued for a Late Pleistocene–Holocene–Anthropocene continuum of human-accelerated
  extinctions and landscape modification; Boivin et al. (2016) synthesized global archaeological
  and paleoecological evidence of long-term human niche construction reshaping species
  distributions and ecosystems; Ruddiman (2003) proposed an early anthropogenic greenhouse
  signal thousands of years before industrialization.
* **Trophic cascades and biogeophysical bistability:** Hairston, Smith & Slobodkin (1960) and
  Estes et al. (2011) formulated top-down trophic control and trophic downgrading; Charney,
  Stone & Quirk (1975), Charney (1975), Brovkin et al. (1998), and Scheffer et al. (2001)
  established vegetation–albedo/moisture positive feedback, alternative stable states, and
  hysteresis in arid/semi-arid interiors.

### Verified references (Crossref DOIs checked 9 Dec 2026)

* Boivin, N. L., Zeder, M. A., Fuller, D. Q., Crowther, A., Larson, G., Erlandson, J. M.,
  Denham, T., & Petraglia, M. D. (2016). Ecological consequences of human niche construction:
  Examining long-term anthropogenic shaping of global species distributions. *Proceedings of the
  National Academy of Sciences* 113(23):6388–6396. doi `10.1073/pnas.1525200113`.
* Braje, T. J., & Erlandson, J. M. (2013a). Human acceleration of animal and plant extinctions:
  A Late Pleistocene, Holocene, and Anthropocene continuum. *Anthropocene* 4:14–23. doi
  `10.1016/j.ancene.2013.08.003`.
* Braje, T. J., & Erlandson, J. M. (2013b). Looking forward, looking back: Humans, anthropogenic
  change, and the Anthropocene. *Anthropocene* 4:116–121. doi `10.1016/j.ancene.2014.05.002`.
* Brovkin, V., Claussen, M., Petoukhov, V., & Ganopolski, A. (1998). On the stability of the
  atmosphere-vegetation system in the Sahara/Sahel region. *Journal of Geophysical Research:
  Atmospheres* 103(D24):31613–31624. doi `10.1029/1998jd200006`.
* Charney, J. G. (1975). Dynamics of deserts and drought in the Sahel. *Quarterly Journal of the
  Royal Meteorological Society* 101(428):193–202. doi `10.1002/qj.49710142802`.
* Charney, J. G., Stone, P. H., & Quirk, W. J. (1975). Drought in the Sahara: A biogeophysical
  feedback mechanism. *Science* 187(4175):434–435. doi `10.1126/science.187.4175.434`.
* EPICA Community Members (2004). Eight glacial cycles from an Antarctic ice core. *Nature*
  429(6992):623–628. doi `10.1038/nature02599`.
* Estes, J. A., Terborgh, J., Brashares, J. S., Power, M. E., et al. (2011). Trophic downgrading
  of planet Earth. *Science* 333(6040):301–306. doi `10.1126/science.1205106`.
* Faith, J. T. (2014). Late Pleistocene and Holocene mammal extinctions on continental Africa.
  *Earth-Science Reviews* 128:105–121. doi `10.1016/j.earscirev.2013.10.009`.
* Gill, J. L., Williams, J. W., Jackson, S. T., Lininger, K. B., & Robinson, G. S. (2009).
  Pleistocene megafaunal collapse, novel plant communities, and enhanced fire regimes in North
  America. *Science* 326(5956):1100–1103. doi `10.1126/science.1179504`.
* Hairston, N. G., Smith, F. E., & Slobodkin, L. B. (1960). Community structure, population
  control, and competition. *The American Naturalist* 94(879):421–425. doi `10.1086/282146`.
* Hays, J. D., Imbrie, J., & Shackleton, N. J. (1976). Variations in the Earth's orbit:
  Pacemaker of the ice ages. *Science* 194(4270):1121–1132. doi
  `10.1126/science.194.4270.1121`.
* Koch, P. L., & Barnosky, A. D. (2006). Late Quaternary extinctions: State of the debate.
  *Annual Review of Ecology, Evolution, and Systematics* 37(1):215–250. doi
  `10.1146/annurev.ecolsys.34.011802.132415`.
* Köhler, P., Bintanja, R., Fischer, H., Joos, F., Knutti, R., Lohmann, G., & Masson-Delmotte,
  V. (2010). What caused Earth's temperature variations during the last 800,000 years? Data-based
  evidence on radiative forcing and constraints on climate sensitivity. *Quaternary Science
  Reviews* 29(1–2):129–145. doi `10.1016/j.quascirev.2009.09.026`.
* Lambert, F., Delmonte, B., Petit, J. R., Bigler, M., et al. (2008). Dust-climate couplings
  over the past 800,000 years from the EPICA Dome C ice core. *Nature* 452(7187):616–619. doi
  `10.1038/nature06763`.
* Lisiecki, L. E., & Raymo, M. E. (2005). A Pliocene-Pleistocene stack of 57 globally
  distributed benthic $\delta^{18}\text{O}$ records. *Paleoceanography* 20(1):PA1003. doi
  `10.1029/2004pa001071`.
* Miller, G. H., Fogel, M. L., Magee, J. W., Gagan, M. K., Clarke, S. J., & Johnson, B. J.
  (2005). Ecosystem collapse in Pleistocene Australia and a human role in megafaunal extinction.
  *Science* 309(5732):287–290. doi `10.1126/science.1111288`.
* Miller, G. H., Mangan, J., Pollard, D., Thompson, S., Felzer, B., & Magee, J. (2005).
  Sensitivity of the Australian monsoon to insolation and vegetation: Implications for human
  impact on continental moisture balance. *Geology* 33(1):65–68. doi `10.1130/g21033.1`.
* Ruddiman, W. F. (2003). The anthropogenic greenhouse era began thousands of years ago.
  *Climatic Change* 61(3):261–293. doi `10.1023/b:clim.0000004577.17928.fa`.
* Rule, S., Brook, B. W., Haberle, S. G., Turney, C. S. M., Kershaw, A. P., & Johnson, C. N.
  (2012). The aftermath of megafaunal extinction: Ecosystem transformation in Pleistocene
  Australia. *Science* 335(6075):1483–1486. doi `10.1126/science.1214261`.
* Scheffer, M., Carpenter, S., Foley, J. A., Folke, C., & Walker, B. (2001). Catastrophic shifts
  in ecosystems. *Nature* 413(6856):591–596. doi `10.1038/35098000`.
* Smith, F. A., Elliott, S. M., & Lyons, S. K. (2010). Methane emissions from extinct
  megafauna. *Nature Geoscience* 3(6):374–375. doi `10.1038/ngeo877`.

---

## Sediment-core test discriminating the two timing sequences

`TrophicChain.seq_pred_first` and `TrophicChain.seq_mega_first` (and their coupled drying
counterpart `DryingFeedback.removal_order_decides_basin`) yield opposing stratigraphic signatures
in high-resolution lake/mire sediment cores combining three proxies:

1. **Dung-fungus spores (*Sporormiella*):** proxy for total large-herbivore biomass (especially
   megaherbivores).
2. **Macroscopic / microscopic charcoal:** proxy for biomass burning and accumulated fine/woody
   fuel load.
3. **Pollen index of grazing-tolerant taxa** (ratio of grazing-tolerant herbaceous/unpalatable
   taxa to palatable woody/broadleaf browse): proxy for grazing intensity and canopy cover `V`.

| Sequence | Stratigraphic order predicted |
|---|---|
| **Predators first, then megaherbivores (`seq_pred_first`)** | First, grazing-tolerant pollen index rises and palatable/woody cover falls (`V 1 < V 0`, with steady or rising *Sporormiella* as `H_m` expands) while fuel/charcoal stays low or drops; only afterward does *Sporormiella* collapse, followed by a vegetation/charcoal rebound (`V 1 < V 2`, the under-grazing and fire stage recorded by Gill et al. 2009 and Rule et al. 2012) — or persistent arid-taxa dominance if the dip crossed the drying threshold `V*(f)`. |
| **Megaherbivores first, then predators (`seq_mega_first`)** | First, *Sporormiella* declines sharply; immediately after, palatable/woody cover rises, the grazing-tolerant pollen index drops (`V 0 < V 1`), and charcoal spikes from accumulated un-grazed fuel (also compatible with the *Sporormiella*-decline-to-charcoal transition in Gill et al. 2009 and Rule et al. 2012 if predator loss did not precede megaherbivore loss). Only later (if predators also decline) does cover pull back (`V 2 < V 1`). |

---

## 1. Three-level trophic chain (`TrophicChain.lean`)

Four coupled population compartments: logistic vegetation `V` (`Unification.StateFormation.Yield.LogisticReservoir`),
self-limited mid-sized herbivores `H_m` (`c_m > 0`), size-escaped megaherbivores `H_M`, and apex
predators `P` preying on `H_m`.

NAMED PREMISES (model structure): (a) mass-action Lotka–Volterra grazing and predation (linear
functional response, no Holling saturation); (b) adult megaherbivores `H_M` escape predation by
`P` and are governed by independent logistic capacity `K_M`; (c) mid-sized herbivores have
positive non-food self-limitation `c_m > 0`. (Unproved stratigraphic reading, not a theorem
hypothesis: reading `vegTrajectory` as a sediment-core time series assumes each removal step
relaxes to its interior equilibrium before the next step.)

| Declaration | Statement in words | Label | Source |
|---|---|---|---|
| `Params`, `Regime`, `grazingRate`, `dVdt`, `dHmdt`, `dHMdt`, `dPdt`, `denom`, `HmWithPred`, `eqHM`, `VWithPred`, `PWithPred`, `VNoPred`, `HmNoPred`, `eqV`, `eqHm`, `eqP`, `Viable`, `predFirstSeq`, `megaFirstSeq`, `vegTrajectory` | Model parameters, four presence/absence regimes, drift equations, closed-form equilibria, viability predicate, and three-step removal sequences | DEFINITION | Coupled Lotka–Volterra with `Yield.LogisticReservoir` |
| `denom_pos`, `HmWithPred_pos`, `VNoPred_eq_eqReservoir`, `Hm_release_identity`, `V_cascade_drop_identity`, `V_mega_gain_with_pred`, `V_mega_gain_without_pred`, `active_pos` | Denominator `D = (r_V/K_V)·c_m + e_m·g_m² > 0`; exact equilibrium differences across regimes; positivity of all active compartments under `Viable` | PROVED | — |
| `eq_is_zero_drift`, `intact_eq_unique`, `predRemoved_eq_unique` | Every regime's closed-form state is a zero of all four drift equations; the intact and predator-removed positive equilibria are unique (via `Yield.netDrift_eq_zero_iff`) | PROVED | Uses `whole` (`Yield`) |
| `remove_pred_trophic_cascade` | Under `Viable`, removing `P` from `intact` strictly raises `H_m`, strictly raises total grazing, and strictly lowers `V` (via `Yield.eqReservoir_strictAnti`) | PROVED | cf. Hairston, Smith & Slobodkin 1960; Estes et al. 2011 |
| `remove_pred_without_mega_cascade` | Under `Viable`, removing `P` when `H_M` is already absent strictly raises `H_m` and strictly lowers `V` | PROVED | cf. Hairston, Smith & Slobodkin 1960; Estes et al. 2011 |
| `remove_mega_with_pred_raises_veg`, `remove_mega_without_pred_raises_veg` | Removing `H_M` strictly raises `V` whether `P` is present (with `H_m` pinned) or already gone (with `H_m` also rising into vacated forage) | PROVED | Under-grazing release |
| `remove_mega_gain_smaller_without_pred` | Removing `H_M` raises `V` by strictly less when `P` is already absent than when `P` is present | PROVED | — |
| `remove_both_veg_diff`, `remove_both_lowers_veg_iff`, `remove_both_raises_veg_iff`, `remove_both_equal_veg_iff` | Exact net shift `V_both - V_intact = (c_m·g_M·K_M - g_m·a·P_intact) / D`; removing both lowers `V` iff `c_m·g_M·K_M < g_m·a·P_intact` and raises `V` iff the reverse holds | PROVED | Exact sign condition |
| `seq_pred_first` | Under `Viable`, predators first then megaherbivores (`intact → predRemoved → bothRemoved`) yields a strict `V` dip followed by a strict `V` rise (`V 1 < V 0 ∧ V 1 < V 2`), ending below intact iff `c_m·g_M·K_M < g_m·a·P_intact` | PROVED | Timing prediction A |
| `seq_mega_first` | Under `Viable` and `StrictMono fuel`, megaherbivores first then predators (`intact → megaRemoved → bothRemoved`) yields an immediate strict `V` rise (`V 0 < V 1`, raising `fuel`) followed by a drop (`V 2 < V 1`), ending above intact iff `g_m·a·P_intact < c_m·g_M·K_M` | PROVED | Timing prediction B |
| `linear_chain_same_endpoint_opposite_midpoint` | Shared final `V 2` is `DEFINITION` (`rfl`, both sequences end at `bothRemoved`); under `Viable`, the two midpoints sit strictly on opposite sides of `V_intact` (`PROVED`) | PROVED | Midpoint separation (`V 2` equality is `DEFINITION`) |

---

## 2. Drying feedback threshold and hysteresis (`DryingFeedback.lean`)

Threshold-linear moisture-recycling map `step p f V = f + β·min(1, max(0, (V - v₀)/(v₁ - v₀)))`
with `v₀ < v₁`, `β > 0`, and strong positive feedback `StrongFeedback : v₁ - v₀ < β` (ramp
slope `m = β/(v₁ - v₀) > 1`).

NAMED PREMISES: (a) moisture recycling is a deterministic piecewise-linear saturated ramp of
scalar cover `V`; (b) external forcing `f` enters additively and is piecewise constant between
regime shifts; (c) discrete-time iterates `step^[n]` (and continuous drift `step f V - V`) have
no spatial heterogeneity or multi-year climate variability.

| Declaration | Statement in words | Label | Source |
|---|---|---|---|
| `RecyclingParams`, `StrongFeedback`, `slope`, `recycle`, `step`, `drift`, `fDown`, `fUp`, `vDry`, `vWet`, `vCrit`, `regimeForcing` | Ramp recycling parameters, update map, continuous drift, tipping thresholds `fDown = v₁ - β` and `fUp = v₀`, equilibria, critical cover `V*(f)`, and grazing-coupled forcing | DEFINITION | Stylized Charney 1975 / Brovkin et al. 1998 / Scheffer et al. 2001 |
| `strongFeedback_iff_one_lt_slope`, `recycle_of_le`, `recycle_of_ge`, `recycle_of_mem`, `recycle_bounds`, `step_mono`, `fDown_lt_fUp_iff`, `vDry_fixed`, `vWet_fixed` | Piecewise formulas, monotonicity, positive hysteresis band iff `StrongFeedback`, dry/wet fixed points | PROVED | — |
| `dry_plateau_unique_stable`, `wet_plateau_unique_stable` | On `[a, v₀]` (when `f ≤ v₀`) and `[v₁, b]` (when `fDown ≤ f`), `V_dry = f` and `V_wet = f + β` are unique locally stable equilibria of `drift` | PROVED | Reuses `Anthro.Appetite.SetPoint.{exists_unique_eq, stable_sign}` |
| `vCrit_mem`, `vCrit_fixed`, `step_sub_vCrit_on_ramp`, `drift_sign_around_vCrit` | For `f ∈ (fDown, fUp)`, `V*(f) ∈ (v₀, v₁)` is an unstable fixed point; drift is strictly negative on `(f, V*(f))` and strictly positive on `(V*(f), f + β)` | PROVED | — |
| `below_crit_collapse`, `above_crit_recovery` | Below `V*(f)` every trajectory collapses in finitely many steps to the self-sustaining dry state `V_dry(f) = f`; above `V*(f)` every trajectory recovers to `V_wet(f) = f + β` | PROVED | Basin separation |
| `shock_collapses_all`, `push_recovers_all` | Below `fDown` every state collapses to `V_dry(f_shock)`; above `fUp` every state recovers to `V_wet(f_push)` | PROVED | — |
| `hysteresis_no_recovery` | Starting at `f₀ ∈ (fDown, fUp)` where `V_wet(f₀)` is a fixed point, a temporary drop `f_shock < fDown` followed by restoring `f₀` leaves cover permanently trapped at `V_dry(f₀) = V_wet(f₀) - β < V_wet(f₀)` | PROVED | cf. Scheffer et al. 2001; Brovkin et al. 1998 |
| `hysteresis_loop_recovery` | From `V_dry(f₀)` with `fDown < f₀`, pushing forcing above `fUp` for finitely many steps and returning to `f₀` suffices to restore and retain `V_wet(f₀)` | PROVED | cf. Scheffer et al. 2001; Brovkin et al. 1998 |
| `no_bistability_of_weak_feedback` | Converse: when `β < v₁ - v₀` (slope `< 1`), `step p f` has at most one fixed point (no hysteresis) | PROVED | — |
| `removal_order_decides_basin` | Coupled to `TrophicChain`, when `α > 0`, `StrongFeedback` holds, `f_intact > fDown`, `f_both ∈ (fDown, fUp)`, and `f_predRemoved < fDown`, removing `P` first traps the final state at `V_dry(f_both)`, whereas removing `H_M` first keeps it at `V_wet(f_both)` | PROVED | Order-dependent attractor |
| Late Pleistocene overgrazing crossed an inland moisture-recycling threshold and locked continental interiors into drying | — | THESIS | Miller et al. 2005 (regional analogue) |

---

## 3. Glacial radiative forcing: amplification, not causation (`GlacialForcing.lean`)

Additive budget `F = F_orbital + F_ghg + F_ice + F_land`.

NAMED PREMISES: (a) radiative forcing components combine linearly (`ForcingBudget.total`);
(b) equilibrium temperature response is linear in forcing (`ΔT = λ_c · ΔF`) in
`temp_share_eq_forcing_share`; (c) human land-cover activity acts directly on `F_land` (with
optional bounded secondary feedback `α` on `F_nonLand`).

| Declaration | Statement in words | Label | Source |
|---|---|---|---|
| `ForcingBudget`, `ForcingBudget.total`, `ForcingBudget.nonLand`, `ForcingBudget.total_eq_nonLand_add_land` | Additive four-term glacial forcing budget and land/non-land split | DEFINITION | — |
| `delta_totalForcing` | Exact additive decomposition of `b₂.total - b₁.total` | ILLUSTRATION | Algebra |
| `land_only_change_eq`, `human_contribution_le_land_change` | Holding orbital, GHG, and ice terms fixed, `ΔF_total = ΔF_land` and `|ΔF_total| ≤ |ΔF_land|` | PROVED | Direct bound |
| `amplified_land_bound` | With secondary non-land response bounded by `|ΔF_nonLand| ≤ α·|ΔF_land|`, `|ΔF_total| ≤ (1 + α)·|ΔF_land|` | PROVED | Amplified bound |
| `land_share_lt_one` | When `F_land ≤ 0` and `F_orbital + F_ghg + F_ice < 0`, `0 ≤ F_land / F_total < 1` (land cover is strictly a partial share, not 100% of glacial cooling) | PROVED | — |
| `temp_share_eq_forcing_share` | Under linear climate sensitivity `λ_c > 0`, the land-cover share of temperature change equals its forcing share | PROVED | — |
| `drying_transition_forcing_drop` | If `F_land` is reduced by `s · (V_wet - V_dry)` with `s > 0`, unpacking `V_wet - V_dry = β` gives a total forcing shift of `-s·β` (magnitude `s·β`) | ILLUSTRATION | Coupled to `DryingFeedback` |
| `lgm_kohler_split_witness` | Representative LGM split `(0, -2.8, -3.2, -1.3) W m⁻²` (total `-7.3 W m⁻²`) has land + dust share strictly below `1/4` | ILLUSTRATION | Köhler et al. 2010 |
| Pleistocene human land-cover drying meaningfully amplified the LGM | — | THESIS | — |

---

## 4. Co-adaptation versus sudden arrival: the Africa contrast (`AfricaContrast.lean`)

Human hunters (persons) decide whether to engage apex predators under
`Unification.Anthro.ErrorManagement` (`emt_act_optimal_iff`): engagement pays iff
`p = h / (h + B) ≥ c / (c + B) ↔ c ≤ h`, where `h(t)` is hunting capability in benefit-weighted
odds and `c(t)` is effective human-encounter cost (a predator-population wariness parameter).

NAMED PREMISES: (a) human takeover of apex predators occurs iff hunting engagement meets the
error-management threshold `c ≤ h`; (b) capability and wariness relax geometrically at constant
rates `β, α ∈ (0, 1]` toward fixed asymptotes satisfying `h₀ < c_naive < h_cap < c_max`;
(c) sustained hunting adds constant per-capita predator mortality `m_H` in `TrophicChain`.

| Declaration | Statement in words | Label | Source |
|---|---|---|---|
| `CoEvoParams`, `successProb`, `coadaptCap`, `coadaptCost`, `arrivalCap`, `TakeoverOptimal`, `TakeoverStrict`, `withHumanHunting` | Co-evolution and sudden-arrival trajectories, engagement-optimality predicates, and hunting-augmented `TrophicChain` parameters | DEFINITION | Uses `whole` (`ErrorManagement`) |
| `takeover_iff_cost_le_cap`, `takeoverStrict_iff_cost_lt_cap` | Via `emt_act_optimal_iff` / `emt_act_strict_optimal_iff`, engagement is optimal iff `c ≤ h` (strictly iff `c < h`) | PROVED | Uses `whole` (`ErrorManagement`) |
| `coadaptation_never_crosses` | Under `h₀ < c_naive < h_cap < c_max` and `0 < β ≤ α ≤ 1`, for every `t : ℕ`, `h(t) < c(t)`, `p(t) < emtThreshold (c t) B`, and takeover is never optimal | PROVED | Co-evolutionary persistence |
| `sudden_arrival_crosses` | Restatement of `h_mature_above_naive` (`c_naive < h_cap`) at `t = 0` (`coadaptCost 0 = c_naive`, `arrivalCap 0 = h_cap`) through `emt_act_strict_optimal_iff` | ILLUSTRATION | Naive-fauna vulnerability |
| `fast_capability_can_cross` | Numeric witness showing that when `α < β`, valid `CoEvoParams` can cross the takeover threshold at `t = 1` | ILLUSTRATION | — |
| `hunting_mortality_extirpates_predator` | Adding hunting mortality `m_H > 0` lowers intact `P*` linearly by `slope_P · m_H`; for `m_H ≥ P_intact / slope_P`, `Viable` fails | PROVED | Coupled to `TrophicChain` |
| Africa kept its apex predators because of long co-evolution, whereas other continents lost theirs upon the sudden arrival of a capable human hunting package | — | THESIS | Koch & Barnosky 2006; counter-evidence in Faith 2014 |

---

## Where this runs counter to the program's ontology

1. **Low-dimensional population aggregates and linear interaction terms.** `TrophicChain`
   collapses entire continental food webs — dozens of predator, browser, grazer, and plant
   functional guilds across heterogeneous soils and climates — into four scalar densities
   `(V, H_m, H_M, P)` with mass-action (Type I) interaction rates and instantaneous
   relaxation to equilibrium. Real food webs exhibit saturating functional responses, omnivory,
   switching, spatial refugia, and transient dynamics that can damp or reverse three-level
   cascades (Estes et al. 2011).
2. **Clocked discrete rounds and a scalar threshold in drying and co-adaptation.** Both
   `DryingFeedback` (iterated map `step^[n]`) and `AfricaContrast` (geometric discrete steps
   `t : ℕ` with fixed rates `α, β`) advance on a uniform global clock and reduce spatially
   extended biogeophysical and behavioural processes to single scalar thresholds (`V*(f)` and
   `c(t)`). Real continental drying propagates across heterogeneous catchments and monsoon
   margins with natural multi-decadal and orbital variability; real predator avoidance and human
   hunting techniques vary locally across landscapes and generations.
3. **Species populations versus acting persons.** In `AfricaContrast`, the engagement decision
   is formally attributed to a single representative hunter with fixed benefit `B` and scalar
   success probability `p(h)`, omitting collective hunting coordination, cultural transmission,
   seasonal mobility, and territorial institutions. Meanwhile, treating predator wariness as a
   scalar parameter `c(t)` respects the rule that species are not decision-making agents, at
   the cost of abstracting away individual animal learning and demographic structure.
4. **Additive radiative-forcing accounting.** `GlacialForcing` treats the four climate terms as
   separable additive quantities (`F = F_orbital + F_ghg + F_ice + F_land`). In the coupled
   Earth system, orbital insolation, ice-sheet albedo, carbon-cycle GHGs, vegetation, and dust
   interact nonlinearly (Köhler et al. 2010), so an additive split is a first-order diagnostic
   bookkeeping device rather than a causal decomposition of coupled ocean–atmosphere dynamics.

**What the models get right:** Despite those compressions, the four modules isolate sharp,
falsifiable structural conditions that survive qualitative scrutiny: the exact sign boundary
(`c_m · g_M · K_M ≷ g_m · a · P_intact`) between overgrazing cascade and under-grazing fuel
release; the distinct stratigraphic signatures of predator-first versus megaherbivore-first
removal; why positive moisture recycling creates a fold threshold where restoring forcing fails
to restore cover; why land-cover change can only amplify rather than single-handedly cause a
glacial cycle; and why gradual co-evolution and sudden arrival of the same capability package
produce opposite threshold crossings.
