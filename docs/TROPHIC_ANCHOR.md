# Apex predators as anchors of inland ecosystems: trophic webs, landscape of fear, drying hysteresis, glacial amplification, and co-adaptation

Lean library: [`lean/Anthro/Ecology/TrophicAnchor/`](../lean/Anthro/Ecology/TrophicAnchor/), aggregator
[`lean/Anthro/Ecology/TrophicAnchor.lean`](../lean/Anthro/Ecology/TrophicAnchor.lean).
Namespaces `Anthro.Ecology.TrophicAnchor.{TrophicChain, DryingFeedback, GlacialForcing, AfricaContrast, FoodWebIndeterminacy, LandscapeOfFear}`.
Build with `cd lean && nice -n 10 lake build Anthro.Ecology.TrophicAnchor`.

Every module ends with an axiom audit confirming that every declaration depends solely on
`propext`, `Classical.choice`, and `Quot.sound` (zero `sorry`, `admit`, `native_decide`, or
custom axioms), and every module is listed in `exportedModules` in `lean/FortyTwoAudit.lean`.

## Spine and reuse

* `TrophicChain.lean` imports `Unification.StateFormation.Yield` from the upstream `whole`
  library (`nine-fourths`), expressing vegetation regeneration and grazing drawdown directly as
  `LogisticReservoir.netDrift`, `eqReservoir`, `netDrift_eq_zero_iff`, `eqReservoir_pos_iff`,
  and `eqReservoir_strictAnti`. It serves as the flat four-compartment special case of the
  general web and spatial models.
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
* `FoodWebIndeterminacy.lean` couples to `TrophicChain` and generalises its four-species Jacobian
  to arbitrary `n`-species community matrices, exact simple-path sums, and Yodzis (1988)
  indeterminacy across lumped guilds.
* `LandscapeOfFear.lean` imports `Anthro.Foraging.IdealFree` (`inputMatching`,
  `inputMatching_sum`), `Anthro.PoliticalEconomy.ChannelSaturation` (`overflowRate`,
  `overflowRate_eq_zero_of_le`, `overflowRate_eq_sub`, anchored on `Unification.Landauer` in
  `whole`), and `DryingFeedback`, expressing predator removal as spatial channel concentration
  at constant total herbivore density.

Scope and ontology: **persons act; species are populations in equations, not agents.** In
`TrophicChain`, `FoodWebIndeterminacy`, and `LandscapeOfFear`, vegetation, herbivores, and
predators are population densities governed by coupled equations and spatial allocations. In
`AfricaContrast`, human hunters (persons) make engagement decisions governed by asymmetric
encounter costs, while predator wariness is a population-level parameter in those equations.

## The thesis (THESIS)

> **THESIS:** Large apex predators anchored the spatial and trophic coherence of inland
> ecosystems, while human social and ecological complexity evolved on the coasts. Once persons
> could hold the interior, the sequence ran in five stages:
> 1. **Scary predators go first** (driven by child safety and costly signalling);
> 2. **Megaherbivores follow** (big-game hunting is partly display);
> 3. **Fuel accumulates and fire rises** (the under-grazing and charcoal stage recorded by Gill et
>    al. 2009 and Rule et al. 2012);
> 4. **Small-animal release follows** (`THESIS`; no formal theorem here);
> 5. **Drying follows**, crossing moisture-recycling thresholds and amplifying the last
>    glacial.[^lgm]
>
> On this view the Anthropocene began at least 100,000 years ago.

[^lgm]: **LGM severity compared to earlier glacials:** In the LR04 global benthic
$\delta^{18}\text{O}$ stack (Lisiecki & Raymo 2005), MIS 12 (~430 ka) and MIS 16 (~630 ka) reach
ice-volume maxima comparable to or exceeding the LGM (MIS 2), and the 800 ka EPICA Dome C
Antarctic ice core (EPICA Community Members 2004) and its mineral-dust record (Lambert et al.
2008) likewise show glacial cooling and high dust fluxes during MIS 12 and MIS 16 broadly
comparable to MIS 2. Any Late Pleistocene human land-cover effect therefore modulates or amplifies
an existing glacial stage rather than causing glacial cycles on its own
(`GlacialForcing.land_share_lt_one`).

This document separates what is proved inside six explicit mathematical models (`PROVED` /
`DEFINITION` / `ILLUSTRATION`) from the empirical hypothesis (`THESIS`), frames under-grazing and
fire as Stage 3 of the sequence rather than an objection, contrasts African co-evolution against
Sahul "jump-scare" arrival, and shows where the flat four-species chain breaks down once web
structure and spatial patch dimensionality are restored.

---

## Stages of the thesis, constraints, and allied literature

All DOIs below were verified against Crossref (`api.crossref.org`) on 9 Dec 2026.

### Under-grazing and fire as Stage 3 (not an objection)

At Appleman Lake (Indiana), *Sporormiella* dung-fungus spores declined before novel
broadleaf–conifer plant assemblages and a sharp charcoal rise, indicating biomass and fuel
accumulation after megaherbivore loss (Gill et al. 2009). At Lynch's Crater (northeastern
Australia), *Sporormiella* collapse around 41 ka was followed by sclerophyll expansion and
elevated charcoal, again pointing to released vegetation and increased fire (Rule et al. 2012).

Rather than contradicting the trophic-anchor thesis, these records are **Stage 3** of the
five-stage sequence (scary predators → megaherbivores → fuel and fire → small-animal release →
drying). Even inside the flat four-species special case, `TrophicChain.seq_pred_first` proves
that removing predators first (`intact → predRemoved → bothRemoved`) still produces a strict
vegetation and fuel rebound (`V 1 < V 2`) when megaherbivores are subsequently removed; the
`V 1 < V 2` limb corresponds to the Gill/Rule fuel-and-fire stage (while `V 0 < V 1` in
`seq_mega_first` applies if megaherbivores declined before predators). Meanwhile
`remove_both_lowers_veg_iff` compares only the final endpoint `V 2` to intact `V 0`. Stage 4
(small-animal release after fuel and fire) remains `THESIS` (no formal theorem here).

### Co-evolution versus "jump scare" arrival: Africa versus Sahul

The Africa contrast is framed as long **co-evolution** versus a **"jump scare" arrival** of a
mature human hunting package:

* **Africa (co-evolution):** African megafauna and large carnivores co-evolved alongside early
  human hunters over long timescales and are wary and dangerous (Koch & Barnosky 2006). Even
  there, extinction was not zero — continental Africa still lost at least two dozen large mammal
  species across the Late Pleistocene and Holocene, concentrated among specialized grazers
  (Faith 2014) — so co-adaptation predicts higher predator persistence rather than complete
  immunity of all guilds.
* **Sahul (jump scare against naive, small-brained fauna):** When persons arrived in Sahul with
  an already-mature hunting and fire package, native fauna had zero prior exposure to human
  hunters, and Australia's marsupial predators had substantially smaller relative brain sizes
  than placental carnivores (Weisbecker & Goswami 2010). In `AfricaContrast`,
  `takeover_only_if_slow_learning` proves that the takeover threshold is crossed ONLY when the
  predator avoidance-learning rate `α` — scaling with cognitive capacity and prior exposure — is
  strictly slow relative to the arrival rate `β` of the human package (`α < β`), while
  `jump_scare_crosses_of_slow_learning` proves that rapid arrival (`β = 1`) against slow-learning
  fauna strictly crosses the takeover threshold at `t = 1`.

### Remaining empirical constraints on glacial amplification

* **Orbital pacing drives the timing of glacial–interglacial cycles.** Spectral analysis of marine
  records established that eccentricity, obliquity, and precession pace the Pleistocene ice ages
  (Hays, Imbrie & Shackleton 1976). Global-mean LGM radiative forcing relative to pre-industrial
  is dominated by greenhouse gases ($\approx -2.8\text{ W m}^{-2}$) and continental ice
  sheets/albedo ($\approx -3.2\text{ W m}^{-2}$), with vegetation ($\approx -1.1\text{ W m}^{-2}$)
  and mineral dust ($\approx -0.1$ to $-1.9\text{ W m}^{-2}$ depending on direct vs. indirect
  aerosol treatment) forming the smaller human-accessible land-cover share out of roughly $-6.5$
  to $-9.5\text{ W m}^{-2}$ (Köhler et al. 2010). See also the LGM-severity footnote above.[^lgm]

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
* **Trophic cascades, web indeterminacy, landscape of fear, and biogeophysical bistability:**
  Hairston, Smith & Slobodkin (1960) and Estes et al. (2011) formulated top-down trophic control
  and trophic downgrading; Yodzis (1988) proved press-perturbation sign indeterminacy in real
  multi-species food webs; Brown, Laundré & Gurung (1999) and Laundré, Hernández & Ripple (2010)
  formulated the ecology/landscape of fear; Charney, Stone & Quirk (1975), Charney (1975),
  Brovkin et al. (1998), and Scheffer et al. (2001) established vegetation–albedo/moisture
  positive feedback, alternative stable states, and hysteresis in arid/semi-arid interiors.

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
* Brown, J. S., Laundré, J. W., & Gurung, M. (1999). The ecology of fear: Optimal foraging,
  game theory, and trophic interactions. *Journal of Mammalogy* 80(2):385–399. doi
  `10.2307/1383287`.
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
* Laundré, J. W., Hernández, L., & Ripple, W. J. (2010). The landscape of fear: Ecological
  implications of being afraid. *The Open Ecology Journal* 3(3):1–7. doi
  `10.2174/1874213001003030001`.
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
* Weisbecker, V., & Goswami, A. (2010). Brain size, life history, and metabolism at the
  marsupial/placental dichotomy. *Proceedings of the National Academy of Sciences*
  107(37):16216–16221. doi `10.1073/pnas.0906486107`.
* Yodzis, P. (1988). The indeterminacy of ecological interactions as perceived through
  perturbation experiments. *Ecology* 69(2):508–515. doi `10.2307/1940449`.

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
| **Predators first, then megaherbivores (`seq_pred_first`)** | First (Stage 1), grazing-tolerant pollen index rises and palatable/woody cover falls (`V 1 < V 0`, with steady or rising *Sporormiella* as `H_m` expands) while fuel/charcoal stays low or drops; next (Stages 2–3), *Sporormiella* collapses, followed by a vegetation/charcoal rebound (`V 1 < V 2`, the under-grazing and fire stage recorded by Gill et al. 2009 and Rule et al. 2012) — or persistent arid-taxa dominance (Stage 5) if the earlier dip or spatial grazing concentration crossed the drying threshold `V*(f)`. |
| **Megaherbivores first, then predators (`seq_mega_first`)** | First, *Sporormiella* declines sharply; immediately after, palatable/woody cover rises, the grazing-tolerant pollen index drops (`V 0 < V 1`), and charcoal spikes from accumulated un-grazed fuel (also compatible with the *Sporormiella*-decline-to-charcoal transition in Gill et al. 2009 and Rule et al. 2012 if predator loss did not precede megaherbivore loss). Only later (if predators also decline) does cover pull back (`V 2 < V 1`). |

---

## 1. Flat special case: three-level trophic chain (`TrophicChain.lean`)

Four coupled population compartments: logistic vegetation `V` (`Unification.StateFormation.Yield.LogisticReservoir`),
self-limited mid-sized herbivores `H_m` (`c_m > 0`), size-escaped megaherbivores `H_M`, and apex
predators `P` preying on `H_m`. Section 5 (`FoodWebIndeterminacy.lean`) proves this four-species
chain is the single-path flat special case of an `n`-species food web, and Section 6
(`LandscapeOfFear.lean`) restores spatial patch structure.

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
| `remove_both_veg_diff`, `remove_both_lowers_veg_iff`, `remove_both_raises_veg_iff`, `remove_both_equal_veg_iff` | Exact net shift `V_both - V_intact = (c_m·g_M·K_M - g_m·a·P_intact) / D`; removing both lowers `V` iff `c_m·g_M·K_M < g_m·a·P_intact` and raises `V` iff the reverse holds | PROVED | Flat-chain exact sign condition |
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
| Late Pleistocene drying crossed an inland moisture-recycling threshold and locked continental interiors into aridity | — | THESIS | Miller et al. 2005 (regional analogue) |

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
| `land_only_change_eq`, `human_contribution_le_land_change` | Holding orbital, GHG, and ice terms fixed, `ΔF_total = ΔF_land` and `abs (ΔF_total) ≤ abs (ΔF_land)` | PROVED | Direct bound |
| `amplified_land_bound` | With secondary non-land response bounded by `abs (ΔF_nonLand) ≤ α · abs (ΔF_land)`, `abs (ΔF_total) ≤ (1 + α) · abs (ΔF_land)` | PROVED | Amplified bound |
| `land_share_lt_one` | When `F_land ≤ 0` and `F_orbital + F_ghg + F_ice < 0`, `0 ≤ F_land / F_total < 1` (land cover is strictly a partial share, not 100% of glacial cooling) | PROVED | — |
| `temp_share_eq_forcing_share` | Under linear climate sensitivity `λ_c > 0`, the land-cover share of temperature change equals its forcing share | PROVED | — |
| `drying_transition_forcing_drop` | If `F_land` is reduced by `s · (V_wet - V_dry)` with `s > 0`, unpacking `V_wet - V_dry = β` gives a total forcing shift of `-s·β` (magnitude `s·β`) | ILLUSTRATION | Coupled to `DryingFeedback` |
| `lgm_kohler_split_witness` | Representative LGM split `(0, -2.8, -3.2, -1.3) W m⁻²` (total `-7.3 W m⁻²`) has land + dust share strictly below `1/4` | ILLUSTRATION | Köhler et al. 2010 |
| Pleistocene human land-cover drying meaningfully amplified the LGM | — | THESIS | — |

---

## 4. Co-adaptation versus "jump scare" arrival: the Africa–Sahul contrast (`AfricaContrast.lean`)

Human hunters (persons) decide whether to engage apex predators under
`Unification.Anthro.ErrorManagement` (`emt_act_optimal_iff`): engagement pays iff
`p = h / (h + B) ≥ c / (c + B) ↔ c ≤ h`, where `h(t)` is hunting capability in benefit-weighted
odds and `c(t)` is effective human-encounter cost (a predator-population wariness parameter).

NAMED PREMISES: (a) human takeover of apex predators occurs iff hunting engagement meets the
error-management threshold `c ≤ h`; (b) capability and wariness relax geometrically at constant
rates `β, α ∈ (0, 1]` toward fixed asymptotes satisfying `h₀ < c_naive < h_cap < c_max`;
(c) predator avoidance-learning rate scales monotonically with cognitive capacity and prior
exposure as `avoidanceRate κ cap exp = min 1 (κ * cap * exp)`; (d) sustained hunting adds
constant per-capita predator mortality `m_H` in `TrophicChain`.

| Declaration | Statement in words | Label | Source |
|---|---|---|---|
| `CoEvoParams`, `successProb`, `coadaptCap`, `coadaptCost`, `arrivalCap`, `TakeoverOptimal`, `TakeoverStrict`, `avoidanceRate`, `withHumanHunting` | Co-evolution and jump-scare trajectories, engagement-optimality predicates, cognitive/exposure-scaled avoidance-learning rate, and hunting-augmented `TrophicChain` parameters | DEFINITION | Uses `whole` (`ErrorManagement`) |
| `takeover_iff_cost_le_cap`, `takeoverStrict_iff_cost_lt_cap` | Via `emt_act_optimal_iff` / `emt_act_strict_optimal_iff`, engagement is optimal iff `c ≤ h` (strictly iff `c < h`) | PROVED | Uses `whole` (`ErrorManagement`) |
| `coadaptation_never_crosses` | Under `h₀ < c_naive < h_cap < c_max` and `0 < β ≤ α ≤ 1`, for every `t : ℕ`, `h(t) < c(t)`, `p(t) < emtThreshold (c t) B`, and takeover is never optimal | PROVED | Co-evolutionary persistence |
| `sudden_arrival_crosses` | Restatement of `h_mature_above_naive` (`c_naive < h_cap`) at `t = 0` (`coadaptCost 0 = c_naive`, `arrivalCap 0 = h_cap`) through `emt_act_strict_optimal_iff` | ILLUSTRATION | Naive-fauna vulnerability |
| `fast_capability_can_cross` | Numeric witness showing that when `α < β`, valid `CoEvoParams` can cross the takeover threshold at `t = 1` | ILLUSTRATION | — |
| `avoidanceRate_mono` | `avoidanceRate κ cap exp = min 1 (κ * cap * exp)` is monotone in cognitive capacity `cap` and prior exposure `exp` on nonnegative inputs when `0 ≤ κ` | PROVED | — |
| `takeover_only_if_slow_learning` | When `q.α = avoidanceRate κ cap exp`, the takeover threshold is crossed at SOME `t : ℕ` ONLY IF `q.α < q.β` and `κ * cap * exp < q.β` (slow avoidance learning relative to human package arrival) | PROVED | Cognitive/exposure pace threshold |
| `takeover_at_one_iff`, `jump_scare_crosses_of_slow_learning` | Exact `t = 1` crossing criterion `α·(c_max - c_naive) + (1 - β)·(h_cap - h₀) < h_cap - c_naive`; under jump-scare arrival (`β = 1`), any `κ * cap * exp < (h_cap - c_naive) / (c_max - c_naive)` strictly crosses at `t = 1` | PROVED | Jump-scare arrival threshold |
| `hunting_mortality_extirpates_predator` | Adding hunting mortality `m_H > 0` lowers intact `P*` linearly by `slope_P · m_H`; for `m_H ≥ P_intact / slope_P`, `Viable` fails | PROVED | Coupled to `TrophicChain` |
| Africa kept its apex predators through long co-evolution with early humans, whereas naive Sahul fauna (including small-brained marsupial predators) fell to a jump-scare arrival | — | THESIS | Koch & Barnosky 2006; Weisbecker & Goswami 2010; partial counter-evidence in Faith 2014 |

---

## 5. General `n`-species food webs and Yodzis indeterminacy (`FoodWebIndeterminacy.lean`)

Generalises `TrophicChain` from four scalar compartments to an arbitrary `n`-species community
matrix `A : Matrix ι ι ℝ`. Under a sustained press input `δp`, the linearised equilibrium shift
satisfies `A *ᵥ δx + δp = 0`; for unit press mortality on species `j` (`A *ᵥ δx = Pi.single j 1`),
the vegetation (or any species `i`) response is `(A⁻¹) i j`.

NAMED PREMISES: (a) local equilibrium dynamics are linearised around an interior equilibrium by
an invertible `n × n` community matrix `A`; (b) four-guild lumping aggregates species interactions
by guild sum `lumpMatrix guild A g h = ∑_{u ∈ g} ∑_{v ∈ h} A u v`.

| Declaration | Statement in words | Label | Source |
|---|---|---|---|
| `simplePaths`, `pathWeight`, `compSet`, `compFeedback`, `Guild4`, `guild4Equiv`, `trophicChainJacobian`, `lumpMatrix`, `guild5`, `parallelWeb`, `mesopredatorWeb` | Duplicate-free directed web paths, path weight product, complementary subweb determinant, four-guild Jacobian of `TrophicChain`, guild-lumping map, and two five-species food webs | DEFINITION | Linearised food-web press model |
| `press_response_general`, `press_response_eq_inv` | For invertible `A` (`A.det ≠ 0`), `A *ᵥ δx + δp = 0` yields `δx = -(A⁻¹ *ᵥ δp)`, and unit mortality press `A *ᵥ δx = Pi.single j 1` yields `δx i = A⁻¹ i j` | PROVED | Press perturbation response |
| `mem_simplePaths_iff` | Exact characterisation: `p ∈ simplePaths S j i` iff `p` is duplicate-free (`Nodup`), starts at `j`, ends at `i`, and stays in `S` | PROVED | — |
| `adjugate_step`, `adjugate_submatrix_eq_sum_simplePaths`, `inv_eq_path_sum`, `press_response_path_expansion` | For every invertible `n`-species community matrix `A`, `δx i = A⁻¹ i j = (A.det)⁻¹ · ∑_{p : j → i} (-1)^(len p - 1) · pathWeight A p · compFeedback A univ p` (exact signed sum over simple directed web paths weighted by complementary subweb feedback) | PROVED | cf. Yodzis 1988 |
| `trophicChain_jacobian_press_neg` | Flat four-species special case: for any viable `TrophicChain.Params`, `J = trophicChainJacobian p` has `J.det > 0` and `(J⁻¹) .veg .pred = -(K_V·g_m)/(r_V·e_P·a·P*) < 0` (single path `pred → midHerb → veg`) | PROVED | Flat special case coupled to `TrophicChain` |
| `webs_strictly_dissipative`, `webs_same_lumped_matrix`, `yodzis_indeterminacy_same_lumping_opposite_sign` | Two strictly dissipative (stable, `x ⬝ᵥ (A *ᵥ x) < 0` for all `x ≠ 0`) five-species webs (`parallelWeb` vs `mesopredatorWeb`) agree identically on all 16 entries of the `4 × 4` lumped guild matrix, yet have strictly opposite vegetation-response signs both for apex-predator removal (`-2/21 < 0` vs `+11/105 > 0`) and for uniform predator-guild removal (`-4/21 < 0` vs `+4/105 > 0`) | PROVED | cf. Yodzis 1988 |

---

## 6. Landscape of fear as dimensional structure (`LandscapeOfFear.lean`)

Restores spatial dimensionality across `k` patches (`FearLandscape ι`) by coupling
`Anthro.Foraging.IdealFree` (input-matching spatial use), `Anthro.PoliticalEconomy.ChannelSaturation`
(`overflowRate` when load concentrates into a channel), and `DryingFeedback` (`fDown`,
`vWet_fixed`, `shock_collapses_all`).

**Connection to channel saturation:** Intact predation risk keeps herbivore foraging load
distributed across `k` spatial patches (parallel ecological channels), so every patch operates
within its local vegetation-regeneration and moisture-recycling capacity (`overflowRate = 0`).
Removing apex predators collapses that spatial dimensionality: the **exact same total herbivore
density `H`** concentrates onto the highest-quality patches (e.g. riparian corridors or prime
grasslands), driving local load past the patch's drying capacity `C = (f_base - fDown) / α_g`
into positive channel overflow (`overflowRate > 0`) and finite-time collapse to `V_dry` — even
when aggregate herbivore numbers do not rise at all.

NAMED PREMISES: (a) herbivore spatial allocation follows Ideal Free input matching on
risk-discounted patch quality `Q i / risk i` with predators present and on raw quality `Q i`
after predator removal; (b) local patch moisture forcing is `f_base - α_g · h_i` coupled to a
`DryingFeedback.RecyclingParams` map on the top patch.

| Declaration | Statement in words | Label | Source |
|---|---|---|---|
| `FearLandscape`, `fearWeight`, `fearUse`, `predatorFreeUse`, `patchForcing`, `patchDryingCapacity` | Multi-patch landscape under predation risk, Ideal Free spatial allocations with and without predators, local patch forcing, and patch drying capacity `C = (f_base - fDown) / α_g` | DEFINITION | Reuses `Anthro.Foraging.IdealFree` |
| `total_herbivore_density_constant` | Both `fearUse` and `predatorFreeUse` sum identically to `L.H` (total herbivore density held strictly constant) | PROVED | Reuses `IdealFree.inputMatching_sum` |
| `removing_predators_concentrates_top_patch` | When predation risk is maximal on `top` and strictly lower on at least one refuge patch, removing predators strictly increases top-patch herbivore density (`fearUse top < predatorFreeUse top`) at constant total density `L.H` | PROVED | cf. Brown, Laundré & Gurung 1999; Laundré, Hernández & Ripple 2010 |
| `fear_removal_crosses_local_drying_threshold` | When `fearUse top < C < predatorFreeUse top` under `StrongFeedback`, with total density `L.H` constant, predators keep the top patch at `overflowRate = 0` and on the wet fixed point `vWet`, whereas removing predators produces `overflowRate > 0` and finite-time drying collapse to `vDry` from every initial cover | PROVED | Reuses `ChannelSaturation.overflowRate` and `DryingFeedback.shock_collapses_all` |
| `exists_threshold_crossing_at_constant_density` | For any `FearLandscape` with risk peaking strictly on `top`, any `StrongFeedback` drying parameters, and any `α_g > 0`, there exists `f_base` where removing predators triggers top-patch drying collapse at constant total herbivore density `L.H` | PROVED | Constant-density spatial threshold crossing |
| `uniform_spread_vs_concentration_channels`, `exists_capacity_spread_safe_concentrated_overflows` | Across `k ≥ 2` patches, spreading total load `H` evenly (`H / k` per patch) gives zero total channel overflow when `H / k ≤ C`, whereas concentrating the same `H` onto one patch when `C < H` yields strictly positive overflow `H - C` | PROVED | Reuses `Anthro.PoliticalEconomy.ChannelSaturation` |

---

## Where this runs counter to the program's ontology

1. **The predator is an anchor of system coherence, not a scalar `P` with an attack rate `a`.**
   The flat four-compartment model (`TrophicChain`) compresses a continental ecosystem into four
   scalar densities `(V, H_m, H_M, P)` with mass-action interaction rates and a single scalar
   cascade sign condition `c_m · g_M · K_M ≷ g_m · a · P_intact`. That flat model is only a
   degenerate special case:
   * *Multi-path web indeterminacy (`FoodWebIndeterminacy`):* once the predator guild contains
     internal structure (such as an apex predator suppressing a mesopredator), the exact same
     four-species lumped interaction matrix supports strictly opposite vegetation responses
     (Yodzis 1988). The predator's role depends on the full signed path topology of the web, not
     on a single lumped rate `a`.
   * *Spatial coherence and channel saturation (`LandscapeOfFear`):* apex predators act primarily
     as a dimensional constraint on space use — spreading herbivore load across `k` patches so no
     preferred channel saturates. Removing predators collapses that spatial dimensionality and can
     push prime patches past a local drying threshold even when scalar total herbivore density `H`
     never increases. Treating a predator merely as a scalar mortality term `a · P` misses this
     non-consumptive coherence role completely.
2. **Clocked discrete rounds and scalar thresholds in drying and co-adaptation.** Both
   `DryingFeedback` (iterated map `step^[n]`) and `AfricaContrast` (geometric discrete steps
   `t : ℕ` with fixed rates `α, β`) advance on a uniform global clock and reduce spatially
   extended biogeophysical and behavioural processes to single scalar thresholds (`V*(f)` and
   `c(t)`). Real continental drying propagates across heterogeneous catchments and monsoon
   margins with natural multi-decadal and orbital variability; real predator avoidance and human
   hunting techniques vary locally across landscapes and generations.
3. **Species populations versus acting persons.** In `AfricaContrast`, the engagement decision
   is formally attributed to a single representative hunter with fixed benefit `B` and scalar
   success probability `p(h)`, omitting collective hunting coordination, cultural transmission,
   child-safety norms, costly-signalling display, seasonal mobility, and territorial institutions.
   Meanwhile, treating predator wariness as a scalar parameter `c(t)` respects the rule that
   species are not decision-making agents, at the cost of abstracting away individual animal
   learning and demographic structure.
4. **Additive radiative-forcing accounting.** `GlacialForcing` treats the four climate terms as
   separable additive quantities (`F = F_orbital + F_ghg + F_ice + F_land`). In the coupled
   Earth system, orbital insolation, ice-sheet albedo, carbon-cycle GHGs, vegetation, and dust
   interact nonlinearly (Köhler et al. 2010), so an additive split is a first-order diagnostic
   bookkeeping device rather than a causal decomposition of coupled ocean–atmosphere dynamics.

**What the models get right:** Taken together, the six modules situate the flat four-species
chain honestly as a special case while proving the sharper structural mechanisms that survive
higher dimensionality: how predator-first removal still generates the Stage-3 fuel-and-fire
rebound upon subsequent megaherbivore loss; why positive moisture recycling creates a fold
threshold where restoring forcing fails to restore cover; why land-cover change amplifies rather
than single-handedly causes a glacial cycle; why takeover requires avoidance learning (scaling
with cognitive capacity and prior exposure) to lag human package arrival; why four-guild lumping
cannot decide vegetation-response sign without the web's path structure; and why removing a
predator's landscape of fear can trip a local drying threshold by concentrating unchanged
herbivore load into preferred spatial channels.
