# Coastal network contraction and ecological stranding, in Lean 4

Lean: [`lean/Anthro/Culture/Stranding/`](../lean/Anthro/Culture/Stranding/) (aggregator
`Anthro.Culture.Stranding`, wired into `Anthro.Culture` and `FortyTwoAudit`). Four modules
(`Network`, `Equilibrium`, `Threshold`, `Refugia`) compose ecological yield and network
connectivity with the existing Tasmania cultural-evolution model
(`Anthro.Culture.Tasmania`) and cumulative ratchet (`Anthro.Culture.Ratchet`), bridged to
the upstream nested multilevel society (`Unification.Anthro.Nested` in `whole`) and the
ideal free distribution (`Anthro.Foraging.IdealFree`).

All theorems depend exclusively on `[propext, Classical.choice, Quot.sound]`; zero
`sorry`, zero `admit`, zero `native_decide`, zero custom axioms. Every declaration below
carries one label: **PROVED**, **PROVED-WEAKER**, **CONDITIONAL**, **DEFINITION**,
**ILLUSTRATION**, **NAMED PREMISE**, **THESIS**, or **BRIDGE**.

---

## THESIS (owner, 9 Dec 2026; not proved)

Before the Last Glacial Maximum, a connected coastal and maritime economy spread widely
across Island Southeast Asia, Wallacea, Sahul, and Near Oceania. Its archaeological signs
include repeated deep-water crossings and the deliberate translocation of animals between
islands. That connected network subsequently broke apart:

- sea level fell and then rose;
- the continental shelf drowned;
- large fauna and predators were removed, and inland ecologies degraded.

People stranded in a degraded interior ended up at lower economic intensity — lower
throughput, smaller interacting networks, and fewer high-skill technologies — than their
maritime ancestors had.

This historical account is **THESIS**. The Lean modules prove only the mathematical
consequences of the stated ecological-network and copying models.

---

## Guardrails (mandatory; enforced in the Lean statements)

1. **Ecology and connectivity, never cognitive capacity.** The driving variables are
   **economic intensity, effective network size, and connectivity, set by ecological
   yield**. Individual learning ability — packaged explicitly in `LearningAbility`
   (baseline copying shortfall `α₀`, difficulty slope `κ > 0`, and draw dispersion
   `β > 0`) — is **held constant** in every comparative theorem. The core guardrail
   theorem is `equilibriumSkill_falls_with_yield_constant_learningAbility`, paired with
   `equilibriumSkill_falls_with_connectivity_constant_learningAbility`,
   `stranding_contraction_constant_learningAbility`, and
   `multilevel_severing_lowers_equilibriumSkill_constant_learningAbility`.
2. **Never rank peoples.** Individuals are the sole actors; groups and regions enter only
   as finite sets (`Finset ι`), partition cells (`MultilevelSociety`), or positive real
   parameters (`yield`, `conn`, `N_eff`) in equations.
3. **Persistence and intensification where ecology allowed.** The model predicts that
   where productive ecologies or maritime corridors persisted, complexity and economic
   intensity persisted or intensified under the exact same learning ability (`Refugia`):
   - **Budj Bim eel aquaculture** in the productive volcanic wetlands of south-western
     Victoria (Gunditjmara Country);
   - **continued ocean-going seafaring and maritime exchange in Torres Strait**;
   - **anthropogenic fire-mosaic management** raising small-game foraging productivity.
4. **Terminology.** Reductions in effective network size, throughput, and skill repertoire
   are termed **contraction**; individual copying spread is termed **dispersion** or
   **variation**.

---

## Spine connections

`Anthro.Culture.Stranding` sits directly on the `nine-fourths` (`whole`) → `42` spine:

- **`Unification.Anthro.Nested`** (`whole`): `meanLayerSize_mul_upper_prod`,
  `log_card_sub_log_meanLayerSize`, `severing_upper_layer_lowers_meanLayerSize`, and
  `multilevel_severing_lowers_equilibriumSkill_constant_learningAbility` import and use
  `MultilevelSociety`, `meanLayerSize`, `scalingRatio`, `meanLayerSize_zero`,
  `meanLayerSize_pos`, `scalingRatio_ge_one`, and `prod_scalingRatio_eq_card`.
- **`Anthro.Culture.Tasmania`**: `skillDrift`, `skillDrift_eq`, `skillDrift_pos_iff_nstar`,
  `maintThreshold`, `relearnThreshold`, `criticalYield_exp_scaling`, and
  `relearnThreshold_eq_exp_mul` import and use `gumbelMean`, `gumbel_mean_eq`, `deltaZ`,
  `nstar`, and `nstar_add`.
- **`Anthro.Culture.Ratchet`**: `ratchet_contraction_constant_fidelity`,
  `ratchet_zero_reinvention_stays_lost`, and
  `two_region_ratchet_divergence_constant_fidelity` import and use `retention`, `pstar`,
  `trajA`, `repertoire_strictMono`, and `no_invention_collapse`.
- **`Anthro.Foraging.IdealFree`**: `idealFree_refuge_skill_gap_constant_learningAbility`
  imports and uses `inputMatching` and `sum_Q_pos`.

---

## Declarations and labels

### 1. Yield sets the sustainable network — `Anthro.Culture.Stranding.Network`

Model (DEFINITION): a `NetworkLaw` maps positive ecological yield `y > 0` and positive
connectivity `c > 0` to a positive effective connected population `N_eff = eval y c > 0`,
strictly increasing in `y` at fixed `c` and strictly increasing in `c` at fixed `y`. The
canonical instance is `effectivePop y c = y * c` (`multiplicativeNet`). In the
`MultilevelSociety` bridge below, Lean compares `meanLayerSize M m` (the mean unit size at
layer `m`) directly with `|s|`; no graph-severing operator is defined, and identifying a
fragmented unit's `N_eff` with `meanLayerSize M m` is a modelling step.

| Declaration | Statement in words | Label | Source |
|---|---|---|---|
| `NetworkLaw`, `effectivePop`, `multiplicativeNet` | General monotone ecological-connectivity law; multiplicative law `N_eff = y · c`; its `NetworkLaw` instance | DEFINITION | — |
| `effectivePop_pos` | `0 < y → 0 < c → 0 < effectivePop y c` | PROVED | — |
| `effectivePop_strictMono_yield` | At fixed `c > 0`, `y₁ < y₂ → effectivePop y₁ c < effectivePop y₂ c` | PROVED | — |
| `effectivePop_strictMono_conn` | At fixed `y > 0`, `c₁ < c₂ → effectivePop y c₁ < effectivePop y c₂` | PROVED | — |
| `NetworkLaw.stranding_lowers_eval` | Under any `NetworkLaw`, if `(y₁, c₁)` is no higher than `(y₂, c₂)` in either coordinate (`0 < y₁ ≤ y₂`, `0 < c₁ ≤ c₂`) and strictly lower in at least one, then `net.eval y₁ c₁ < net.eval y₂ c₂` | PROVED | — |
| `effectivePop_drop_lowers` | Specialisation of `stranding_lowers_eval` to `effectivePop y c = y * c` | PROVED | — |
| `meanLayerSize_mul_upper_prod` | In `M : MultilevelSociety s k`, `|s| = meanLayerSize M m · ∏_{l ∈ [m, k)} scalingRatio M l` | PROVED | Spine bridge to `Unification.Anthro.Nested.prod_scalingRatio_eq_card` |
| `log_card_sub_log_meanLayerSize` | `log |s| − log (meanLayerSize M m) = ∑_{l ∈ [m, k)} log (scalingRatio M l)` | PROVED | Spine bridge to `Unification.Anthro.Nested` |
| `severing_upper_layer_lowers_meanLayerSize` | If any upper layer `l ∈ [m, k)` has `1 < scalingRatio M l`, then `meanLayerSize M m < |s|` | PROVED | Spine bridge to `Unification.Anthro.Nested` |
| `ratchet_contraction_constant_fidelity` | For `0 < K`, fidelity `s ∈ (0, 1)`, innovation `μ > 0`, and `n₁ < n₂`, `K * pstar (retention s n₁) μ < K * pstar (retention s n₂) μ` | PROVED | Bridge to `Anthro.Culture.Ratchet.repertoire_strictMono` |

### 2. Equilibrium skill under constant learning ability — `Anthro.Culture.Stranding.Equilibrium`

Model (DEFINITION): copying at skill level `z` incurs shortfall `shortfallAt L z = α₀ + κ z`
(`κ > 0`, `β > 0`, packaged in `L : LearningAbility`). Expected single-generation drift is
`skillDrift L z N_eff = Tasmania.gumbelMean (-(shortfallAt L z) + β log N_eff) β`, which
equals `Tasmania.deltaZ` on `N : ℕ`. Its unique root is
`equilibriumSkill L N_eff = (β (γ + log N_eff) - α₀) / κ`.

| Declaration | Statement in words | Label | Source |
|---|---|---|---|
| `LearningAbility`, `shortfallAt`, `skillDrift`, `equilibriumSkill` | Individual learning parameters `(α₀, κ > 0, β > 0)`; linear skill shortfall; Gumbel skill drift; equilibrium skill `z*` | DEFINITION | Composes with `Anthro.Culture.Tasmania` (Henrich 2004) |
| `skillDrift_nat_eq_tasmania_deltaZ` | On `N : ℕ`, `skillDrift L z N = Tasmania.deltaZ (shortfallAt L z) L.dispersion N` (`rfl`) | DEFINITION | `Anthro.Culture.Tasmania.deltaZ` |
| `skillDrift_eq` | `skillDrift L z N_eff = -(α₀ + κ z) + β (γ + log N_eff)` | PROVED | Bridge to `Anthro.Culture.Tasmania.gumbel_mean_eq` |
| `skillDrift_eq_zero_iff` | `skillDrift L z N_eff = 0 ↔ z = equilibriumSkill L N_eff` | PROVED | — |
| `skillDrift_pos_iff`, `skillDrift_neg_iff` | Skill drifts upward iff `z < z*` and downward iff `z* < z` | PROVED | — |
| `tasmania_deltaZ_zero_iff_equilibriumSkill` | For `N : ℕ`, `Tasmania.deltaZ (shortfallAt L z) L.dispersion N = 0 ↔ z = equilibriumSkill L N` | PROVED | Bridge to `Anthro.Culture.Tasmania.deltaZ` |
| `skillDrift_pos_iff_nstar` | For `N_eff > 0`, `0 < skillDrift L z N_eff ↔ Tasmania.nstar (shortfallAt L z) L.dispersion < N_eff` | PROVED | Bridge to `Anthro.Culture.Tasmania.nstar` |
| `equilibriumSkill_strictMono` | At constant `L`, `0 < N₁ < N₂ → equilibriumSkill L N₁ < equilibriumSkill L N₂` | PROVED | — |
| `equilibriumSkill_sub_eq_log_ratio` | At constant `L`, `z*(N₂) − z*(N₁) = (β / κ) log (N₂ / N₁)`, independent of `α₀` | PROVED | — |
| **`equilibriumSkill_falls_with_yield_constant_learningAbility`** | **Guardrail theorem:** with `L : LearningAbility` held constant and fixed `c > 0`, lowering ecological yield (`0 < y₁ < y₂`) strictly lowers equilibrium skill under any `NetworkLaw` | PROVED | — |
| `equilibriumSkill_falls_with_connectivity_constant_learningAbility` | Guardrail: with `L` held constant and fixed `y > 0`, lowering connectivity (`0 < c₁ < c₂`) strictly lowers equilibrium skill | PROVED | — |
| `stranding_contraction_constant_learningAbility` | Guardrail: with `L` held constant and any `NetworkLaw`, if `(y₁, c₁)` is no higher than `(y₂, c₂)` in either coordinate (`0 < y₁ ≤ y₂`, `0 < c₁ ≤ c₂`) and strictly lower in at least one, equilibrium skill is strictly lower | PROVED | — |
| `multilevel_severing_lowers_equilibriumSkill_constant_learningAbility` | Guardrail & spine bridge: if some upper layer `l ∈ [m, k)` of `MultilevelSociety s k` has `1 < scalingRatio M l`, then at constant `L`, `equilibriumSkill L (meanLayerSize M m) < equilibriumSkill L |s|` with exact gap `(β / κ) ∑_{l ∈ [m, k)} log (scalingRatio M l)` | PROVED | Spine bridge to `Unification.Anthro.Nested` |

### 3. High-skill technology threshold and hysteresis — `Anthro.Culture.Stranding.Threshold`

Model (DEFINITION): a technology requiring skill `z_req` (such as open-ocean voyaging) is
maintained iff `z_req ≤ equilibriumSkill L N_eff` (`Maintained`). Maintenance requires
`N_eff ≥ maintThreshold L z_req = Tasmania.nstar (shortfallAt L z_req) L.dispersion`.
**NAMED PREMISE (relearning shortfall):** once a technology is lost and no living
practitioners remain to copy, re-acquiring it incurs an additional shortfall `r > 0`, so
re-acquisition requires `N_eff ≥ relearnThreshold L z_req r = Tasmania.nstar (shortfallAt L z_req + r) L.dispersion`.

| Declaration | Statement in words | Label | Source |
|---|---|---|---|
| `Maintained`, `maintThreshold`, `relearnThreshold`, `criticalYield`, `relearnYield`, `techStep` | Maintenance predicate; population and yield thresholds for maintenance and re-acquisition; one-step presence update | DEFINITION | Uses `Anthro.Culture.Tasmania.nstar` |
| `maintained_iff_maintThreshold_le` | For `N_eff > 0`, `Maintained L z_req N_eff ↔ maintThreshold L z_req ≤ N_eff` | PROVED | — |
| `maintained_iff_criticalYield_le`, `lost_iff_lt_criticalYield` | Under `effectivePop y c = y · c` (`y, c > 0`), the technology is maintained iff `criticalYield L z_req c ≤ y` and lost iff `y < criticalYield L z_req c` | PROVED | — |
| `criticalYield_strictAnti_conn` | Lower connectivity strictly raises the critical yield needed to keep the technology | PROVED | — |
| `criticalYield_exp_scaling` | Raising required skill by `Δz` multiplies `criticalYield` by `exp (κ Δz / β)` | PROVED | Bridge to `Anthro.Culture.Tasmania.nstar_add` |
| `relearnThreshold_eq_exp_mul` | `relearnThreshold L z_req r = exp (r / β) · maintThreshold L z_req` | PROVED | Bridge to `Anthro.Culture.Tasmania.nstar_add` |
| `relearnThreshold_gt_maintThreshold`, `relearnYield_gt_criticalYield` | For `r > 0` (and `c > 0`), the relearning threshold and relearning yield strictly exceed the maintenance threshold and critical yield | PROVED | — |
| `hysteresis_window_bistable` | For `N_eff ∈ [maintThreshold, relearnThreshold)`, presence (`true`) persists and absence (`false`) persists under `techStep` | PROVED | — |
| `hysteresis_restoration_fails_below_relearnYield` | Starting present at `y_hi ∈ [criticalYield, relearnYield)`, dropping to `y_lo < criticalYield` loses the technology, and restoring yield back to `y_hi` leaves it lost | PROVED | — |
| `reacquisition_above_relearnYield` | Once yield reaches `y_rec ≥ relearnYield L z_req r c`, `techStep` restores presence | PROVED | — |
| `ratchet_zero_reinvention_stays_lost` | In `Anthro.Culture.Ratchet` with `μ = 0` and `0 ≤ ρ < 1`, a lost component (`p₀ = 0`) stays at `0` for all `t` and every trajectory decays to `0` | PROVED | Bridge to `Anthro.Culture.Ratchet.no_invention_collapse` |

### 4. Ecological refugia and regional divergence — `Anthro.Culture.Stranding.Refugia`

Model (DEFINITION): two regions `interior` and `refuge` (`RegionEcology`, positive yield
and connectivity) share a **single** `L : LearningAbility`. In the ideal-free variant, a
population `N > 0` spreads across refuge (`0 : Fin 2`) and interior (`1 : Fin 2`) by
`Anthro.Foraging.IdealFree.inputMatching Q N` with renewal rates `0 < Q 1 < Q 0`.

| Declaration | Statement in words | Label | Source |
|---|---|---|---|
| `RegionEcology` | Positive ecological yield and connectivity of a region | DEFINITION | — |
| `refuge_exceeds_interior_constant_learningAbility` | Guardrail: under the same `L` and any `NetworkLaw`, if `interior` is no higher than `refuge` in either coordinate (`yield`, `conn`) and strictly lower in at least one, `refuge` sustains strictly higher equilibrium skill | PROVED | — |
| `two_region_tech_divergence_constant_learningAbility` | Guardrail: under the same `L`, when `maintThreshold` straddles the two regions' effective populations, the refuge keeps the high-skill technology while the interior loses it | PROVED | — |
| `idealFree_refuge_skill_gap_constant_learningAbility` | Guardrail & bridge: under `IdealFree.inputMatching` across two regions with `0 < Q 1 < Q 0`, the refuge attains strictly higher equilibrium skill by `(β / κ) log (Q 0 / Q 1)`, independent of total `N` and `α₀` | PROVED | Bridge to `Anthro.Foraging.IdealFree.inputMatching` |
| `intensification_raises_equilibriumSkill_constant_learningAbility` | Guardrail: under `effectivePop y c = y * c` at fixed `c > 0` and constant `L`, raising yield from `y₀` to `y₁ > y₀` (e.g. wetland aquaculture or mosaic fire management) strictly raises equilibrium skill by `(β / κ) log (y₁ / y₀)` | PROVED | — |
| `two_region_ratchet_divergence_constant_fidelity` | Guardrail & bridge: for `0 < K`, identical fidelity `s ∈ (0, 1)`, innovation `μ > 0`, and `n_int < n_ref`, `K * pstar (retention s n_int) μ < K * pstar (retention s n_ref) μ` | PROVED | Bridge to `Anthro.Culture.Ratchet` |

Helper lemmas `prod_scalingRatio_range`, `one_le_prod_real` (`Network`), and
`maintThreshold_pos` (`Threshold`) are internal proofs supporting the theorems above.

---

## Verified empirical literature (Crossref API)

Every DOI listed in the primary tables below was queried directly against
`https://api.crossref.org/works/<DOI>` on 9 December 2026. Only statements present in
Crossref-returned abstracts are summarised or quoted; DOIs whose Crossref records returned
bibliographic metadata without an abstract, and one candidate DOI that could not be
verified, are separated explicitly below.

### Pleistocene seafaring, maritime subsistence, and animal translocation

- **Kaharudin, H. A. F., Kealy, S., Helgen, K. M., Shipton, C., Ririmasse, M. N. R., &
  O'Connor, S. (2026).** *Deliberate translocation of two wallaby species to Wallacea
  42,000 years ago.* Science **394**(6828), 1110–1114.
  DOI: `10.1126/science.aeh5214` (Crossref abstract verified).
  The abstract reports abundant remains of two Sahul-endemic wallaby species
  (*Notamacropus agilis* and *Thylogale* sp.) from Elivavan rock-shelter on Fordata Island
  (Tanimbar), securely dated to about 42,000 years ago and associated with earliest human
  occupation; because these taxa are poor over-water dispersers, the abstract concludes
  that their presence "suggests deliberate human-mediated translocation of multiple
  species across more than 100 kilometers of open sea," implying "forethought and active
  ecological modification" during early *Homo sapiens* expansion through Island Southeast
  Asia.
- **O'Connor, S., Ono, R., & Clarkson, C. (2011).** *Pelagic Fishing at 42,000 Years
  Before the Present and the Maritime Skills of Modern Humans.* Science **334**(6059),
  1117–1121. DOI: `10.1126/science.1207703` (Crossref abstract verified).
  The Crossref editors' summary states verbatim: "Abundant fish remains from a shelter in
  East Timor imply that humans were fishing the deep sea by 43,000 years ago" (42,000 BP
  in the paper's title).
- **Leavesley, M. G. (2005).** *Prehistoric Hunting Strategies in New Ireland, Papua New
  Guinea: The Evidence of the Cuscus (Phalanger orientalis) Remains from Buang Merabak
  Cave.* Asian Perspectives **44**(1), 207–218.
  DOI: `10.1353/asi.2005.0010` (Crossref abstract verified).
  The abstract states that the cuscus *Phalanger orientalis* was introduced to New Ireland
  20,000 years ago (prior to which terrestrial prey taxa on New Ireland were meager: bats,
  rats, birds, and reptiles) and was likely the most important food source there until the
  introduction of the pig (*Sus scrofa*) 3,500 years ago, dramatically expanding
  island-based terrestrial protein resources.
- **Heinsohn, T. (2003).** *Animal translocation: long-term human influences on the
  vertebrate zoogeography of Australasia (natural dispersal versus ethnophoresy).*
  Australian Zoologist **32**(3), 351–376.
  DOI: `10.7882/AZ.2002.014` (Crossref abstract verified).
  The abstract reviews anthropogenic animal translocation ("ethnophoresy") across
  Wallacea, New Guinea, and Northern Melanesian Islands, noting that several New Guinea
  marsupials appear to have been exported to surrounding islands in the Late Pleistocene,
  with the earliest suspected translocation reviewed there being *Phalanger orientalis* to
  New Ireland between 10,000 and 20,000 years ago.

### Pleistocene ecological change in Australia

- **Rule, S., Brook, B. W., Haberle, S. G., Turney, C. S. M., Kershaw, A. P., & Johnson,
  C. N. (2012).** *The Aftermath of Megafaunal Extinction: Ecosystem Transformation in
  Pleistocene Australia.* Science **335**(6075), 1483–1486.
  DOI: `10.1126/science.1214261` (Crossref summary abstract verified).
  The Crossref editors' summary reports that sediment cores from north-eastern Australia
  show megafaunal extinction following human arrival 40–50,000 years ago caused major
  ecosystem shifts, including a shift from rainforest to sclerophyllous vegetation and a
  sustained increase in fire incidence.
- **Saltré, F. et al. (2016).** *Climate change not to blame for late Quaternary megafauna
  extinctions in Australia.* Nature Communications **7**(1).
  DOI: `10.1038/ncomms10511` (Crossref abstract verified).
  From 659 Australian megafauna fossil ages coupled with climate records over the last
  120,000 years, the abstract reports broadly synchronous extinctions independent of
  climate aridity and variability, estimating continent-wide disappearance ~13,500 years
  after human arrival.

### Persistence and intensification where ecology allowed (predictions of `Refugia`)

- **Jackson, S. (2023).** *Caring for Waterscapes in the Anthropocene: Heritage-making at
  Budj Bim, Victoria, Australia.* Environment and History **29**(4), 591–611.
  DOI: `10.3197/096734022x16384451127393` (Crossref abstract verified).
  The abstract notes that the Gunditjmara of western Victoria practiced swamp engineering
  and eel farming in the volcanic landscapes of Budj Bim for thousands of years, constructing
  weirs, fish traps, and small dams — described as "the most extensive and oldest
  aquaculture system in the world" prior to disruption after European colonisation.
- **Daniell, K. A., & Moggridge, B. (2024).** *Indigenous Water Engineering and
  Aquaculture Systems in Australia: The Budj Bim Cultural Landscape and Baiame's Ngunnhu
  (the Brewarrina Aboriginal Fish Traps).* Blue Papers **3**(1).
  DOI: `10.58981/bluepapers.2024.1.01` (Crossref abstract verified).
  The abstract notes that First Peoples in Australia practiced sustainable water management
  for millennia through fish and eel trapping structures and weir systems, citing Budj Bim
  in Victoria (World Heritage listed) and Baiame's Ngunnhu in New South Wales as among the
  largest continuing sites of water engineering and aquaculture.
- **McNiven, I. J. (2024).** *Torres Strait.* In *The Oxford Handbook of Island and Coastal
  Archaeology*, pp. 662–690.
  DOI: `10.1093/oxfordhb/9780197607770.013.24` (Crossref abstract verified).
  The abstract reports that the Torres Plain transitioned to Torres Strait 8,000–9,000
  years ago with post-glacial sea-level rise, with archaeological occupation back to strait
  formation, marine resource use by at least 7,000 years ago, diversification including
  dugong hunting 3,000–4,000 years ago, and shoreline village expansion over the last 1,000
  years.
- **Lawrence, D. R. (2021).** *‘Canoe traffic’ of the Torres Strait and Fly Estuary.* In
  *Culture and History in the Pacific*.
  DOI: `10.33134/hup-12-12` (Crossref abstract verified).
  The abstract reports sustained historical interaction among Torres Strait Islanders,
  coastal Papuans of the Fly estuary, and Australian Aboriginal groups at Cape York
  maintained by voyages in large ocean-going canoes — both exchange by canoes and exchange
  in canoes themselves — within established real and fictive kinship ties.
- **Bliege Bird, R., Bird, D. W., Codding, B. F., Parker, C. H., & Jones, J. H. (2008).**
  *The “fire stick farming” hypothesis: Australian Aboriginal foraging strategies,
  biodiversity, and anthropogenic fire mosaics.* PNAS **105**(39), 14796–14801.
  DOI: `10.1073/pnas.0804757105` (Crossref abstract verified).
  Combining ethnography and satellite analysis in arid Australia, the abstract reports that
  anthropogenic burning produces a greater diversity of successional stages than lightning
  fire regimes and that "maintenance of small-scale habitat mosaics increases small-animal
  hunting productivity" (specifically monitor lizards).

### Henrich (2004) and critiques of the Tasmania reading

- **Henrich, J. (2004).** *Demography and Cultural Evolution: How Adaptive Cultural
  Processes Can Produce Maladaptive Losses—The Tasmanian Case.* American Antiquity
  **69**(2), 197–214. DOI: `10.2307/4128416` (Crossref abstract verified).
  The abstract argues that post-glacial sea-level rise cut Tasmania off from mainland
  Australia and reduced effective interacting population size, initiating a cultural
  evolutionary process that kept simple skills stable while deteriorating complex skills
  (listing bone tools, cold-weather clothing, hafted tools, nets, fishing spears, barbed
  spears, spear-throwers, and boomerangs).
- **Read, D. (2006).** *Tasmanian Knowledge and Skill: Maladaptive Imitation or Adequate
  Technology?* American Antiquity **71**(1), 164–184.
  DOI: `10.2307/40035327` (Crossref abstract verified).
  The abstract argues that Henrich's model agrees neither with Tasmanian archaeological
  data nor with hunter-gatherer ethnography: rather than undergoing maladaptive loss of
  skill for lack of skilled models, Tasmanians appear to have used tools sufficient for the
  tasks at hand; Read proposes an alternative model separating motor skills, knowledge, and
  time cost, attributing changes in skills to shifts in resource procurement mode or
  technology rather than a shortage of skilled target individuals due to population-size
  decline.
- **Henrich, J. (2006).** *Understanding Cultural Evolutionary Models: A Reply to Read's
  Critique.* American Antiquity **71**(4), 771–782.
  DOI: `10.2307/40035890` (Crossref abstract verified).
  The abstract summarises a three-part reply addressing Dual Inheritance Theory, empirical
  forager toolkit analyses, and the relation between cost-benefit and cultural evolutionary
  models.
- **Powell, A., Shennan, S., & Thomas, M. G. (2009).** *Late Pleistocene Demography and
  the Appearance of Modern Human Behavior.* Science **324**(5932), 1298–1301.
  DOI: `10.1126/science.1170165` (Crossref editors' summary verified).
  The summary notes that Powell et al.'s population model links stable cultural
  transmission to critical population densities and migratory patterns, suggesting cultural
  changes need not reflect increased cognitive evolution.
- **Vaesen, K., Collard, M., Cosgrove, R., & Roebroeks, W. (2016).** *Population size does
  not explain past changes in cultural complexity.* PNAS **113**(16).
  DOI: `10.1073/pnas.1520288113` (Crossref Significance abstract verified).
  The abstract argues that demographic models of cultural complexity fail on two counts:
  "They use questionable assumptions, and their predictions are not supported by the
  available archaeological and ethnographic evidence," concluding that an alternative
  explanation is required.
- **Collard, M., Vaesen, K., Cosgrove, R., & Roebroeks, W. (2016).** *The empirical case
  against the ‘demographic turn’ in Palaeolithic archaeology.* Phil. Trans. R. Soc. B
  **371**(1698), 20150242. DOI: `10.1098/rstb.2015.0242` (Crossref abstract verified).
  The abstract concludes that empirical hunter-gatherer evidence does not support population
  size governing cultural complexity; instead, "ethnographic and archaeological data
  suggest that hunter–gatherer cultural complexity is most strongly influenced by
  environmental factors."

### Verification accounting (metadata-only vs dropped DOIs)

- **Crossref-verified metadata, no Crossref abstract returned** (not quoted for abstract
  claims): `10.1038/nature13411` (Andersson & Read 2014, *Nature*),
  `10.1073/pnas.1610005113` (Henrich et al. 2016, *PNAS* reply to Vaesen et al.),
  `10.1038/nature12774` (Derex et al. 2013, *Nature*),
  `10.1080/00438243.2023.2172072` (O'Connor et al. 2022/2023, *World Archaeology*),
  `10.1016/j.quascirev.2023.108418` (Norman et al. 2024, *Quaternary Science Reviews* —
  north-western Australian drowned shelf),
  `10.1016/j.quascirev.2020.106599` (Kealy et al. 2020, *QSR*),
  `10.1016/j.jhevol.2018.10.003` (Kealy et al. 2018, *JHE*),
  `10.1016/j.jas.2011.09.007` (McNiven et al. 2012, *JAS* — Lake Condah stone-walled
  fishtraps), `10.1080/03122417.2015.11682064` (McNiven et al. 2015, *Australian
  Archaeology*), `10.1007/s11759-019-09368-5` (Smith et al. 2019, *Archaeologies*), and
  `10.5876/9781607327479.c008` (McNiven 2018).
- **Unverified and dropped:** a truncated 2026 *Frontiers in Ecology and Evolution*
  candidate reference on Circum-New Guinea marsupial translocations (`10.3389/fevo.2026...`)
  had no resolvable DOI on Crossref and was dropped.

---

## Where this runs counter to the program's ontology

1. **Scalar proxies for high-dimensional processes.** The model compresses an entire
   ecological-social-maritime system into scalar variables: `yield`, `conn`, `N_eff`,
   single skill coordinate `z`, and a three-parameter `LearningAbility` (`α₀, κ, β`). Real
   maritime knowledge, kinship-governed voyaging corridors, seasonal mobility, and
   ecological stewardship are high-dimensional and multi-modal. Each theorem is exact for
   the scalar proxy and says nothing about dimensions the proxy discards.
2. **Global-best copying and discrete generations.** Inherited from `Anthro.Culture.Tasmania`
   (Henrich 2004), `skillDrift` assumes a well-mixed pool of `N_eff` learners in clocked
   discrete generations all copying a single highest-skilled model with independent Gumbel
   draws. Real learning occurs along kinship, apprenticeship, and local exchange paths,
   asynchronously across overlapping lifetimes, and often selects among task-specific
   practitioners rather than a global maximum.
3. **Exogenous ecological yield and connectivity.** `Network` and `Refugia` treat `yield`
   and `conn` as exogenous inputs (except for comparative statics in
   `intensification_raises_equilibriumSkill_constant_learningAbility`). In reality,
   technologies such as seaworthy watercraft, fire-mosaic management, and aquaculture
   channels feed back directly into connectivity and yield.
4. **Binary threshold and single-step hysteresis.** `techStep` compresses technological
   retention and re-acquisition into a Boolean step function with a named-premise
   relearning shortfall `r`. Real loss and re-invention unfold gradually across partial
   toolkits, oral memory, and occasional external contact.

**What the source framework gets right:** it separates individual learning parameters
(`LearningAbility`) cleanly from ecological and network parameters (`yield`, `conn`,
`N_eff`), proves sharp monotonicity and threshold conditions without hidden cognitive
premises, and makes falsifiable regional predictions (refugia versus degraded interiors).

---

## Where the model runs counter to the empirical record

1. **Population-size explanations fail cross-cultural tests.** Vaesen et al. (2016,
   `10.1073/pnas.1520288113`) reject formal demographic models of cultural complexity
   (including effective-population models) as resting on questionable assumptions and
   lacking archaeological and ethnographic support; Collard et al. (2016,
   `10.1098/rstb.2015.0242`) similarly conclude that empirical evidence does not support
   population size governing hunter-gatherer cultural complexity and instead points to
   environmental factors. Because our model channels ecological yield through `N_eff`, it
   remains inside this population-size critique whenever toolkits respond directly to
   environmental factors or task demand rather than via `log N_eff`.
2. **Adaptive adequacy versus maladaptive loss in Tasmania.** Read (2006,
   `10.2307/40035327`) argues that Tasmanian toolkits were well-suited to Holocene
   foraging modes and that dropping specific items (such as bone points or scale-fish
   consumption) reflects shifts in procurement strategy and time allocation rather than
   maladaptive copying loss from demographic contraction. The model in `Equilibrium` and
   `Threshold` does not represent optimal abandonment of low-return technologies.
3. **Non-material and ecological complexity omitted by toolkit counts.** High-skill
   systems such as multi-section kinship algebra, songlines, seasonal fire mosaics
   (Bliege Bird et al. 2008, `10.1073/pnas.0804757105`), and continental-scale exchange
   networks persisted across arid Australia despite low local population densities. A
   scalar skill level `z` calibrated to portable artifact counts understates these
   institutions and can falsely classify intentional low-mass mobility toolkits as
   contraction.
4. **Feedback from intensification and voyaging.** In Torres Strait (McNiven 2024;
   Lawrence 2021) and Budj Bim (Jackson 2023; Daniell & Moggridge 2024), active canoe
   exchange and wetland engineering *created* connectivity and yield rather than passively
   responding to exogenous carrying capacity.

---

## Counts

| Module | Theorems | Definitions | Axioms |
|---|---:|---:|---|
| `Anthro.Culture.Stranding.Network` | 13 | 4 | `[propext, Classical.choice, Quot.sound]` |
| `Anthro.Culture.Stranding.Equilibrium` | 15 | 7 | `[propext, Classical.choice, Quot.sound]` |
| `Anthro.Culture.Stranding.Threshold` | 13 | 6 | `[propext, Classical.choice, Quot.sound]` |
| `Anthro.Culture.Stranding.Refugia` | 7 | 3 | `[propext, Classical.choice, Quot.sound]` |
| `Anthro.Culture.Stranding` (aggregator) | 0 | 0 | `[]` |
| **Total** | **48** | **20** | **Standard axioms only (0 unexpected)** |

Note: Lean declaration totals in the table above come directly from the kernel axiom audit
(which counts structure projections among definitions and structure `Prop` fields plus
internal helper lemmas among theorems). Source files contain 42 `theorem`/`lemma`
declarations (38 proved theorems, `skillDrift_nat_eq_tasmania_deltaZ` labelled DEFINITION,
and 3 internal helper lemmas) and 14 `def`/`structure` declarations. Across the four
declaration tables in this document: **35 PROVED rows**, **5 DEFINITION rows**,
**1 NAMED PREMISE** (relearning shortfall `r > 0`), and **1 THESIS** section.
