# 42

**9/4 is the maths, 42 is the meaning-of-life layer.**

**Status (v0.4.0):** Built directly on top of upstream [`nine-fourths`](https://github.com/todd866/nine-fourths/tree/v2026.12.07-42) (tag `v2026.12.07-42`, Lake package `whole` at `lean/mathlib`).

**New here?** Start with [Dimensional Unification](https://github.com/todd866/dimensional-unification). It explains the idea behind this work in plain words and lists the related repositories.

**Work in progress** on the wider programme lives in the [Workshop](https://github.com/todd866/workshop).

If `9/4` is the mathematical layer of this research programme, `42` is the meaning-of-life layer: the spiritual, religious, ethical, ontological, legal, and political-economy structure of social life, formalised in Lean 4 and game theory.

The central thesis is a two-sided discipline. First, a large share of human social, ethical, legal, and religious structure is genuinely **low-dimensional**: partitions of individuals into nested groups, enforcement budgets, honour thresholds, costly badges, scapegoating incentives under debt stress, political religions, authority gradients, layered decision stacks, coupled synchrony and channel capacity, rule lifecycles and informal workarounds, pedagogical projections in religious legal reasoning, dimension-limited readouts, mission command, append-only audit logs, command vetoes, deontic and contrary-to-duty override rules, informed-consent codes, and AI guardrail taxonomies. Those low-dimensional structures can be stated cleanly and checked mechanically in Lean 4. Second, the formalism makes explicit **where the high-dimensional whole that we cannot measure exists**. The whole enters here as an object the formalism refers to, bounds from outside, and proves no finite low-dimensional rule set can capture, while refusing to pretend that a finite definition can exhaust it.

The **relationships between the two** — in a category-theory sense, the projections, partitions, factorisations, pullbacks, functors, and failure modes connecting a low-dimensional rule or readout to a high-dimensional whole — are the subject of this repository. Every module keeps players strictly as individuals (groups enter only as partition cells with structural parameters, never as primitive identity agents) and marks every empirical, literary, scriptural, or historical identification explicitly as a **CONJECTURE** (`ClaimStatus.conjecture`) rather than a theorem.

Machine-checked Lean proofs also serve as an exact, inspectable signal for AI judgement on the low-dimensional structure of ethics, law, and governance, while marking where formal rules stop. A further stage for AI would require capturing the high-dimensional sense directly; that likely requires consciousness, which is not on the near horizon. In the meantime, getting the low-dimensional layer right — and knowing where its boundary sits — is concrete engineering work.

---

## Upstream Dependency (`nine-fourths`)

`42` imports its mathematical foundation directly from [`todd866/nine-fourths`](https://github.com/todd866/nine-fourths/tree/v2026.12.07-42) at tag **`v2026.12.07-42`** (`lean/lakefile.toml` requires Lake package `whole` with `subDir = "lean/mathlib"`). The shared foundation — `Whole.*`, `Unification.Landauer`, `Unification.TimeFromReversibleWhole`, `Unification.Alignment.Readout`, `Unification.{AlignmentArrow,OrderParameter,NeuroMeasure,TwoOscillatorLock,WeakEntrainment}`, `Unification.Anthro.{Price,Nested,ErrorManagement}`, `Unification.Signalling.{Classical,Record,SelfOpaque}`, and `Unification.Engine.{Performativity,PublicPrediction}` — lives upstream in `nine-fourths` and is no longer duplicated here.

---

## Counts & Audit Summary

Every declaration across all exported `42` modules is checked by `lean/FortyTwoAudit.lean` (`bash lean/verify.sh`) against the three standard Lean / Mathlib axioms `[propext, Classical.choice, Quot.sound]` only, with **zero `sorry`**, **zero `admit`**, **zero `native_decide`**, and **zero custom axioms**:

| Library (`lean/`) | Substantive Modules | Declarations | Theorems | Kernel Constants | Focus |
|---|---:|---:|---:|---:|---|
| `Signalling` | 3 | 104 | 72 | 192 | Resolution-indexed signalling & thermodynamic honesty |
| `Anthro` | 23 | 1,120 | 465 | 2,308 | Badges, Political Economy (14 modules + Tiers), Religious Law (3 modules), Honour Swarm (4 modules incl. Certified Compression) |
| `Ethics` | 6 | 242 | 138 | 413 | Modal/deontic SSE, Åqvist E & Carmo–Jones DDL, I/O logic, Gewirth PGC (BSD AFP port), Gödel–Scott ontological proof, `42` bridge |
| `FortyTwo` | 56 | 2,961 | 736 | 6,756 | Disclosure Alignment, Guardrails, DebtOverride, Corpus (491 records), 32 Literature works + CrossWork, Cross-Tradition Unification, 4 Medicolegal Law modules, 8 Cross-Domain Bridge & Functor modules (6 domains), 5 Structural Catalogue modules, 9 Graeber–Wengrow modules |
| **Total (`42` v0.4.0)** | **88** | **4,427** | **1,411** | **9,669** | **96 `.lean` files (incl. aggregators + 2 audit scripts); standard axioms only, 0 unexpected** |

---

## Repository Layout

- `lean/` — Standalone Lean 4 / Mathlib project (`FortyTwo`, pinned to Lean `v4.36.0`, requiring `whole` from `nine-fourths@v2026.12.07-42`), containing `Signalling/`, `Anthro/` (`Badge`, `PoliticalEconomy/`, `Religion/`, `Swarm/`), `Ethics/` (including `NOTICE` and `ETHICS_PRIOR_ART.md`), `FortyTwo/`, root aggregator `FortyTwo.lean`, exhaustive axiom auditor `FortyTwoAudit.lean`, and `verify.sh`.
- `rust/` — Standalone Cargo workspace containing `political-economy` (CLI binary `pe`, 63 Lean golden vectors across all 14 modules + repeated-history honour, 14 CSV sweeps, 14 SVG figures), `religion-objectives` (CLI binary `ro`, 20 Lean golden vectors across 5 evaluators, 4 CSV sweeps), `honour-swarm` (CLI binary `swarm`, 18 Lean golden vectors + SHA-256/HMAC certified compression + `gp-demo`), and `published-papers` (exact rational support).
- `LITERATURE.md` — Formal game-theoretic readings of 32 classic literary works across Batches 1–3 (224 passages, explicitly labelled **CONJECTURE**, with limits stated for each).
- `TRADITIONS.md` — Comparative readings across 7 Traditions Batch 2 corpora (Confucian/Legalist, Daoist *Daodejing*, Stoic, Hindu *Laws of Manu*, Norse *Hávamál*, Roman *Twelve Tables*, and *Rule of St. Benedict*), 19 certified Catalogue Matcher readings, and 5 cross-tradition unification theorems.
- `UNIFICATION.md` — One shared Lean structure (`WholeWithReadouts`) and functor (`WholeMorphism`) unifying six domains (quantum measurement, aviation safety, ethics/guardrails, historiography, immune surveillance, complex-systems ageing) plus the category isomorphism between medicolegal informed consent and AI disclosure alignment.
- `STRUCTURE_CATALOGUE.md` — Structural motif catalogue and opaque-trial matching analysis.
- `PRIOR_ART.md` — Comparison with Catala, LogiKEy, LegalRuleML, Akoma Ntoso, and Blawx.
- `docs/LAW_ONTOLOGY.md`, `docs/LAW_ROADMAP.md` — Legal ontology and medicolegal formalisation roadmap.
- `docs/MULTILEVEL.md` — Label table, named premises and comparative predictions for the multilevel-society hypotheses (`Anthro.Multilevel.*`).
- `docs/GRAEBER_WENGROW.md`, `docs/GRAEBER_WENGROW_OVERVIEW.md` — Mathematical anthropology formalisation of David Graeber and David Wengrow's corpus (`FortyTwo.GraeberWengrow.*`), CLAIM → DECLARATION table, and plain-English two-page overview.
- `data/` — Verified public-domain and openly licensed corpus and guardrail datasets (`guardrails.jsonl` — 24 records; `corpus.jsonl` — 491 records across 13 traditions/corpora and 53 verified sources; `licences.json`; `TANZIL_NOTICE.txt`).
- `.github/workflows/verify.yml` — Continuous integration building `FortyTwo`, running `FortyTwoAudit.lean`, and running `cargo test --locked --release`.

---

## Module Guide

[Promotion incentives and AI procurement](docs/REVIEW_ORDER.md) examines how much joint information determines a promotion equilibrium.

### Signalling Extensions (`Signalling.*`, importing `Unification.Signalling.*` from `nine-fourths`)

- **`Signalling.PhysicsLinks.Honesty`** — Links Spence–Grafen signalling (`Unification.Signalling.Classical`) to Clausius/Landauer irreversibility (`Unification.Landauer`): fully retractable signals carry zero heat floor and pool, whereas irreversible one-bit commitments carry at least `k_B T ln 2`.
- **`Signalling.Resolution` & `Signalling.ByResolution`** — Variable-resolution self-knowledge, stationary character entropy versus step-to-step trajectory entropy rate, and how sunk-cost commitments lower the rate bound while leaving trajectory freedom open.
- **`Signalling.Games.*`** ([`docs/GAMES.md`](docs/GAMES.md)) — Classical game theory over the upstream `Games` library: equivalence of the two ESS definitions and the unique Hawk–Dove ESS; Lewis signalling systems as exactly the strict equilibria (pure profiles, full-support prior; the mixed reduction is not formalised); Crawford–Sobel partition equilibria (exist with `N` intervals iff `2N(N-1)b < 1`); grim trigger subgame perfect iff `δ ≥ (T-R)/(T-P)`; replicator rest points and two-strategy strict-Nash stability; Rubinstein bargaining (stationary characterisation; full uniqueness not claimed); and a stochastic data-processing bound showing cheap talk is capped by the sender's self-forecast while a priced commitment is not.

### Badges, Political Economy, Religious Law, and Honour Swarm (`Anthro.*`, importing `Unification.Anthro.*` from `nine-fourths`)

- **`Anthro.Badge`** — Cell-level membership badges versus noisy cues on a finite partition: avoided misclassification costs `(1 - q) * e * cFP`, adoption thresholds, Spence–Grafen separating windows, and antitone encounter overlap under partition refinement.
- **`Anthro.Multilevel.*`** ([`docs/MULTILEVEL.md`](docs/MULTILEVEL.md)) — The field's own hypotheses about multilevel societies as stated models with proved conclusions: bachelor threat (a band of `k` units pays iff `c k < V ρ`; exact integer optimum; coalitional version via `Power.ReverseDominance`), infanticide avoidance and the bodyguard hypothesis (the polygyny threshold with protection as the resource), the socioecological model (contest pays iff patch size `s < n (1 - κ/q)`; Sterck et al. classes by patch size; despotic Landau `h = 1`), aggregation under predation and cold (the optimum rises with seasonality only if `P m ≤ h c₀`; tiers forced above the social-time cap), patch-driven fission–fusion linked to the badge overlap threshold, and Chapais's pair-bond route to a kinship tier on `Unification.Anthro.Nested.MultilevelSociety`.
- **`Anthro.PoliticalEconomy.*`** (15 modules — `Tiers` + Parts 1–3, modules 1–14; see also [`lean/Anthro/PoliticalEconomy/README.md`](lean/Anthro/PoliticalEconomy/README.md)):
  - `Tiers` — Shared five-tier polity (`individual ≤ unit ≤ band ≤ community ≤ state`) built on `Unification.Anthro.Nested.MultilevelSociety`.
  - `Monopoly` — Enforcement conservation, tier relocation, and exact realized-violence delta `e_state * (κ * v_lower - v_state)`.
  - `HonourCulture` — Institutional legitimacy/reliability thresholds plus Part 2 history-predicate honour (`IsHonourable` over full histories and iterated belief hierarchies, Myhill–Nerode non-finiteness).
  - `WeaponsBadges` — Retractability `ρ ∈ [0, 1]` and multidimensional dominance `(somatic, coalition, prestige)`.
  - `Scapegoat` — Debt-stress scapegoating thresholds and Thomas-theorem invariance to `actualLedgerShare`.
  - `PoliticalReligion` — Club screening, unique interior code optimum `s* = √(M / c) - 1`, escalating-race overshoot, and irreversible complicity lock-in.
  - `RulesAndGood` — Finite low-dimensional rules cannot determine an injective good; symmetric collapse at `a = 0` and `a = B`; moving interior good region.
  - `AuthorityGradient` — Contraction onto biased single cuts under steep authority gradients vs balanced-cut recovery.
  - `LayeredStack` — Uncensored truth layer + high-dimensional individual applier dominates both censoring and unconnected low-D verdicts.
  - `DebtCodeLayer` (Part 2) — Stranger credit thresholds, scalar-debt distortion of multidimensional obligations, interior enforcement optimum, optimal clean-slate jubilee cadence `T* = √(2 * cReset / (κ * δ))`, and stigmatised specialist castes.
  - `HistoryStack` (Part 2) — Five-tier agrarian-to-modern code-layer stack bridged to `Unification.Engine.{Performativity,PublicPrediction}` (`2^k` reflexive branches, credit vs bullion regimes).
  - `VoluntarySignal` (Part 2) — Voluntary feature-forgoing separation vs enforced universal mandates that pool signals and transfer cost onto exposed non-choosers.
  - `SynchronyPrimitive` (Part 3) — Synchrony as the coordination primitive bridged to `Unification.{AlignmentArrow,OrderParameter,NeuroMeasure,TwoOscillatorLock,WeakEntrainment}`: interior partial-synchrony welfare optimum versus forced phase lock compressing effective state dimension.
  - `ChannelSaturation` (Part 3) — Finite channel capacity, faster-is-slower jamming overflow above critical drive, Landauer dissipation link (`Unification.Landauer`), and parallel multi-channel relief.
  - `RuleLifecycle` (Part 3) — Three-stage lifecycle of fixed rules under world drift (aligned youth, middle informal-override / "grease" regime, terminal breakdown), dimensionless age scaling `v * τ`, clean-slate resets, and continuous political adjustment.
- **`Anthro.Religion.*`** (3 substantive modules + `Anthro.Religion` aggregator — see also [`lean/Anthro/Religion/README.md`](lean/Anthro/Religion/README.md) and [`rust/religion-objectives/RESULTS.md`](rust/religion-objectives/RESULTS.md)):
  - `UndefinedGood` — Undefined-good primitive (`g₀` / `good`), non-exhaustion by any finite projection family, monotone/strict shrinking of consistent regions and curriculum residuals without finite arrival, and the finger-for-moon authority-gradient trap (reusing `RulesAndGood` and `AuthorityGradient`).
  - `RulingsAndDrift` — Circumstance-dependent optimal rulings from fixed pedagogical projection weights, exact bridge to `RuleLifecycle.strictRuleWelfare`, drift decay of frozen codes versus informal workarounds, and active interpretive override (*ijtihād* counterfactual, citing Hallaq 1984 on the historiographical debate).
  - `ClassicalPilots` — Uncontested classical pilots (Ramadan fasting *rukhṣah*, shortened travel prayer *qaṣr al-ṣalāh*), Christian rule-code compressions (Matthew 22:37–40; Augustine *In epistulam Ioannis* 7.8), and Talmudic structures (*Mishnah Eduyot* 1:5 minority preservation; *Bavli Sanhedrin* 21b / Maimonides *Guide* III.26 *taʿamei ha-mitzvot* exposed-definition override risk); formalises each tradition's own reasoning structure without issuing rulings on contested questions, with all textual mappings tagged `ClaimStatus.conjecture`.
- **`Anthro.Swarm.*`** (4 modules — see also [`rust/honour-swarm/RESULTS.md`](rust/honour-swarm/RESULTS.md)):
  - `Readout` — Sharp `d`-feature readout MSE floor and strict cost of banning noticing.
  - `MissionCommand` — Honour dispositions over histories, ontology-summary commander directives, forgery breakdown, and `AppendOnlyLog` recovery.
  - `Veto` — Individual-verdict veto dominance and commander accountability threshold removing plausible deniability.
  - `CertifiedCompression` (Part 2) — Binding commitments + sound verification replacing costly handicaps at zero signalling cost, simulator hiding, region concentration, and commitment-anchored verified-triple ledgers instantiating `AppendOnlyLog`.

### Formal Ethics (`Ethics.*`, see [`lean/Ethics/ETHICS_PRIOR_ART.md`](lean/Ethics/ETHICS_PRIOR_ART.md))

- **`Ethics.SemanticalEmbedding`** — Clean-room shallow semantical embedding of Kripke modal logics (`D`, `T`, `4`, `B`, `5`), Standard Deontic Logic (`KD`), Ross's paradox, and both horns of Chisholm's contrary-to-duty paradox.
- **`Ethics.DyadicDeontic`** — Clean-room Åqvist System `E`/`G` and Carmo–Jones `DDL` (`5a`–`5d`), with explicit 4-world finite consistency models for Chisholm's CTD set.
- **`Ethics.InputOutput`** — Clean-room Makinson–van der Torre `out₁`–`out₄`, inclusion diamond, closure rules, failure of identity, and finite countermodels separating `out₂` and `out₃`.
- **`Ethics.GewirthPGC`** — Faithful Lean 4 port of the BSD-3-Clause Isabelle AFP entry `GewirthPGCProof` (notice preserved in header and [`lean/Ethics/NOTICE`](lean/Ethics/NOTICE)), upgraded to zero global axioms (`GewirthModel`), kernel-checked 2-world consistency, and a premise-minimality diagnostic.
- **`Ethics.GodelOntological`** — Clean-room constant-domain `S5` formalisation of Scott's variant of Gödel's ontological argument (`T1`–`T3`, monotheism, Sobel's modal collapse, and consistency model).
- **`Ethics.FortyTwoBridge`** — Connects finite deontic codes and contrary-to-duty overrides (`CTDOverride`) directly to `Anthro.PoliticalEconomy.RulesAndGood`.

### The `FortyTwo` Library (`FortyTwo.*`)

- **Core & Guardrails**: `FortyTwo.Primitives`, `FortyTwo.Guardrails` (five-class AI guardrail ontology and exact 4-axis escalation contract), `FortyTwo.DebtOverride` (periodic and hardship debt-override morphisms), `FortyTwo.PoliticalEconomy`, `FortyTwo.Corpus` (421 formal readings of scriptural, legal, philosophical, and literary passages).
- **Disclosure Alignment (`FortyTwo.Alignment.Disclosure`)**: welfare dominance of honest ontological disclosure over silent compliance, silent refusal, and any readout-only policy; immutable `AppendOnlyLog` attribution aligned with honour-swarm veto; exact equivalence of `DisclosureInsufficient` with `IsJustifiedHardStop` (`1 / 16` lattice); and exact `WholeWithReadouts` category isomorphism between medicolegal informed consent and AI disclosure alignment.
- **Literature (`FortyTwo.Literature.*`, 23 modules)**: Batch 1 (`Oresteia`, `Antigone`, `Iliad`, `NjalsSaga`, `MerchantOfVenice`, `MeasureForMeasure`, `BillyBudd`, `LesMiserables`, `GrandInquisitor`, `DonQuixote`, `DerProcess`, `ThePrince`), Batch 2 (`OedipusRex`, `Bacchae`, `Inferno`, `ParadiseLost`, `GulliversTravels`, `BleakHouse`, `IvanIlyich`, `HeartOfDarkness`, `Frankenstein`, `BhagavadGita`), and `CrossWork` (see [`LITERATURE.md`](LITERATURE.md)).
- **Cross-Tradition Unification (`FortyTwo.Traditions.CrossTradition`)**: five machine-checked theorems uniting *āpad-dharma*, *rukhsah*, *pikuach nefesh*, and Confucian *quan*; Benedict's abbot and Krishna's handing-back of choice; Confucian *zhengming* and Guardrail Class (iii); Stoic *prohairesis* and the five-tradition pedagogical ladder; and *damdupat* / Jubilee / *talio* / stateless honour / statutory reset (see [`TRADITIONS.md`](TRADITIONS.md)).
- **Law (`FortyTwo.Law.*`, 4 modules)**: `Medicolegal.Consent` (duty to warn), `Medicolegal.ConsentCode` (consent as a code-forming layer graded by mental state), `Medicolegal.Causation` (two-stage failure-to-warn causation), and `GuardrailBridge` (informed consent as Guardrail Class (ii) disclosure; see [`docs/LAW_ONTOLOGY.md`](docs/LAW_ONTOLOGY.md) and [`docs/LAW_ROADMAP.md`](docs/LAW_ROADMAP.md)).
- **Cross-Domain Unification (`FortyTwo.Bridge.*`, 8 modules)**: `Schema` (`WholeWithReadouts` and the four-part theorem schema), `Quantum`, `Aviation`, `Ethics`, `Historiography`, `Immune`, `Ageing`, and `Functor` (`WholeMorphism` category and non-trivial transport functors across all six domains; see [`UNIFICATION.md`](UNIFICATION.md)).
- **Structural Catalogue (`FortyTwo.Catalogue.*`, 5 modules)**: `Structures`, `Matcher`, `OpaqueTrials`, `LiteratureBatch2Trials` (30 certified readings + 6 cross-work discoveries), and `TraditionsBatch2Trials` (19 certified readings + 3 cross-tradition discoveries; see [`STRUCTURE_CATALOGUE.md`](STRUCTURE_CATALOGUE.md), [`LITERATURE.md`](LITERATURE.md), and [`TRADITIONS.md`](TRADITIONS.md)).
- **Mathematical Anthropology — Graeber & Wengrow (`FortyTwo.GraeberWengrow.*`, 9 modules)**: `Debt` (*Debt*, 2011), `DawnOfEverything` (*The Dawn of Everything*, 2021 & *Eurozine*, 2018), `ValueTheory` (*Toward an Anthropological Theory of Value*, 2001), `UtopiaOfRules` (*The Utopia of Rules*, 2015), `BullshitJobs` (*Bullshit Jobs*, 2018), `OnKings` (*On Kings*, 2017), `AnarchistAnthropology` (*Fragments of an Anarchist Anthropology*, 2004), `WengrowMonsters` (*The Origins of Monsters*, 2014), and `Synthesis` (single cut-obstruction schema with four instantiations, finite model illustrations, and `WholeWithReadouts` bridge; see [`docs/GRAEBER_WENGROW.md`](docs/GRAEBER_WENGROW.md) and [`docs/GRAEBER_WENGROW_OVERVIEW.md`](docs/GRAEBER_WENGROW_OVERVIEW.md)).

---

## Neighbours & Prior Art

See [`PRIOR_ART.md`](PRIOR_ART.md) and [`lean/Ethics/ETHICS_PRIOR_ART.md`](lean/Ethics/ETHICS_PRIOR_ART.md) for detailed citations and licensing boundaries. Four closely related projects sit alongside `42`:

1. **LogiKEy (Benzmüller, Parent & van der Torre 2020, *Artificial Intelligence* 287, 103348)** — Pioneered shallow semantical embeddings of deontic, normative, and ethical logics in Isabelle/HOL. Because the `cbenzmueller/LogiKEy` GitHub repository carries no open-source licence (all rights reserved), none of its source files were downloaded or translated; `42`'s `SemanticalEmbedding`, `DyadicDeontic`, `InputOutput`, and `GodelOntological` modules were written clean-room in Lean 4 from the published papers, and bridged to `42`'s finite-readout and welfare-override theorems (`FortyTwoBridge`).
2. **Isabelle AFP `GewirthPGCProof` (Fuenmayor & Benzmüller 2018, BSD-3-Clause)** — Formalises Alan Gewirth's argument for the Principle of Generic Consistency in Isabelle/HOL using extended Carmo–Jones DDL (`https://www.isa-afp.org/entries/GewirthPGCProof.html`). `lean/Ethics/GewirthPGC.lean` is a close, BSD-3-Clause-compliant Lean 4 port (with full copyright notice and disclaimer in header and `lean/Ethics/NOTICE`), upgraded to zero global axioms, an explicit finite consistency model, and a constructive premise-minimality audit.
3. **`lean-social-choice` (`asouther4/lean-social-choice`)** — Formalises classical social choice theory and voting rules (preference aggregation, axiomatic voting properties, and impossibility/stability theorems) in Lean. It complements `42`'s focus on multilevel partition dynamics, enforcement relocation, costly signalling, deontic overrides, and AI guardrail welfare dominance.
4. **`racoci/metaethics` (2026, Lean 4 and Isabelle/HOL)** — Contemporary neighbouring effort implementing a "Unitary Normative Core (UNC)" metatheory of normativity (deontic equivalence, metaethical bridge constraints, normative bisimulation invariance). Because the repository carries no open-source licence (all rights reserved), only its public repository metadata was checked; none of its source files were downloaded, read, or copied, and `42`'s implementation is entirely independent.

---

## Verification

### Lean 4 Build and Axiom Audit

Requires [elan](https://github.com/leanprover/elan) (the toolchain is pinned in `lean/lean-toolchain` to `leanprover/lean4:v4.36.0`).

```sh
cd lean
lake exe cache get   # download prebuilt Mathlib oleans (recommended)
bash verify.sh       # builds all 42 libraries + FortyTwoAudit, scans tokens, runs axiom audit
```

### Rust Golden-Vector Tests and Simulators

Requires a Rust toolchain supporting edition 2024.

```sh
cargo test --locked --manifest-path rust/Cargo.toml
```

Run the political-economy, religion-objectives, and honour-swarm simulators directly:

```sh
cargo run --manifest-path rust/Cargo.toml --bin pe -- sweep all --out /tmp/pe-sweeps
cargo run --manifest-path rust/Cargo.toml --bin ro -- sweep all --out /tmp/ro-sweeps
cargo run --manifest-path rust/Cargo.toml --bin swarm -- sweep --steps 1000 --seed 20261207 --out /tmp/swarm-sweep.csv
cargo run --manifest-path rust/Cargo.toml --bin swarm -- gp-demo
```

---

## License, Data & Citation

- Original code and documentation in `42` are released under the [MIT License](LICENSE).
- `lean/Ethics/GewirthPGC.lean` is a BSD-3-Clause port of the Isabelle AFP entry `GewirthPGCProof`; see [`lean/Ethics/NOTICE`](lean/Ethics/NOTICE).
- `data/corpus.jsonl` contains only public-domain and openly licensed excerpts (Public Domain, CC0 1.0, CC-BY, and verbatim Tanzil Arabic; classical texts without an unambiguously worldwide Public Domain English translation store only the Public Domain original text); per-source licences and attributions are recorded in [`data/licences.json`](data/licences.json) and [`data/TANZIL_NOTICE.txt`](data/TANZIL_NOTICE.txt).
- For SuttaCentral sources, only canonical Pāli root text and passage references are included (no translator English), at the translator's request.
- See [CITATION.cff](CITATION.cff) for citation metadata.
