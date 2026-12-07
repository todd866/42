# Changelog

All notable changes to `42` are recorded here.

## 0.2.0 — 2026-12-07

- **Upstream `nine-fourths` dependency**: `lean/lakefile.toml` now requires [`nine-fourths`](https://github.com/todd866/nine-fourths/tree/v2026.12.07-42) (`whole` package at `lean/mathlib`, tag `v2026.12.07-42`) instead of vendoring the 40 shared foundation, signalling, readout, Price, Nested, ErrorManagement, and whole-vs-cut modules.
- **Formal Ethics (`lean/Ethics/`)**: added clean-room Lean 4 shallow semantical embeddings for Kripke modal/deontic logic (`SemanticalEmbedding`), Åqvist `E` and Carmo–Jones `DDL` (`DyadicDeontic`), Makinson–van der Torre `out₁`–`out₄` (`InputOutput`), Scott's variant of Gödel's ontological proof and modal collapse (`GodelOntological`), a BSD-3-Clause Lean 4 port of the Isabelle AFP `GewirthPGCProof` entry (`GewirthPGC`, with `NOTICE` and `ETHICS_PRIOR_ART.md`), and the bridge to `42`'s rules-and-good theorems (`FortyTwoBridge`).
- **Political Economy Part 2 & Honour Swarm Part 2**: added `DebtCodeLayer`, `HistoryStack`, `VoluntarySignal`, history-predicate `HonourCulture` upgrade, `CertifiedCompression` (Lean + Rust SHA-256/HMAC CLI and `gp-demo`), and expanded Lean-to-Rust golden vectors (51 in `political-economy`, 18 in `honour-swarm`).
- **The `FortyTwo` library (`lean/FortyTwo/`)**: added `Primitives`, `Guardrails`, `DebtOverride`, `PoliticalEconomy`, `Corpus`, 13 `Literature` formalisations + cross-work unifications, 4 medicolegal `Law` modules (`Consent`, `ConsentCode`, `Causation`, `GuardrailBridge`), 8 `Bridge` modules unifying quantum measurement, aviation safety, ethics, historiography, immune surveillance, and complex-systems ageing via `WholeWithReadouts` and `WholeMorphism`, and 3 `Catalogue` structural-matching modules.
- **Documentation & open corpus**: added `LITERATURE.md`, `UNIFICATION.md`, `STRUCTURE_CATALOGUE.md`, `PRIOR_ART.md`, `docs/LAW_ONTOLOGY.md`, `docs/LAW_ROADMAP.md`, and verified public-domain/open `data/guardrails.jsonl`, `data/corpus.jsonl`, `data/licences.json`, and `data/TANZIL_NOTICE.txt`.

## 0.1.0 — 2026-12-07

- Initial public release of the `FortyTwo` Lean 4 / Mathlib project covering multilevel social partitions, political economy (eight games on a five-tier polity), honour-bounded mission command, dimension-limited readouts, command veto and accountability, signalling foundations, and finite-cut obstructions.
- Standalone `Audit.lean` verifying that every exported declaration uses only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` and zero `native_decide`.
- Standalone Rust workspace (`political-economy`, `honour-swarm`, and exact rational support) with exact Lean-to-Rust golden-vector tests and sweep simulators.
