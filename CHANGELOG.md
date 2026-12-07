# Changelog

All notable changes to `42` are recorded here.

## 0.1.0 — 2026-12-07

- Initial public release of the `FortyTwo` Lean 4 / Mathlib project covering multilevel social partitions, political economy (eight games on a five-tier polity), honour-bounded mission command, dimension-limited readouts, command veto and accountability, signalling foundations, and finite-cut obstructions.
- Standalone `Audit.lean` verifying that every exported declaration uses only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` and zero `native_decide`.
- Standalone Rust workspace (`political-economy`, `honour-swarm`, and exact rational support) with exact Lean-to-Rust golden-vector tests and sweep simulators.
