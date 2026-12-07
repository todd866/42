# Religion Objectives Sweep & Golden Vector Results (`ro` CLI)

Generated directly from `ro sweep all --out rust/religion-objectives/sweeps`. Every exact
evaluator (`ro eval <model>`) matches the executable Lean 4 golden export
(`tests/golden/religion_objectives_ref.json`, **20** cases across all 5 evaluators:
`undefined_good`, `rulings_drift`, `ramadan`, `prayer`, `compressions`) bit-for-bit in exact
reduced rational arithmetic. All mappings of classical texts to formal structures remain
**CONJECTURE**.

## Lean 4 Verification Summary

* **Axiom audit (`lean/FortyTwoAudit.lean`):** `382` declarations under
  `Unification.Anthro.Religion.*` (`125` theorems), axioms `[propext, Classical.choice,
  Quot.sound]`, `0` unexpected axioms, `0` `sorry`, `0` `native_decide`.
* **Golden vectors (`scripts/export_lean_goldens.lean`):** `20` exact rational vectors
  backed by proved `ℚ → ℝ` cast lemmas linking each rational formula to the corresponding
  `ℝ` definition in `Unification.Anthro.Religion.*`.

## Summary of Sweep Outputs

| # | Model | CSV (`sweeps/`) | Key Quantitative Finding from Sweep |
|---|---|---|---|
| 1 | Undefined good & finger-moon trap | `undefined_good.csv` (65 rows) | Adding `0 → 15` pedagogical guides (`r₀ = 10, ρ = 0.25`) shrinks geometric residual strictly from `10.000000` to `0.133635` and harmonic residual from `10.000000` to `0.625000` — always strictly positive (convergence toward, never finite arrival). Reifying one biased guide (`finger = 14.0` vs balanced mean `10.0` across `m = 5`) raises structural error monotonically from `0.0000` at raft posture (`g = 0`) to `3.5556` at `g = 40` (88.9% capture). |
| 2 | Rulings drift & interpretive override | `rulings_drift.csv` (76 rows) | With aligned peak `W₀ = 20, κ = 8, c_work = 12, p = 1, c_ijt = 1`: at drift rate `v = 1.0`, frozen ruling fit drops from `+20.0` at `τ = 0` to `-268.0` at `τ = 6.0` as informal workarounds climb from `0%` to `96.0%` (`workaround_fit = 8.48`). Active interpretive override holds steady at `open_override_fit = 11.0`, strictly beating both frozen rulings and informal workarounds past moderate drift. |
| 3 | Classical *rukhṣah* threshold | `rukhsah.csv` (53 rows) | With fixed `w_din = 2, bonus = 2`, raising the *nafs*-to-*dīn* weight ratio from `0.5` to `2.5` shifts the excess-hardship threshold for triggering the classical exemption (*rukhṣah*) smoothly from `excess_burden > 4.0` down to `excess_burden > 0.8`. At the canonical classical witness (`w_din = 2, w_nafs = 3`, ratio `1.5`), healthy resident (`excess = 0`) fasts (`adv = -4`), while sick (`excess = 4, adv = +8`) and traveller (`excess = 3, adv = +5`) defer; *qaṣr* travel prayer reproduces resident 4 *rakʿāt* vs. travel 2 *rakʿāt*. |
| 4 | *Taʿamei ha-mitzvot* exposed-definition risk | `taamei.csv` (52 rows) | At `exposed_risk = 0` ("Solomon's inference", *Sanhedrin* 21b), an agent always perceives positive override gain `+compliance_cost` (`+2, +4, +6`), while true net gain turns strictly negative as soon as `unexposed_risk > compliance_cost` (e.g., at `compliance_cost = 6, unexposed_risk = 8`, perceived gain is `+6.0` vs true gain `-2.0`, exact hidden gap `8.0`). |
