# Political Economy Sweep Results (`pe` CLI)

Generated directly from `pe sweep all --out rust/political-economy/sweeps` and
plotted by `rust/political-economy/scripts/plot_sweeps.py`. Every underlying exact
evaluator (`pe eval <game>`) matches the Lean 4 golden export
(`tests/golden/political_economy_ref.json`, 34 cases across all 8 modules) with exact
rational equality and `< 1e-12` floating-point agreement. All empirical identifications
below remain **CONJECTURE**.

## Summary of Sweep Outputs

| # | Game | CSV (`sweeps/`) | Key Quantitative Finding from Sweep | Figure (`figures/`) |
|---|---|---|---|---|
| 1 | Monopoly on violence | `monopoly.csv` (66 rows) | Across 100 individuals (`demand = 1000`, `v_lower_avg = 1.40`, `κ = 1.25`, parity `κ·v_lower = 1.75`), removing full state share relocates `1250` units to lower tiers; violence changes by `+1500` at `v_state = 0.25` (pacifying state), `0` at `v_state = 1.75`, and `-1000` at `v_state = 2.75` (predatory state). | `01_monopoly_violence_delta.svg` |
| 2 | Honour vs rule culture | `honour.csv` (198 rows) | Holding individual identity fixed (`D = 10, cH = 2, sPen = 4, η = 0.85`), raising weakness cost `cW` from `2` to `12` shifts the reliability threshold `r*` at `L = 0.6` from `0.7321` to `0.9709` (and at `L = 1.0` from `0.5125` to `0.6423`). The same individual flips across the grid (166 honour cells, 32 rule cells). | `02_honour_threshold.svg` |
| 3 | Weapons vs badges | `weapons.csv` (66 rows) | Separating window width `(1 - ρ)(cL - cH)` shrinks linearly from `6.0` at irreversible bone limit `ρ = 0` to `0.0` at full retraction `ρ = 1` (separation breaks at `ρ = 0.4`, where width drops to `3.6` and `w_gap = 6.0` exits `(2.4, 6.0)`). Against a somatic deficit of `4.0`, badge-coordinated coalition support overrides the weapon cue once coalition size reaches `4` (`margin = +0.5`). | `03_weapons_irreversibility.svg` |
| 4 | Scapegoat under debt stress | `scapegoat.csv` (65 rows) | Increasing badge visibility from `0.2` to `1.0` lowers the debt-stress violence trigger `σ*` five-fold from `5.625` to `1.125`. At `σ = 4.0`, the opaque actual ledger stays negative (`-2.48`) while visible misattributed cells (`vis ≥ 0.4`, `actual_ledger_share = 0`) trigger positive attacker payoff (`+0.38` to `+2.30`), inflicting harm `10.0` with `0.0` actual debt relief. | `04_scapegoat_debt_stress.svg` |
| 5 | Costly signalling as religion | `religion.csv` (37 rows) | With `M = 9, c = 1`, net code welfare peaks uniquely at the interior optimum `s* = 2.0` (`W = 4.0`, inside the free-rider screening window `(1, 3)`). Constant-step escalation (`Δ = 0.25`) overshoots past round 8, falls to `3.75` at `s = 3.0`, hits `0.0` at `s = 8.0` (round 32), and turns strictly negative (`-0.90` at `s = 9.0`). | `05_religion_race_overshoot.svg` |
| 6 | Rules and the good | `rules.csv` (105 rows) | On `B = 10, k = 2`, both single-axis boundaries collapse identically at `θ = 0.5` (`W(0) = W(10) = -50.0`) while the interior optimum achieves `W(5.0) = +25.0`. As conditions shift `θ ∈ {0.20, 0.35, 0.50, 0.65, 0.80}`, the unique interior optimum moves linearly through `a* ∈ {3.0, 4.0, 5.0, 6.0, 7.0}`. | `06_rules_interior_good.svg` |
| 7 | Authority gradient & learner | `authority.csv` (45 rows) | Across `m = 4` cuts (`mean = 10.0`, biased authority cut `y_0 = 14.0`, `δ = 4.0`, `sampleVar = 16.0`), attractor structural bias grows monotonically with gradient `g`: `0.000` at `g = 0`, `2.000` at `g = 4`, `3.200` at `g = 16`, and `3.765` at `g = 64` (94.1% capture). At `n = 64` inferences, single-cut MSE stays trapped at `16.250` (`≥ δ² = 16`) whereas balanced-cut MSE falls to `0.0625`. | `07_authority_gradient_trap.svg` |
| 8 | The layered stack | `stack.csv` (30 rows) | At the eGFR **CONJECTURE** slice (`within_var = 180`, `between_var = 20`, `q = 0.2`, `e_low = 0.25`, `cFP = 100`, `cFN = 150`), the layered stack at `e_app = 0.05` achieves combined loss `185.5` (FP verdict cost `4.0`), strictly beating both censoring (`205.5`) and unconnected low-D verdicts (`207.5`, FP verdict cost `20.0`). | `08_layered_stack_dominance.svg` |

## Figures

![Module 1: Monopoly on violence](figures/01_monopoly_violence_delta.svg)
![Module 2: Honour versus rule culture](figures/02_honour_threshold.svg)
![Module 3: Weapons versus badges](figures/03_weapons_irreversibility.svg)
![Module 4: Scapegoat under debt stress](figures/04_scapegoat_debt_stress.svg)
![Module 5: Costly signalling as political religion](figures/05_religion_race_overshoot.svg)
![Module 6: Rules and the good](figures/06_rules_interior_good.svg)
![Module 7: Authority gradient and learner](figures/07_authority_gradient_trap.svg)
![Module 8: The layered stack](figures/08_layered_stack_dominance.svg)
