# Political Economy Sweep Results (`pe` CLI)

Generated directly from `pe sweep all --out rust/political-economy/sweeps` and
plotted by `rust/political-economy/scripts/plot_sweeps.py`. Every underlying exact
evaluator (`pe eval <game>`) matches the Lean 4 golden export
(`tests/golden/political_economy_ref.json`, 51 cases across all 11 modules plus
`honour_repeated`) with exact rational equality and `< 1e-12` floating-point agreement.
All empirical identifications below remain **CONJECTURE**.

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
| 9 | Debt as a code layer | `debt.csv` (30 rows) | With `g = 8, κ = 1, δ = 0.5, cReset = 18, H = 40`, never resetting drops average welfare to `-1.75`; periodic clean-slate jubilees peak at `T* = √72 ≈ 8.485` (`W = +4.00` at `T ∈ {8, 9}`), while resetting every period (`T = 1`) collapses welfare to `-10.00`. Paired enforcement welfare (`M = 9, c = 1`) peaks uniquely at `s* = 2.0` (`W = 4.00`). | `09_debt_jubilee_optimum.svg` |
| 10 | History as a stack of code layers | `history.csv` (33 rows) | With `obs = L = 0.85, cBull = 6, army = 1, S = 10`, virtual credit beats bullion at low violence (`v = 0.1`) for `q ≤ 0.2` (`+1.50` to `+0.20`), flipping to bullion for `q ≥ 0.3` (`-0.45` to `-5.00`) and everywhere at `v ≥ 0.4`. Reflexive equilibrium branches double per performative layer (`1 → 2 → 4 → 8 → 16` across depths `0..4`). On Graeber's 5 eras (**CONJECTURE**), the base model fits Eras 1–4 and explicitly misfits Era 5 (Post-1971), which flips to virtual credit once the stacked institutional clearing layer (`inst_coverage = 0.9`) is active. | `10_history_regime_stack.svg` |
| 11 | Voluntary signal vs enforced rule | `signal.csv` (45 rows) | At `ΔI = 5, S = 4`, insulated types (`λ ≤ 0.6`) voluntarily signal (`W = +3.0` at `λ = 0.2`) while exposed types (`λ ≥ 0.8`) opt out at `W = 0.0`. Under a universal mandate, separation vanishes (`pooling`) and net welfare drops linearly with exposure (`-1.0` at `λ = 0.2` to `-10.0` at `λ = 2.0` and `-15.0` at `λ = 3.0`), creating a `+13.0` luxury-belief welfare gap at `(λ_H = 0.2, λ_L = 2.0)`. | `11_voluntary_vs_mandated_signal.svg` |

## Part 2 Module 2 Upgrade Note (`honour_repeated`)

Universal theorems quantifying over all interaction histories, strategies, third-party
belief hierarchies, and finite rule lists live in `HonourCulture.lean`. In `pe eval
honour_repeated`, at `L = r = 0.8, D = 10, η = 0.7, cH = 2, sPen = 4, V_rep = 10`, zero
third-party visibility (`v = 0`) fails to sustain an honour equilibrium (`margin = -4.60`),
while visibility above `v* = 0.46` (e.g., `v = 0.8`, `margin = +3.40`) sustains it; strong
state enforcement (`L = r = 1, sPen = 8`) eliminates the equilibrium (`margin = -11.0`).

## Figures

![Module 1: Monopoly on violence](figures/01_monopoly_violence_delta.svg)
![Module 2: Honour versus rule culture](figures/02_honour_threshold.svg)
![Module 3: Weapons versus badges](figures/03_weapons_irreversibility.svg)
![Module 4: Scapegoat under debt stress](figures/04_scapegoat_debt_stress.svg)
![Module 5: Costly signalling as political religion](figures/05_religion_race_overshoot.svg)
![Module 6: Rules and the good](figures/06_rules_interior_good.svg)
![Module 7: Authority gradient and learner](figures/07_authority_gradient_trap.svg)
![Module 8: The layered stack](figures/08_layered_stack_dominance.svg)
![Module 9: Debt as a code layer](figures/09_debt_jubilee_optimum.svg)
![Module 10: History as a stack of code layers](figures/10_history_regime_stack.svg)
![Module 11: Voluntary signal versus enforced rule](figures/11_voluntary_vs_mandated_signal.svg)
