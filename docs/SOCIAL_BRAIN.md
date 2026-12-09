# Audit of the Social Brain Hypothesis and the Multilevel-Society Alternative

Lean: `lean/Anthro/SocialBrain/` (aggregator `Anthro.SocialBrain`).
Rust reproduction: `rust/social-brain/` (`cargo test -p social-brain`, `cargo run -p social-brain`).
Open data & provenance: `data/social-brain/` and `data/social-brain/SOURCES.md`.

Because `Anthro.Scaling` (branch `scaling`, commit `86c772e`) and `Anthro.Multilevel` (branch
`multilevel`, commit `3611ea2`) had not yet merged into `origin/main` (`a57f1cf`), both module
trees were imported onto this branch intact so that `Anthro.SocialBrain` compiles and audits
against them directly.

This audit applies the same formal and empirical standard to both the social brain hypothesis
(Dunbar 1992, 1993, 1998; Hill & Dunbar 2003; Zhou et al. 2005) and the multilevel-society
literature (Grueter, Chapais & Zinner 2012; Grueter et al. 2017, 2020; Qi et al. 2014, 2017;
Sterck, Watts & van Schaik 1997; Chapais 2008, 2011). Theorems and reproduced numbers carry
the evaluation.

Labels follow the repository convention: **PROVED** (Lean statement equals the stated claim),
**PROVED-WEAKER** (what is missing is stated), **BRIDGE** (classical mathematical result or
re-exported theorem from another layer of the repository), **CONDITIONAL** (premises listed),
**DEFINITION**, **ILLUSTRATION**, **NAMED PREMISE**, **THESIS**.

---

## 1. Extrapolation and prediction intervals (`Anthro.SocialBrain.Extrapolation`)

Imports `Anthro.Mating.Bateman` (`mean`, `dev`, `S`, `grad`, `resid`, `var_decomp`).

**NAMED PREMISE (classical linear model).** Under independent homoscedastic errors with
variance $\sigma^2$ around a linear conditional mean $\alpha + \beta x$, the variance of
$\hat{y}(x_0) = \sum_{i \in s} w_i(x_0) y_i$ is $\sigma^2 \sum_i w_i(x_0)^2$ and the variance
of a new independent prediction error $Y_0 - \hat{y}(x_0)$ is $\sigma^2 (1 + \sum_i w_i(x_0)^2)$.
The algebraic identities for $w_i(x_0)$ and $\sum_i w_i(x_0)^2$ are proved below; the
distributional assumption (homoscedastic, phylogenetically independent normal errors) is a
named premise that comparative primate data violate due to shared ancestry.

| Declaration | Statement in words | Label | Source / Reuse |
|---|---|---|---|
| `olsIntercept`, `olsPredict`, `sse`, `residVar`, `predWeight`, `leverage`, `predVarFactor`, `meanVar`, `predVar`, `meanHalfWidth`, `predHalfWidth`, `backtransformPoint`, `backtransformLower`, `backtransformUpper` | OLS intercept, point prediction, residual sum of squares, unbiased residual variance $s^2 = \mathrm{SSE}/(n-2)$, linear weights $w_i(x_0)$, leverage $1/n + (x_0-\bar{x})^2/S_{xx}$, prediction variance multiplier, mean and prediction variances/half-widths, and base-$b$ back-transformed endpoints | DEFINITION | Standard OLS; reuses `Anthro.Mating.Bateman` |
| `sum_dev_eq_zero`, `sum_resid_eq_zero`, `ols_resid_eq`, `leverage_pos` | Sample deviations and OLS residuals sum to zero; `y i - (α̂ + β̂ x i) = resid`; leverage is strictly positive on nonempty samples with `S_xx > 0` | PROVED | Finite-sample algebra |
| `ols_pythagorean` | For any line $a + b x$, $\sum (y_i - a - b x_i)^2 = \mathrm{SSE} + n(\bar{y} - a - b\bar{x})^2 + (b - \hat{\beta})^2 S_{xx}$ | BRIDGE | Classical Gauss–Legendre decomposition; reuses `Bateman.var_decomp` |
| `ols_minimises_sse` | $(\hat{\alpha}, \hat{\beta})$ uniquely minimises $\sum (y_i - a - b x_i)^2$ when $S_{xx} > 0$ | PROVED | Follows from `ols_pythagorean` |
| `predWeight_sum`, `predWeight_linear`, `olsPredict_eq_weighted_sum` | $\sum w_i(x_0) = 1$, $\sum w_i(x_0) x_i = x_0$, and $\hat{y}(x_0) = \sum w_i(x_0) y_i$ | PROVED | Linear estimator structure |
| `predWeight_sq_sum` | $\sum w_i(x_0)^2 = 1/n + (x_0 - \bar{x})^2 / S_{xx} = \mathrm{leverage}(x_0)$ | PROVED | Algebraic OLS weight identity (distributional variance link is the NAMED PREMISE above) |
| `pred_error_var_factor` | $1 + \sum w_i(x_0)^2 = 1 + 1/n + (x_0 - \bar{x})^2 / S_{xx}$ | PROVED | Algebraic prediction-error multiplier |
| `predVar_strictMono_sq_dist`, `predHalfWidth_strictMono_sq_dist` | Prediction variance and half-width increase strictly with $(x_0 - \bar{x})^2$ when $S_{xx} > 0$, $s^2 > 0$, $t > 0$ | PROVED | Extrapolation penalty |
| `predHalfWidth_min_at_mean` | Prediction half-width is minimised at $x_0 = \bar{x}$ and strictly larger for every $x_0 \neq \bar{x}$ | PROVED | Corollary of `predHalfWidth_strictMono_sq_dist` |
| `predHalfWidth_gt_meanHalfWidth`, `predHalfWidth_gt_irreducible` | Prediction interval strictly exceeds the mean confidence interval and remains strictly above the irreducible floor $t\sqrt{s^2}$ | PROVED | Individual vs. conditional-mean uncertainty |
| `backtransform_multiplicative` | Back-transforming $[\hat{y}-w, \hat{y}+w]$ gives $[b^{\hat{y}}/b^w, b^{\hat{y}} \cdot b^w]$ with upper-to-lower ratio $(b^w)^2$ | PROVED | Log-scale inversion |
| `backtransform_asymmetric`, `backtransform_upper_arm_gt_lower_arm`, `backtransform_midpoint_gt_point` | Upper arm minus lower arm equals $b^{\hat{y}}(b^{w/2} - b^{-w/2})^2 > 0$ for $b > 1, w > 0$; arithmetic midpoint strictly exceeds $b^{\hat{y}}$ | PROVED | Original-scale asymmetry |
| `golden_ols_check` | Exact rational check on $x = [-1, 0, 1, 2]$, $y = [0, 2, 1, 3]$, $x_0 = 3$, $t = 2$, $b = 2$ (matches `rust/social-brain/src/golden.rs`) | ILLUSTRATION | Shared Lean/Rust golden vector |
| Comparative reading | Extrapolating a primate log–log brain–group-size regression to the human neocortex ratio places the human value far above $\bar{x}$, producing an asymmetric, multi-order-of-magnitude prediction interval that cannot pin down a single group-size constant | THESIS | Lindenfors, Wartel & Lind (2021) |

### Rust empirical reproduction (`rust/social-brain/`)

1. **Published equation check (Dunbar 1992, 1993):**
   $\log_{10}(N) = 0.093 + 3.389 \log_{10}(\mathrm{CR})$ evaluated at the human neocortex ratio
   $\mathrm{CR} = 4.10$ reproduces **$N = 147.82$** (rounded in the literature to 150). Because
   Dunbar (1992) Table 1 is behind a publisher paywall and Lindenfors et al. (2021)'s Dryad
   file endpoint (`doi:10.5061/dryad.ghx3ffbnn`) returned HTTP 401/403, all full interval
   reproductions below use openly licensed CC0 / CC BY 4.0 primary primate datasets documented
   in `data/social-brain/SOURCES.md`.

2. **Open-data neocortex-ratio regressions at $\mathrm{CR}_{\text{human}} = 4.10$ ($\log_{10}(4.10) = 0.6128$):**

| Dataset & scope | $n$ | OLS $\hat{a} + \hat{b}\log_{10}\mathrm{CR}$ | $R^2$ | OLS point | 95% CI (mean) | 95% PI (new obs) | Mult. factor | RMA point | Leverage $h(x_0)$ vs $1/n$ |
|---|---:|---|---:|---:|---|---|---:|---:|---:|
| Stephan CR $\times$ Street/PanTHERIA (all genera) | 37 | $0.2570 + 2.7245\,x$ | 0.722 | **84.4** | $[46.2,\; 154.3]$ | **$[17.3,\; 412.8]$** | $\times 4.89$ | 133.6 | $0.169$ vs $0.027$ |
| Stephan CR $\times$ Street/PanTHERIA (anthropoid genera) | 22 | $-0.0044 + 3.4842\,x$ | 0.509 | **135.1** | $[45.6,\; 400.1]$ | **$[19.8,\; 920.4]$** | $\times 6.81$ | 333.9 | $0.471$ vs $0.045$ |
| Stephan CR $\times$ Powell 2017 (all genera) | 36 | $0.4257 + 2.2386\,x$ | 0.695 | **62.7** | $[36.5,\; 107.9]$ | **$[15.4,\; 255.6]$** | $\times 4.07$ | 96.4 | $0.175$ vs $0.028$ |
| Stephan CR $\times$ Street/PanTHERIA (all species) | 77 | $0.2814 + 2.5475\,x$ | 0.697 | **69.6** | $[47.5,\; 101.9]$ | **$[15.9,\; 304.7]$** | $\times 4.38$ | 109.2 | $0.072$ vs $0.013$ |

3. **Open-data brain-volume + body-mass multiple OLS at human ECV $= 1350\;\text{cc}$, body mass $= 60{,}000\;\text{g}$:**

| Dataset | $n$ | $R^2$ | OLS point | 95% CI (mean) | 95% PI (new obs) | Leverage |
|---|---:|---:|---:|---|---|---:|
| Street et al. 2017 (Isler ECV + BodyMass $\to$ PanTHERIA GS) | 151 | 0.501 | **168.7** | $[87.6,\; 324.7]$ | **$[27.3,\; 1043.3]$** | 0.148 |
| Powell, Isler & Barton 2017 (ECV + BodyMass $\to$ CombiGroupSize) | 215 | 0.395 | **133.6** | $[81.1,\; 220.0]$ | **$[23.5,\; 758.1]$** | 0.090 |

4. **Comparison with Lindenfors, Wartel & Lind (2021, *Biology Letters* 17:20210158, Table 1, CC BY 4.0 `PMC8103230`):**
   Phylogenetic Bayesian estimates ranged from $69.2$ ($[3.8, 292.0]$, $n=71$) to $108.6$
   ($[4.6, 520.0]$, $n=71$) and phylogenetic GLS estimates from $16.4$ ($[2.1, 127.7]$) to
   $42.0$ ($[5.2, 336.3]$). Even *without* phylogenetic inflation (pure non-phylogenetic OLS
   above), the 95% prediction intervals span factors of $16.6\times$ to $46.4\times$
   ($[15.4, 255.6]$ up to $[19.8, 920.4]$), and the upper arm is $4.1\times$ to $6.8\times$
   longer than the lower arm. Point estimates also shift sharply between OLS ($62.7$–$135.1$)
   and RMA ($96.4$–$333.9$), and between all primates and anthropoids.

---

## 2. The flat special case (`Anthro.SocialBrain.FlatSpecialCase`)

Imports `Anthro.Scaling.{FlatBound, Codes, MeasuredFlat}` and
`Anthro.SocialStructure.FissionFusion`.

| Declaration | Statement in words | Label | Source / Reuse |
|---|---|---|---|
| `sustainable_flat_cap_eq_flat_max` | `FissionFusion.maxGroupSize T τ` equals `⌊T/τ⌋₊ + 1`, the exact flat all-pairs cap | DEFINITION (definitional equality, `rfl`) | Reconciles `FissionFusion` and `Scaling.FlatBound` |
| `flat_cap_exceeded_by_hierarchy` | With `⌊T/τ⌋₊ ≥ 3`, flat all-pairs groups are capped at `⌊T/τ⌋₊ + 1`, while every depth `d ≥ 2` `b`-ary hierarchy at widest span `b = ⌊T/τ⌋₊ - 1` is feasible and strictly larger | PROVED | Composes `FlatBound.flat_max` and `tree_beats_flat` |
| `flat_cap_unbounded_by_hierarchy` | With `⌊T/τ⌋₊ ≥ 3`, feasible hierarchies under the same per-person budget `(T, τ)` strictly exceed every target `M` | PROVED | Uses `FlatBound.tree_reaches` |
| `flat_cap_exceeded_by_code` | With code cost `κ ≤ T`, every size `N > ⌊T/τ⌋₊ + 1` fails `FlatFeasible`, succeeds with a universal code, and is feasible iff everyone holds the code and `κ ≤ T` | PROVED | Composes `FlatBound.flat_max`, `Codes.all_code_feasible_iff`, `Codes.beyond_flat_iff` |
| `flat_cap_is_flat_only` | Composite statement: flat cap `⌊T/τ⌋₊ + 1`, arbitrary hierarchy bypass, arbitrary universal-code bypass, and `MeasuredFlat` caveat (a hierarchy on `n+1` persons differs from flat yet gives an identical tie census on `n` sampled pairs) | PROVED | Composes `FlatBound`, `Codes`, `MeasuredFlat` |
| Reading | A time-budget ceiling bounds a flat, all-pairs, code-free personal-tie network, not human society | THESIS | Scope of Dunbar (1993) |

---

## 3. Layer ratios (`Anthro.SocialBrain.LayerAudit`)

Imports `Anthro.Scaling.Layers` and `Anthro.SocialStructure.LayerRatios`.

| Declaration | Statement in words | Label | Source / Reuse |
|---|---|---|---|
| `cumulative_ratio_zero` | At step $k = 0$, the cumulative circle ratio $C_1/C_0$ equals $r + 1$, exceeding the exclusive layer ratio $r$ by exactly $1$ | PROVED | Uses `Layers.cumulative_ratio`, `ratio_eq` |
| `cumulative_ratio_strictAnti` | For $r > 1$, $B > 0$, $\tau_0 > 0$, the cumulative circle ratio $C_{k+1}/C_k = (r^{k+2}-1)/(r^{k+1}-1)$ is strictly decreasing in $k$ | PROVED | Extends `Layers.cumulative_ratio_gt` |
| `cumulative_ratio_never_constant` | No two distinct steps $k_1 \neq k_2$ of the geometric-increment time-budget model share the same cumulative ratio | PROVED | Injectivity of `StrictAnti` |
| `nondecreasing_step_blocks_geometric_layers` | Any sequence with a non-decreasing step $R_k \le R_{k+1}$ cannot match `circle (k+1)/circle k` and `circle (k+2)/circle (k+1)` for any $(B, \tau_0, r)$ with $B > 0, \tau_0 > 0, r > 1$ | PROVED | Obstruction against an exact geometric-increment fit |
| `ratio_three_vs_four_incompatible` | On any population $N > 1$, exact ratio-3 and exact ratio-4 chains cannot coexist, and any chain with ratios $\le 3$ is strictly deeper than any chain with ratios $\ge 4$ | BRIDGE | Re-exports `LayerRatios.no_population_has_exact_ratio_three_and_four`, `depth_ratio_le_three_gt_depth_ratio_ge_four` |
| `golden_cumulative_ratio_three` | At $r = 3$, cumulative ratios for $k = 0..4$ are exactly $4, 13/4, 40/13, 121/40, 364/121$ (matches `rust/social-brain/src/golden.rs`) | ILLUSTRATION | Shared Lean/Rust golden vector |
| `empirical_nonmonotone_step_witness` | Applies `nondecreasing_step_blocks_geometric_layers` to two rounded summary-mean ratios from Zhou et al. (2005), $132.5/42.6 < 566.6/132.5$, showing those two rounded means are inconsistent with an exact geometric-increment fit | ILLUSTRATION | Zhou et al. (2005) Method 1 |

### Recomputed Zhou et al. (2005) layer ratios (`rust/social-brain/`)

From `data/social-brain/zhou2005_layers.csv` (Zhou, Sornette, Hill & Dunbar 2005, Method 1,
$S_0 = 1, S_1 = 4.6, S_2 = 14.3, S_3 = 42.6, S_4 = 132.5, S_5 = 566.6, S_6 = 1728$):

| Transition | $S_i / S_{i-1}$ recomputed | Reported | Exclusive $\Delta_i = S_i - S_{i-1}$ | $\Delta_i / \Delta_{i-1}$ | Geometric-budget $R_{i-1}(r=3)$ |
|---|---:|---:|---:|---:|---:|
| $S_1 / S_0$ (support clique / ego) | 4.600 | 4.58 | 3.6 | — | 4.000 |
| $S_2 / S_1$ (sympathy / support) | 3.109 | 3.12 | 9.7 | 2.694 | 3.250 |
| $S_3 / S_2$ (band / sympathy) | 2.979 | 2.98 | 28.3 | 2.918 | 3.077 |
| $S_4 / S_3$ (cognitive / band) | 3.110 | 3.11 | 89.9 | 3.177 | 3.025 |
| $S_5 / S_4$ (megaband / cognitive) | **4.276** | **4.28** | 434.1 | 4.829 | 3.008 |
| $S_6 / S_5$ (tribe / megaband) | 3.050 | 3.05 | 1161.4 | 2.675 | 3.003 |

The arithmetic mean of the six cumulative ratios is $3.521$ (geometric mean $3.464$; Zhou et
al. report $3.50$ from unrounded means, and $3.20$–$3.3$ from log-periodic spectral peaks). Two
audit points follow directly: (1) under any per-layer time budget with geometric cost decay,
cumulative ratios must decrease strictly from $r + 1$ toward $r$, whereas Zhou et al.'s series
jumps upward at $S_4/S_3$ ($2.979 \to 3.110$) and sharply at $S_5/S_4$ ($3.110 \to 4.276$);
(2) fitting a constant cumulative ratio near $3$ to inner circles conflates cumulative ratios
with exclusive-increment ratios: by `cumulative_ratio_zero` ($C_1/C_0 = r + 1$), the printed
$k = 0$ ratio $S_1/S_0 = 4.60 = r + 1$ corresponds to $r = 3.60$ (a cumulative ratio of
$3.11$ equals $r + 1$ only if $r = 2.11$, and $3.11$ is $S_4/S_3$ rather than $C_1/C_0$ here;
meanwhile $\Delta_2/\Delta_1 = 2.69$ under the ego-inclusive convention, or $2.11$ if
$S_1 = 4.6$ excludes ego). Separately, Hamilton et al. (2007) report a statistical
hunter–gatherer branching-ratio estimate near $4$; that empirical estimate is not an exact
integer chain, whereas `ratio_three_vs_four_incompatible` establishes only the formal
incompatibility of exact constant-ratio-$3$ and exact constant-ratio-$4$ chains on the same
population $N > 1$.

---

## 4. Confounds and identification (`Anthro.SocialBrain.Confounds`)

Imports `Anthro.Mating.Bateman` and `Anthro.SocialBrain.Extrapolation`.

| Declaration | Statement in words | Label | Source / Reuse |
|---|---|---|---|
| `twoPredFit`, `AffinelyCollinearOn` | Two-predictor linear fit $\alpha + \beta_x x_i + \beta_z z_i$; exact affine collinearity $z_i = c + d x_i$ on $s$ | DEFINITION | General linear model |
| `collinear_linear_predictors_indistinguishable` | If $z$ is affinely collinear with $x$ on $s$, any two parameter triples sharing $\alpha + c\beta_z$ and $\beta_x + d\beta_z$ give identical fitted values and SSE on $s$ | PROVED | Exact collinearity |
| `collinear_attribution_nonidentifiable` | Under affine collinearity ($d \neq 0$), assigning 100% of the slope to $x$ and assigning 100% to $z$ yield identical predictions and SSE on $s$ | PROVED | Attribution non-identifiability |
| `dev_of_affinelyCollinear`, `collinear_single_predictor_same_fit` | Affine collinearity scales deviations by $d$; univariate OLS on $x$ alone and on $z$ alone give identical residuals, identical SSE, and identical explained sum of squares $\hat{\beta}^2 S_{xx}$ (identical $R^2$) | PROVED | Identical univariate fit |
| `omitted_variable_bias` | Under $y_i = \alpha + \beta_x x_i + \beta_z z_i + u_i$ with $\sum \mathrm{dev}(x)_i u_i = 0$ and $S_{xx} \neq 0$, univariate OLS recovers $\mathrm{grad}(x, y) = \beta_x + \beta_z\,\mathrm{grad}(x, z)$ | PROVED | Exact omitted-variable bias |
| `spurious_univariate_slope_of_zero_effect` | When $\beta_x = 0$, univariate OLS on $x$ yields a nonzero slope whenever $\beta_z \neq 0$ and $\mathrm{grad}(x, z) \neq 0$ | PROVED | Corollary of `omitted_variable_bias` |
| Primate diet vs. sociality reading | Diet (frugivory) and foraging ecology predict primate brain size as well as or better than social group size under phylogenetic control; whenever an omitted ecological predictor covaries with group size, a univariate brain-on-group-size slope mixes direct and omitted-variable terms (`omitted_variable_bias`) | THESIS | DeCasien, Williams & Higham (2017); Powell, Isler & Barton (2017) |

**Empirical check on Powell, Isler & Barton (2017, `n = 175` species, non-phylogenetic OLS in `rust/social-brain/`):**
On raw species values without phylogenetic correction, body-mass-residualised $\log_{10}(\mathrm{ECV})$
correlates positively with both $\log_{10}(\text{GroupSize})$ ($r = 0.350$) and
$\log_{10}(\%\,\text{Fruit})$ ($r = 0.229$), while the two continuous proxies correlate only
weakly across all primates ($r = 0.075$). In joint non-phylogenetic OLS, both enter positively
($\beta_{\text{GS}} = 0.126, t = 5.79$; $\beta_{\text{Fruit}} = 0.067, t = 3.40$; joint
$R^2 = 0.9375$ vs $0.9332$ social-only and $0.9252$ diet-only). As DeCasien et al. (2017) and
Powell et al. (2017) show, once phylogenetic covariance and dietary-guild / home-range
variables are controlled, the group-size effect weakens or vanishes depending on dataset and
tree. Both the non-phylogenetic survival of both predictors and the phylogenetic reversal point
to the same audit conclusion: observational cross-species correlations cannot cleanly separate
social from ecological drivers of primate brain size.

---

## 5. Symmetric audit of the multilevel-society literature (`Anthro.SocialBrain.MultilevelAudit`)

Imports `Anthro.Multilevel.{BachelorThreat, Infanticide, Socioecology, Aggregation, DeepStructure}`.

| Declaration | Statement in words | Label | Source / Reuse |
|---|---|---|---|
| `constant_risk_no_aggregation` | Under any constant takeover-risk schedule $r(n) = \rho$ in `BachelorThreat.aggregation_gain_iff_general`, no band of $k \ge 2$ units beats solitude ($k = 1$) for $c > 0$ | PROVED | Audits `BachelorThreat` Model A premise |
| `coalition_vs_dilution_divergence` | Holding bachelor strength $(E, e)$ fixed so Model B's optimum stays pinned at `kmin E e`, raising unit value $V$ pushes Model A's optimum `optSize (V ρ / c)` past `kmin E e + M` for every $M$ | PROVED | Audits `BachelorThreat` Model A vs. Model B |
| `band_size_sexual_conflict` | Whenever $V\rho < c k$ and $c_f k < W\iota\rho$ ($k \ge 2$), the female strictly prefers the band of $k$ to solitude while the leader male strictly prefers solitude to the band | PROVED | Audits `Infanticide` + `BachelorThreat` |
| `optSize_eq_of_bracket` | Exact integer evaluation of `optSize R = k` when $(k-1)k < R \le k(k+1)$ | PROVED | Helper on `BachelorThreat.optSize` |
| `seasonality_sign_indeterminate` | Inside `Aggregation.bandCost`, increasing $\sigma: 0 \to 1$ strictly raises `optSize` from $1$ to $3$ (`= 1`, `= 3`, `<`) under nonnegative parameters $(P=1, h=11, c_0=1, m=0)$ and strictly lowers it from $3$ to $1$ (`= 3`, `= 1`, `<`) under nonnegative parameters $(P=12, h=0, c_0=1, m=11)$ | PROVED | Audits `Aggregation` seasonality claim |
| `ecological_class_boundary_sensitivity` | For any $0 < s < n$ and $q > 0$, varying unobserved fighting cost $\kappa > 0$ at fixed $(s, n, q, \delta, Q_B, \kappa_B)$ flips `Socioecology.groupClass` across the nepotistic boundary | PROVED | Audits `Socioecology.sterck_class_by_patch` |
| `unbonded_disperser_no_effect` | Inserting an unbonded disperser `i` (`¬ pop.bonded i`) leaves `DeepStructure.Link` and `DeepStructure.tribe` completely unchanged | PROVED | Audits `DeepStructure` named premise |

### Module-by-module audit of `Anthro.Multilevel` (`docs/MULTILEVEL.md`)

Applying the exact same evidential bar to the seven formalised multilevel hypotheses reveals
that their deductive structure is clean inside each stated model, while their empirical footing
faces comparable identification, premise-dependence, and small-sample problems:

1. **Bachelor threat (`BachelorThreat`; Qi et al. 2014, 2017; Grueter & van Schaik 2010):**
   *Proved inside stated models:* exact aggregation thresholds and integer optima under Model A
   ($\rho / k$ dilution) and Model B (`ReverseDominance` additive coalitions).
   *Weaknesses:* the threshold $c k < V\rho$ relies entirely on the $1/k$ dilution premise
   (`constant_risk_no_aggregation`); Model A and Model B predict arbitrarily divergent optimal
   band sizes as unit value $V$ varies (`coalition_vs_dilution_divergence`); and **no
   comparative dataset tests the slope** — Snyder-Mackler et al. (2014) cover three bands of
   one gelada population, and Qi et al. (2014, 2017) study snub-nosed monkeys (*Rhinopithecus
   roxellana*) at single-species scale.
2. **Infanticide and bodyguard (`Infanticide`; Hrdy 1979; van Schaik & Kappeler 1997; Lukas & Huchard 2014):**
   *Proved inside stated model:* reduces to Model A and the polygyny threshold.
   *Weaknesses:* inherits the same unverified $1/k$ dilution premise, generates strict sexual
   conflict between leader males and females over band formation at any band size $k \ge 2$
   satisfying $V\rho < c k$ and $c_f k < W\iota\rho$ (`band_size_sexual_conflict`), and
   comparative data test only proxy associations (infanticide vs. home-range overlap, not band
   size or bachelor pressure).
3. **Socioecological model (`Socioecology`; Wrangham 1980; Sterck et al. 1997):**
   *Proved inside stated model:* contest threshold $s < n(1 - \kappa/q)$, ideal-free scramble
   equality, and despotic Landau $h = 1$.
   *Weaknesses:* the four-class mapping is a **NAMED PREMISE**, not derived from equilibrium
   behaviour; for every $0 < s < n$, the predicted class flips with the unobserved fighting cost
   $\kappa/q$ (`ecological_class_boundary_sensitivity`); and no public comparative dataset pairs
   usable patch size $s$ with group size $n$, fighting cost $\kappa$, and female dispersal.
4. **Predation and cold / seasonal aggregation (`Aggregation`; Grueter et al. 2012, 2020):**
   *Proved inside stated model:* optimum bracket and forced tiering above `maxGroupSize T τ`.
   *Weaknesses:* the sign of the seasonality effect is **indeterminate** without separately
   measuring huddling benefit $h$ and lean-season foraging cost $m$
   (`seasonality_sign_indeterminate`). Coarse species-level correlations between group size and
   climate (e.g., PanTHERIA) therefore cannot falsify the model.
5. **Patch-driven fission–fusion (`PatchFission`; Aureli et al. 2008; Grueter et al. 2015):**
   *Proved inside stated model:* fission threshold $S < N(1 - \beta/q)$ and badge-favouring
   monotonicity under partition refinement.
   *Weaknesses:* no comparative public dataset pairs party size with patch size across species.
6. **Pair-bond deep structure (`DeepStructure`; Chapais 2008, 2011):**
   *Proved inside stated model:* bonded dispersers merge residence groups into a strictly
   coarser tribe tier on `Unification.Anthro.Nested.MultilevelSociety`.
   *Weaknesses:* the core anthropological claim — that stable pair bonds uniquely enable
   paternal-kin and affinal recognition — is a **NAMED PREMISE** built into `Link`
   (`unbonded_disperser_no_effect`); the formalisation is agnostic to which sex disperses and
   cannot distinguish pair-bond kin recognition from ecological band aggregation using
   association matrices alone.
7. **Small-sample and phylogenetic-extrapolation parity:** Across primates, genuine multilevel
   societies are concentrated in a handful of clades (papionins: geladas, hamadryas baboons;
   Asian colobines: snub-nosed and proboscis monkeys; plus drills/mandrills and some New World
   pitheciids — Grueter et al. 2012, 2017). Generalising mechanisms estimated from one or two
   well-studied populations (e.g., golden snub-nosed monkeys or geladas) to human multilevel
   evolution faces the same small-sample, collinearity (`Confounds.omitted_variable_bias`), and
   cross-clade extrapolation limits audited on the social brain side.

---

## 6. What survives and what does not

### Social brain hypothesis

- **What survives:**
  1. Across non-human primates, log group size and log neocortex ratio (and log brain volume
     controlling for body mass) are positively correlated in bivariate and non-phylogenetic
     cross-species data ($R^2 \approx 0.70$–$0.72$ across 36–37 genera in open datasets;
     $R^2 \approx 0.40$–$0.50$ across 151–215 species using ECV + body mass).
  2. In a strictly flat, all-pairs, code-free personal-tie network with fixed per-period time
     budget $T$ and per-tie cost $\tau$, group size is sharply capped at $\lfloor T/\tau\rfloor + 1$
     (`FlatBound.flat_max`).
  3. Under a per-layer time budget with geometric tie-cost decay $\tau_0 / r^k$, exclusive
     layer increments scale by $r$ and cumulative circle ratios converge asymptotically to $r$
     (`Layers.nested_ratio`).

- **What does not survive:**
  1. **A sharp human group-size constant ($\approx 150$).** The point prediction shifts across
     datasets, taxonomic subsets, and regression estimators ($62.7$–$135.1$ under OLS;
     $96.4$–$333.9$ under RMA; $16.4$–$108.6$ under phylogenetic models in Lindenfors et al.
     2021), and even non-phylogenetic 95% prediction intervals span $16\times$–$46\times$
     ($[15.4, 255.6]$ to $[19.8, 920.4]$), strictly asymmetric toward huge upper bounds
     (`Extrapolation.predHalfWidth_strictMono_sq_dist`, `backtransform_upper_arm_gt_lower_arm`).
  2. **The claim that the time-budget cap limits human society.** Any hierarchy of depth
     $d \ge 2$ (when $\lfloor T/\tau\rfloor \ge 3$) or any affordable universal shared code
     ($\kappa \le T$) exceeds the flat cap without bound under the exact same per-person budget
     (`FlatSpecialCase.flat_cap_is_flat_only`).
  3. **A constant cumulative layer ratio $\approx 3$ derived from a per-layer time budget.**
     Cumulative ratios in a geometric-increment model strictly decrease from $r + 1$ toward $r$
     and are never constant (`LayerAudit.cumulative_ratio_zero`, `cumulative_ratio_never_constant`);
     the two rounded summary-mean ratios $132.5/42.6 \approx 3.11$ and $566.6/132.5 \approx 4.28$
     from Zhou et al. (2005) are inconsistent with an exact geometric-increment time-budget fit
     (`nondecreasing_step_blocks_geometric_layers`, `empirical_nonmonotone_step_witness`).
     Separately, on a single finite population $N > 1$, exact constant-ratio-$3$ and exact
     constant-ratio-$4$ chains cannot both occur (`ratio_three_vs_four_incompatible`, a formal
     obstruction for exact integer chains rather than statistical estimates such as Hamilton et
     al.'s hunter–gatherer ratio near $4$).
  4. **Unconfounded interpretation of a univariate brain-on-group-size slope.**
     Whenever an omitted ecological predictor $z$ (diet, foraging range) has $\beta_z \neq 0$ and
     covaries with $x$, a univariate OLS slope mixes direct and omitted effects via
     $\mathrm{grad}(x, y) = \beta_x + \beta_z\,\mathrm{grad}(x, z)$ under
     $\sum \mathrm{dev}(x)_i u_i = 0$ (`Confounds.omitted_variable_bias`).

### Multilevel-society literature

- **What survives:**
  1. **Structural necessity of tiers above the flat cap:** whenever ecological or demographic
     forces select for aggregations larger than $\lfloor T/\tau\rfloor + 1$, a cohesive flat
     group is infeasible and the population must partition into nested units or adopt shared
     codes (`Aggregation.optimum_needs_tiers`, `FlatVsTiered.tiered_exceeds_flat_cap`,
     `FlatSpecialCase.flat_cap_is_flat_only`).
  2. **Internal deductive coherence of the stated models:** given their explicit cost and risk
     schedules, the bachelor-threat, infanticide-bodyguard, socioecological, fission–fusion,
     and pair-bond kinship models yield exact, sharp threshold inequalities.
  3. **Between-group badge substitution:** refining a population into finer fission parties
     weakly raises out-of-cell encounter rates and preserves or strengthens the payoff advantage
     of reliable category badges (`PatchFission.fission_keeps_badge_favoured`).

- **What does not survive (or remains unproved empirically):**
  1. **Model-independent mechanism predictions:** bachelor-threat aggregation vanishes without
     the assumed $1/k$ dilution schedule (`constant_risk_no_aggregation`), Model A and Model B
     diverge arbitrarily (`coalition_vs_dilution_divergence`), leaders and females can have
     strictly opposite preferences over band formation (`band_size_sexual_conflict`), seasonal
     aggregation has indeterminate sign without separate measurements of $h$ and $m$
     (`seasonality_sign_indeterminate`), and socioecological class boundaries flip with
     unobserved fighting costs $\kappa/q$ (`ecological_class_boundary_sensitivity`).
  2. **Premise-free derivation of human kinship tiers:** Chapais's pair-bond route derives the
     tribe tier only after stipulating pair-bond recognition as a named premise
     (`unbonded_disperser_no_effect`).
  3. **Broad comparative empirical confirmation:** five of the seven formalised multilevel
     hypotheses lack comparative cross-species datasets containing the model's actual variables
     (bachelor pressure, usable patch size, fighting cost, huddling vs. scarcity slopes), and
     extrapolating from a few non-human multilevel clades to human evolution faces the same
     small-sample and omitted-variable constraints (`Confounds.omitted_variable_bias`) as the
     social brain hypothesis.

---

## 7. Where this runs counter to the program's ontology

1. **Flat pairwise time budgets as a ceiling on human society.** The social brain hypothesis
   treats a society as a flat graph in which cohesion requires every pair to maintain a direct
   personal tie within a fixed time budget $T$. In this program's ontology, human societies
   operate across nested partitions and shared low-dimensional codes (roles, badges, titles,
   kin terms, institutions) that let high-dimensional agents coordinate with strangers without
   bilateral tie maintenance (`FlatSpecialCase.flat_cap_is_flat_only`, `Anthro.Codes.CodeSubstitution`).
   Treating $\approx 150$ as a universal cognitive constant mistakes a property of a flat,
   code-free network for a constraint on human social organisation.
2. **Low-dimensional scalar proxies for high-dimensional processes.** Both the social brain
   regression (`neocortex ratio` predicting scalar `mean group size`) and several multilevel
   comparative tests (single dominance index, single climate proxy, scalar patch size) compress
   high-dimensional, continuous, multi-channel social interactions into one- or two-dimensional
   records. As `MeasuredFlat` and `Confounds` show, low-dimensional summaries erase hierarchy
   (`measured_flat`) and conflate collinear drivers (`collinear_attribution_nonidentifiable`).
3. **Static payoff schedules on the multilevel side.** The multilevel models in
   `Anthro.Multilevel` avoid the flat-graph error by treating individuals as actors and bands
   as partitions, yet they still idealise continuous, unclocked social dynamics into static
   one-period payoff schedules (`ρ/k` dilution, fixed scalar costs `c`, `κ`, deterministic link
   sets). Their theorems hold strictly inside those idealisations and are explicitly labelled
   conditional on those named premises.
4. **What each source gets right.** The social brain literature correctly identifies that
   direct bilateral tie maintenance has a finite time cost and therefore a hard cap in flat
   unmediated networks. The multilevel-society literature correctly places individual actors
   inside nested partitions and connects band scale to ecological constraints and category
   badges.

---

## 8. Label counts

Counted per Lean declaration across all 62 declarations in `Anthro.SocialBrain.*` (Sections 1–5):

- **PROVED:** 40
- **BRIDGE:** 2
- **DEFINITION:** 17
- **ILLUSTRATION:** 3

Non-declaration entries outside the 62-declaration total:

- **THESIS:** 3 (interpretation rows in Sections 1, 2, and 4)
- **NAMED PREMISE:** 1 (stated in Section 1 for the classical linear model distributional assumptions)

---

## 9. Sources

Social brain hypothesis, layers, and critiques:

- R. I. M. Dunbar (1992), "Neocortex size as a constraint on group size in primates",
  *Journal of Human Evolution* 22(6):469–493, `doi:10.1016/0047-2484(92)90081-J`.
- R. I. M. Dunbar (1993), "Coevolution of neocortical size, group size and language in humans",
  *Behavioral and Brain Sciences* 16(4):681–694, `doi:10.1017/S0140525X00032325`.
- R. I. M. Dunbar (1998), "The social brain hypothesis", *Evolutionary Anthropology*
  6(5):178–190, `doi:10.1002/(SICI)1520-6505(1998)6:5<178::AID-EVAN5>3.0.CO;2-8`.
- R. A. Hill & R. I. M. Dunbar (2003), "Social network size in humans", *Human Nature*
  14(1):53–72, `doi:10.1007/s12110-003-1016-y`.
- W.-X. Zhou, D. Sornette, R. A. Hill & R. I. M. Dunbar (2005), "Discrete hierarchical
  organization of social group sizes", *Proceedings of the Royal Society B* 272(1561):439–444,
  `doi:10.1098/rspb.2004.2970` (preprint `arXiv:cond-mat/0403299`).
- M. J. Hamilton, B. T. Milne, R. S. Walker, O. Burger & J. H. Brown (2007), "The complex
  structure of hunter–gatherer social networks", *Proceedings of the Royal Society B*
  274(1622):2195–2203, `doi:10.1098/rspb.2007.0564`.
- P. Lindenfors, A. Wartel & J. Lind (2021), "'Dunbar's number' deconstructed",
  *Biology Letters* 17(5):20210158, `doi:10.1098/rsbl.2021.0158` (`PMC8103230`; Dryad
  `doi:10.5061/dryad.ghx3ffbnn`; Figshare Appendix 1 `doi:10.6084/m9.figshare.14519933.v1`).

Comparative primate brain, diet, and group-size datasets:

- H. Stephan, H. Frahm & G. Baron (1981), "New and revised data on volumes of brain structures
  in insectivores and primates", *Folia Primatologica* 35(1):1–29, `doi:10.1159/000155963`.
- K. Isler, E. C. Kirk, J. M. A. Miller, G. A. Albrecht, B. R. Gelvin & R. D. Martin (2008),
  "Endocranial volumes of primate species: scaling analyses using a comprehensive and reliable
  data set", *Journal of Human Evolution* 55(6):967–978, `doi:10.1016/j.jhevol.2008.08.004`.
- K. E. Jones et al. (2009), "PanTHERIA: a species-level database of life history, ecology,
  and geography of extant and recently extinct mammals", *Ecology* 90(9):2648,
  `doi:10.1890/08-1494.1`.
- A. R. DeCasien, S. A. Williams & J. P. Higham (2017), "Primate brain size is predicted by
  diet but not sociality", *Nature Ecology & Evolution* 1:0112, `doi:10.1038/s41559-017-0112`.
- L. E. Powell, K. Isler & R. A. Barton (2017), "Re-evaluating the link between brain size and
  behavioural ecology in primates", *Proceedings of the Royal Society B* 284:20171765,
  `doi:10.1098/rspb.2017.1765` (data Figshare `doi:10.6084/m9.figshare.5480905.v1`, CC BY 4.0).
- V. B. Cowl & S. Shultz (2017), "Large brains and groups associated with high rates of
  agonism in primates", *Behavioral Ecology* 28(3):803–810, `doi:10.1093/beheco/arx041`
  (data Dryad `doi:10.5061/dryad.2nd65`, Zenodo `4942628`, CC0 1.0).
- S. E. Street, A. F. Navarrete, S. M. Reader & K. N. Laland (2017), "Coevolution of cultural
  intelligence, extended life history, sociality, and brain size in primates", *PNAS*
  114(30):7908–7914, `doi:10.1073/pnas.1620734114` (data Dryad `doi:10.5061/dryad.jb22k75`,
  Zenodo `4977385`, CC0 1.0).

Multilevel societies:

- C. C. Grueter, B. Chapais & D. Zinner (2012), "Evolution of multilevel social systems in
  nonhuman primates and humans", *International Journal of Primatology* 33:1002–1037,
  `doi:10.1007/s10764-012-9618-z`.
- C. C. Grueter, X. Qi, B. Li & M. Li (2017), "Multilevel societies", *Current Biology*
  27:R984–R986, `doi:10.1016/j.cub.2017.06.063`.
- C. C. Grueter, X. Qi, D. Zinner, T. Bergman, M. Li, Z. Xiang et al. (2020), "Multilevel
  organisation of animal sociality", *Trends in Ecology & Evolution* 35:834–847,
  `doi:10.1016/j.tree.2020.05.003`.
- X. Qi, P. Garber, W. Ji, Z. Huang, K. Huang, P. Zhang et al. (2014), "Satellite telemetry
  and social modeling offer new insights into the origin of primate multilevel societies",
  *Nature Communications* 5:5296, `doi:10.1038/ncomms6296`.
- X. Qi, K. Huang, G. Fang, C. C. Grueter, D. Dunn, Y. Li et al. (2017), "Male cooperation for
  breeding opportunities contributes to the evolution of multilevel societies", *Proceedings of
  the Royal Society B* 284:20171480, `doi:10.1098/rspb.2017.1480`.
- B. Chapais (2008), *Primeval Kinship: How Pair-Bonding Gave Birth to Human Society*,
  Harvard University Press, `doi:10.4159/9780674029422`.
- B. Chapais (2011), "The deep social structure of humankind", *Science* 331:1276–1277,
  `doi:10.1126/science.1203281`.
- E. H. M. Sterck, D. P. Watts & C. P. van Schaik (1997), "The evolution of female social
  relationships in nonhuman primates", *Behavioral Ecology and Sociobiology* 41:291–309,
  `doi:10.1007/s002650050390`.
- N. Snyder-Mackler, S. C. Alberts & T. J. Bergman (2014), "The socio-genetics of a complex
  society: female gelada relatedness patterns mirror association patterns in a multilevel
  society", *Molecular Ecology* 23:6179–6191, `doi:10.1111/mec.12987` (Dryad
  `doi:10.5061/dryad.d8p5g`).
