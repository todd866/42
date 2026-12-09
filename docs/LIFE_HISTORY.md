# Life history and kin selection in Lean 4

Classical results of human evolutionary biology, stated over finite populations, finite
schedules and real numbers, in [`lean/Anthro/LifeHistory/`](../lean/Anthro/LifeHistory/)
(aggregator `Anthro.LifeHistory`). These are **BRIDGE** results: textbook theorems stated
faithfully and proved, so that later modules can build on them. None of them carries the
programme's own thesis; they are the classical layer it starts from.

All declarations in this library (sections 2–8) depend only on `[propext, Classical.choice, Quot.sound]`; no `sorry`,
`admit`, `native_decide` or custom axioms. Citations marked [verify] have not been checked
against the source for volume, page or exact wording.

Status legend: **PROVED** (the Lean statement is the claim), **PROVED-WEAKER** (what is
missing is stated), **CONDITIONAL** (named premises listed), **DEFINITION**, **ILLUSTRATION**,
**NAMED PREMISE**, **THESIS**, **BRIDGE** (a named classical result, stated faithfully and
machine-checked, here or upstream). Each row carries exactly one label.

---

## 1. The Price equation (upstream, not restated; no new Lean)

The exact finite-population Price equation and its two-level form are already proved in the
upstream dependency `nine-fourths` (`Unification.Anthro.Price`), over a finite population `s`
with frequency weights `q ≥ 0`, `∑ q = 1`. This library imports them and does not duplicate
them.

| Declaration | Statement in words | Label | Source |
|---|---|---|---|
| `Unification.Anthro.Price.price_equation` | `w̄ · Δz̄ = Cov(w, z) + E[w (z' − z)]`, for `w̄ ≠ 0` | BRIDGE | Price 1970, *Selection and covariance*, Nature 227, 520–521 |
| `Unification.Anthro.Price.price_equation_div` | `Δz̄ = Cov(w, z)/w̄ + E[w (z' − z)]/w̄` | BRIDGE | Price 1970 |
| `Unification.Anthro.Price.law_of_total_covariance` | `Cov(w, z) = Cov_G(W, Z) + E_G[Cov_g(w, z)]` for a partition into groups (law of total covariance) | BRIDGE | Price 1972, *Extension of covariance selection mathematics*, Ann. Hum. Genet. 35, 485–490 [verify] |
| `Unification.Anthro.Price.multilevel_price_recursive` | `w̄ Δz̄ = Cov_G(W, Z) + E_G[W_g ΔZ_g]`: between-group covariance plus the group-weighted mean of within-group weighted change (recursive form) | BRIDGE | Price 1972 [verify]; Okasha 2006, *Evolution and the Levels of Selection* |
| `Unification.Anthro.Price.multilevel_price_expanded` | `w̄ Δz̄ = Cov_G(W, Z) + E_G[Cov_g(w, z)] + E[w (z' − z)]` (between-group + within-group + transmission) | BRIDGE | Price 1972 [verify]; Okasha 2006 |
| `Unification.Anthro.Price.hamilton_rule_from_price` | Group-structured Hamilton's rule under *linear* fitness `w = w₀ − c z + b Z_group`: `Δz̄ > 0 ↔ c < r b` with `r = Var_G(Z)/Var(z)`, assuming no transmission change (`z' = z`), `w̄ > 0` and `Var(z) > 0` | BRIDGE (special linear model; §2 gives the regression form) | Hamilton 1975 [verify]; Okasha 2006 |

Groups enter only as cells of a partition of individuals; individuals are the agents.

---

## 2. Hamilton's rule with regression-defined cost, benefit and relatedness — `Anthro.LifeHistory.Hamilton`

Setting: finite population `s`, frequency weights `q` (`q ≥ 0`, `∑ q = 1`); fitness `w`,
own genetic value `g`, offspring genetic value `g'`, and a partner predictor `y`.
Cost and benefit are least-squares partial regression coefficients: `c = −β₁`, `b = β₂`
where `w ≈ a + β₁ g + β₂ y`. Least squares is the definition (minimum of the weighted squared
residual sum); the normal equations are derived from it, and solutions are exhibited.

**The assumptions of the genotypic rule, exactly:** (i) `q` are frequencies; (ii) `(a, β₁, β₂)`
is a least-squares fit of `w` on own genetic value `g` and partner genetic value `y`;
(iii) `w̄ > 0`; (iv) `Var(g) > 0`; (v) no transmission bias, `E[w (g' − g)] = 0`.
Nothing is assumed about linearity of fitness, additivity, weak selection or constancy of
`b` and `c`: the rule is an exact one-generation identity, and `b`, `c` are whatever the
regression returns for this population.

| Declaration | Statement in words | Label | Source |
|---|---|---|---|
| `residual`, `sse`, `IsLeastSquares`, `NormalEquations` | Residual of `w ≈ a + β₁x + β₂y`; weighted squared-residual sum; minimiser over all triples; the three normal equations | DEFINITION | standard |
| `isLeastSquares_iff_normalEquations` | For non-negative weights, a triple minimises the squared-residual sum iff it satisfies the normal equations | PROVED | standard (Gauss) |
| `normalEquations_cramer` | If `Var x · Var y − Cov(x, y)² ≠ 0`, the Cramer coefficients satisfy the normal equations | PROVED | standard |
| `isLeastSquares_cramer` | If `Var x · Var y − Cov(x, y)² ≠ 0`, a least-squares fit exists (so the least-squares hypothesis below is satisfiable) | PROVED | standard |
| `wCov_regression_decomp` | If the residual is uncorrelated with `g`, `Cov(w, g) = β₁ Cov(x, g) + β₂ Cov(y, g)` | PROVED | Queller 1992 [verify] |
| `wCov_residual_left_eq_zero` | For a least-squares fit, the residual is uncorrelated with the first predictor (derived, not assumed) | PROVED | standard |
| `relatedness` | Regression relatedness `r = Cov(y, g)/Var(g)` | DEFINITION | Hamilton 1972 [verify]; Michod & Hamilton 1980, *Coefficients of relatedness in sociobiology*, Nature 288, 694–697 [verify] |
| `hamilton_genotypic_identity` | For any least-squares fit, `w̄ Δḡ = Var(g) (r b − c) + E[w (g' − g)]` (needs `w̄ ≠ 0`, `Var g ≠ 0`) | BRIDGE | Queller 1992, *A general model for kin selection*, Evolution 46, 376–380 [verify]; Hamilton 1964; Price 1970 |
| `hamilton_genotypic` | Under assumptions (i)–(v): mean genetic value rises iff `r b > c` | BRIDGE | Queller 1992 [verify]; Hamilton 1964, *The genetical evolution of social behaviour I–II*, J. Theor. Biol. 7, 1–52 |
| `hamilton_rb_sub_c_independent_of_fit` | `r b − c` is the same for every least-squares fit (so the rule does not depend on which fit is chosen when the design is collinear) | PROVED | — |
| `hamilton_phenotypic` | Phenotypic predictors `x, y`, any coefficient triple whose residual is uncorrelated with `g` (Queller's least-squares fit is the intended instance), `r = Cov(y, g)/Cov(x, g)`: mean genetic value rises iff `r b > c` | CONDITIONAL | Queller 1992, *Quantitative genetics, inclusive fitness, and group selection*, Am. Nat. 139, 540–558 [verify] |

NAMED PREMISES of `hamilton_phenotypic`: `Cov(residual, g) = 0` (`hres`), which least squares
on phenotypes does not supply; and `Cov(x, g) > 0` (`hxg`). Also `w̄ > 0` and no transmission
bias. It does not assume the fit is least squares at all: any coefficient triple with
`hres` works, which is why `hres` is a premise and not derived.

What this does not show: that `b` and `c` are properties of a behaviour independent of the
population it occurs in, or that the rule predicts change across generations. That is the
substance of the debate between Allen, Nowak & Wilson 2013 (*Limitations of inclusive
fitness*, PNAS 110, 20135–20139 [verify]) and Gardner, West & Wild 2011 (*The genetical
theory of kin selection*, J. Evol. Biol. 24, 1020–1043 [verify]); the identity here is the
part both sides accept.

---

## 3. Fisher's sex-ratio principle — `Anthro.LifeHistory.SexRatio`

Model (DEFINITION, our formalisation of the standard model): each parent has budget `B > 0`;
a son costs `cm > 0`, a daughter `cf > 0`; strategy `x ∈ (0, 1)` is the share of budget
spent on sons. Residents playing `x*` (with `N` parents) give `M` males, `F` females and
`T(x) > 0` births next generation for every strategy `x` (the Lean hypothesis is for all real `x`; only `0 < x < 1` is used). Each birth has one mother and one father, so a male has
`T/M` and a female `T/F` offspring on average. A rare mutant's fitness is its expected
grandchildren, with `M`, `F`, `T` fixed by the resident (rare-mutant approximation).
Stability is Maynard Smith's ESS: every other strategy does strictly worse against the
resident, or equally well and then strictly worse against itself than the resident does.

| Declaration | Statement in words | Label | Source |
|---|---|---|---|
| `Params`, `sons`, `daughters`, `males`, `females`, `grandchildren` | The model above | DEFINITION | Shaw & Mohler 1953, Am. Nat. 87, 337–342 [verify] |
| `IsESS` | Maynard Smith's two-condition ESS on a strategy set | DEFINITION | Maynard Smith & Price 1973, Nature 246, 15–18; Maynard Smith 1982 |
| `grandchildren_eq` | Grandchildren `= (T/N)(x/x* + (1 − x)/(1 − x*))`: costs and budget cancel; fitness depends only on investment shares | PROVED | Shaw & Mohler 1953 [verify] |
| `neutral_against_equal_investment` | Against `x* = 1/2` every mutant has exactly the resident's fitness (so `1/2` is not a strict Nash equilibrium) | PROVED | — |
| `fisher_ess_iff` | Among interior strategies, `x*` is an ESS iff `x* = 1/2`: equal investment in sons and daughters is the unique uninvadable strategy | BRIDGE | Fisher 1930, *The Genetical Theory of Natural Selection*, ch. 6 [verify]; Shaw & Mohler 1953 |
| `sons_fraction_at_equal_investment` | At equal investment the fraction of sons is `cf/(cm + cf)` | PROVED | Fisher 1930 [verify] |
| `equal_numbers_iff_equal_costs` | At equal investment, sons and daughters are equally numerous iff they cost the same | PROVED | — |

Not modelled: local mate competition (Hamilton 1967), local resource competition,
parental condition (Trivers & Willard 1973), sex-differential mortality during parental care,
finite-population and sex-linked inheritance effects. Each of these moves the stable ratio
away from equal investment in the literature; this module says nothing about them.

---

## 4. The Euler–Lotka equation — `Anthro.LifeHistory.EulerLotka`

A finite net-maternity schedule `m : Fin n → ℝ`, with index `x` standing for age `x + 1`
(ages start at one; an age-zero term would be constant in `r`). `m x` is survivorship times
fecundity. The characteristic equation is `∑ₓ m x e^{−r(x+1)} = 1`; `R₀ = ∑ₓ m x`.
This is the discrete form used in demography; Lotka's original is the continuous integral
form, which is not formalised here.

| Declaration | Statement in words | Label | Source |
|---|---|---|---|
| `lotka`, `netReproductiveRate`, `Admissible` | Left side of the equation; `R₀`; non-negative schedule with positive total | DEFINITION | — |
| `lotka_strictAnti` | The left side is strictly decreasing in `r` | PROVED | — |
| `eulerLotka_existsUnique` | An admissible schedule has exactly one real root `r` | BRIDGE | Euler 1760 [verify]; Sharpe & Lotka 1911, Phil. Mag. 21, 435–438 [verify]; Lotka 1907 [verify] |
| `eulerLotka_root_pos_iff`, `eulerLotka_root_zero_iff`, `eulerLotka_root_neg_iff` | The root is positive / zero / negative iff `R₀ > 1` / `= 1` / `< 1` | BRIDGE | standard demography |
| `eulerLotka_root_lt_iff` | For two schedules, the new root exceeds the old iff `∑ₓ (m' − m)ₓ e^{−r(x+1)} > 0` at the old root `r` | PROVED | — |
| `eulerLotka_root_eq_of_eq_on_support` | Schedules `l·b` and `l'·b` with `l = l'` wherever `b ≠ 0` have the same root | PROVED | — |

Existence is by the intermediate value theorem on an explicit interval
`[log(m x₀)/(x₀+1), max 0 (log R₀)]`; no limits at infinity are used.

---

## 5. A grandmother-hypothesis trade-off — `Anthro.LifeHistory.Grandmother`

| Declaration | Statement in words | Label | Source |
|---|---|---|---|
| `postReproductive_survival_neutral` | If own fecundity is zero from age index `A` on (calendar age `A+1`; index `x` is age `x+1`), any change of survivorship from index `A` on leaves the Euler–Lotka growth rate unchanged: post-reproductive survival has no direct demographic value | PROVED | Williams 1957, Evolution 11, 398–411 [verify]; Hamilton 1966 [verify] |
| `inclusiveSchedule` | Own births minus own births forgone, plus kin births attributable to help weighted by relatedness ratio `ρ` | DEFINITION | Rogers 1993, *Why menopause?*, Evol. Ecol. 7, 406–420 [verify] |
| `grandmother_tradeoff` | The growth rate of the inclusive schedule exceeds the baseline iff `∑ₓ lossₓ e^{−r(x+1)} < ρ ∑ₓ gainₓ e^{−r(x+1)}`, discounting at the baseline rate `r`. Here `loss` and `gain` are free schedules; survivorship does not appear | PROVED (as a statement about Euler–Lotka roots; reading it as selective value uses the named premise below) | Hawkes et al. 1998, PNAS 95, 1336–1339 [verify]; Rogers 1993 [verify] |
| `pure_help_raises_growth` | With no forgone births, `ρ > 0`, gains non-negative and positive at some age, the growth rate strictly rises | PROVED (Euler–Lotka statement; selective reading uses the named premise below) | — |
| `survival_extension_tradeoff` | Survivorship explicit: schedule `l x (b x + ρ h x)`, help `h` only from age index `A`, own fecundity zero from index `A` (calendar age `A+1`). Extending survivorship from `A` (`l'`, equal to `l` before `A`) at the price of fecundity `b'` before `A` raises the growth rate iff `∑ₓ l x (b x − b' x) e^{−r(x+1)} < ρ ∑ₓ (l' x − l x) h x e^{−r(x+1)}`: discounted fecundity forgone before `A` is less than the relatedness-weighted help bought by the extra post-reproductive survival | PROVED (Euler–Lotka statement; selective reading uses the named premise below) | Williams 1957 [verify]; Rogers 1993 [verify]; Hawkes et al. 1998 [verify] |

NAMED PREMISE for the *interpretation* of `grandmother_tradeoff`, `pure_help_raises_growth` and
`survival_extension_tradeoff` (it is not a hypothesis of the Lean statements, which are proved facts about Euler–Lotka roots): the growth rate of the
relatedness-weighted schedule measures the selective value of the trait (the demographic
kin-selection approximation of Hamilton 1966 and Charlesworth & Charnov 1981, J. Theor. Biol.
88, 103–119 [verify]). It is not derived here. For grandchildren against own children the
conventional ratio is `ρ = 1/2`.

THESIS (not proved): that grandmothering explains human post-reproductive lifespan. Whether
the discounted gain exceeded the discounted loss in ancestral human populations is an
empirical question; Rogers 1993 [verify] is usually cited as finding the effect too small
under his parameters, and those parameters remain disputed [verify]. The theorem fixes the threshold, not its value.

---

## 6. Two-channel (gene–culture) inheritance — `Anthro.LifeHistory.DualInheritance`

THESIS (not a theorem): genes are the low-dimensional anchor of a high-dimensional self.
The anchor is the unit of heritability, but selection acts on the whole self (the
phenotype), and a large part of that self passes on through culture rather than genes. The
theorems below do not use this claim. They are a one-dimensional finite-population Price
model: the phenotype is one real number per individual, split as `z = g + c`.

Setting: finite population `s`, frequency weights `q`. Individual `i` has fitness `w i`,
genetic value `g i`, cultural value `c i` and phenotype `z = g + c`. Offspring of `i` have
mean genetic value `g' i` and mean cultural value `c' i`. Any phenotype fits this form
with `c := z − g`. The cultural channel must then transmit that residual. Classical
setting: Cavalli-Sforza & Feldman 1981, *Cultural Transmission and Evolution* [verify];
Boyd & Richerson 1985, *Culture and the Evolutionary Process* [verify].

| Declaration | Statement in words | Label | Source |
|---|---|---|---|
| `phenotype`, `culturalResponse` | `z = g + c`; cultural response `R_c = Cov(w, c) + E[w(c' − c)]` | DEFINITION | — |
| `traitChange_add` | `Δz̄ = Δḡ + Δc̄` | PROVED | — |
| `price_two_channel` | `w̄ Δz̄ = Cov(w, g) + Cov(w, c) + E[w(g' − g)] + E[w(c' − c)]`: selection and transmission, each split into a genetic and a cultural part (exact, four terms, no remainder) | PROVED | corollary of Price 1970 |
| `price_two_channel_div` | The same, divided by `w̄`, grouped as genetic change plus cultural change | PROVED | — |
| `phenotype_change_genic_identity` | For any least-squares fit of `w` on own and partner genetic value: `w̄ Δz̄ = Var(g)(r b − c_H) + E[w(g' − g)] + R_c` | PROVED | builds on `hamilton_genotypic_identity` (§2) |
| `genic_prediction_exact_iff` | The gene-level Hamilton quantity (plus genetic transmission) equals `w̄ Δz̄` iff `R_c = 0` | PROVED | — |
| `genic_direction_of_no_cultural_response` | If `R_c = 0`, genetic transmission is faithful, `w̄ > 0` and `Var g > 0`: mean phenotype rises iff `r b > c_H` | PROVED | — |
| `sign_robust_iff` | A term `G` predicts the sign of `G + R` for every value of `G` iff `R = 0` (elementary) | PROVED | — |
| `wCov_residual_phenotype`, `queller_premise_phenotype_iff` | For a least-squares fit on genetic predictors, `Cov(residual, z) = Cov(residual, c)`. So Queller's premise for the phenotype holds iff the residual is uncorrelated with the cultural value | PROVED | Queller 1992 [verify] |
| `wCov_culture_decomp` | `Cov(w, c) = β₁ Cov(g, c) + β₂ Cov(y, c) + Cov(residual, c)`: the part predicted through the genetic regressors plus the part carried by culture alone | PROVED | — |
| `phenotype_hamilton_of_cultural_premise` | For a least-squares fit of `w` on genetic predictors `g, y` (own and partner genetic value), with `Cov(residual, c) = 0`, `Cov(g, z) > 0`, `w̄ > 0` and `E[w(z' − z)] = 0`: mean phenotype rises iff `r_z b > c_H`, with `r_z = Cov(y, z)/Cov(g, z)`. This is not Queller's phenotypic rule, which uses phenotypic predictors and concludes about mean genetic value | CONDITIONAL | — |
| `affineRule` | Cultural rule `c' = v c + o M + δ` (vertical weight `v`, oblique or horizontal weight `o` on a model value `M`, bias `δ`) | DEFINITION | Cavalli-Sforza & Feldman 1981 [verify] |
| `traitChange_affineRule` | Under the affine rule, `Δc̄ = v c̄_w + o M + δ − c̄` (`c̄_w` the fitness-weighted parental mean) | PROVED | — |
| `reversal_iff` | Faithful genes, affine culture: mean phenotype falls iff `v c̄_w + o M + δ < c̄ − Cov(w, g)/w̄` (exact condition on the cultural weights) | PROVED | — |
| `exists_rule_against_genes` | For every population with `w̄ > 0`, every genetic gradient `Cov(w, g) > 0`, every `v`, `δ` and every `o > 0`, some model value `M` makes mean phenotype fall while mean genetic value rises | PROVED | — |
| `prestige_reversal_iff` | Pure oblique copying of the cultural value of index `j` (`v = 0`, `o = 1`, `δ = 0`, `M = c j`; any `j : ι`, not required to be in `s`) reverses the phenotype iff `c j < c̄ − Cov(w, g)/w̄`. Despite the name, this is not a model of prestige (indirect) bias | PROVED | — |
| `linearRule`, `meanStep`, `stationary` | Rule `c' = φ (v c + κ c̄ + p P) + δ` (fidelity `φ`, vertical `v`, conformist `κ`, prestige `p` on model value `P`, bias `δ`); the induced map on the mean; `x* = (φ(vS + pP) + δ)/(1 − φ(1 − p))` | DEFINITION | Boyd & Richerson 1985 [verify] |
| `cultural_mean_update` | The offspring mean under `linearRule` is `meanStep` applied to the parental mean, with selection differential `S = Cov(w, c)/w̄`. Derived from the individual rule | PROVED | — |
| `iterate_closed_form`, `stationary_unique_fixed` | Weights summing to one and `φ(1 − p) ≠ 1`: after `t` generations the mean is `x* + (φ(1 − p))^t (x₀ − x*)`; `x*` is the unique fixed point | CONDITIONAL | — |
| `contraction_of` | `φ, p ∈ [0, 1]` with `φ < 1` or `p > 0` gives `0 ≤ φ(1 − p) < 1` | PROVED | — |
| `tendsto_stationary` | With `v + κ + p = 1`, `φ, p ∈ [0, 1]`, `φ < 1` or `p > 0`, and `S` the same in every generation, the mean cultural value converges to `x*` from any start | CONDITIONAL | — |
| `stationary_eq_model` | Perfect fidelity, no bias, no selection on culture, any `p > 0`: `x* = P`, whatever the vertical and conformist weights | PROVED | — |
| `no_prestige_drift` | Perfect fidelity, `p = 0`, `v + κ = 1`, constant `S`: after `t` generations the mean is `x₀ + t(vS + δ)`. So every start is fixed if `vS + δ = 0`, and there is no fixed point otherwise | CONDITIONAL | — |

NAMED PREMISES:
* `phenotype_hamilton_of_cultural_premise` assumes a least-squares fit on the genetic
  predictors `g, y`, `Cov(residual, c) = 0`, `Cov(g, z) > 0`, `w̄ > 0` and
  `E[w(z' − z)] = 0` (no transmission bias in the phenotype, genetic and cultural channels
  together: `E[w(g' − g)] + E[w(c' − c)] = 0`). By `queller_premise_phenotype_iff` the first
  premise is equivalent to `Cov(residual, z) = 0`. A nonzero `E[w(c' − c)]` breaks the last
  premise only if genetic transmission does not offset it.
* `iterate_closed_form`, `stationary_unique_fixed`, `tendsto_stationary` and
  `no_prestige_drift` treat `S`, the selection differential on culture, as the same in every
  generation (`S = 0` when culture is not under selection). This is a modelling premise.
  In a real population `S` changes as the distribution of `c` changes.

What this shows and what it does not:
* `genic_prediction_exact_iff` is an exact identity. The gene-level quantity *is* the
  phenotypic response iff `R_c = 0`. The *direction* can still agree when `R_c ≠ 0` and has
  the same sign as the genic term. `sign_robust_iff` states the sense in which direction
  requires `R_c = 0`: agreement for every possible genic term.
* `exists_rule_against_genes` lets the model value `M` be any real number, which may lie
  outside the current range of `c` (an innovation, or a model from outside the population).
  `prestige_reversal_iff` gives the condition when the model value is `c j` for an index `j`.
* Genetic transmission is taken as faithful in §6's reversal results (`g' = g`). The
  two-channel identities allow any `g'`.
* Mean phenotype is `ḡ + c̄` (`traitChange_add`). So the stationary cultural mean is the
  stationary phenotypic mean only when the genetic mean is not moving. No separate theorem
  is stated for that.

---

## 7. Senescence: the force of selection, pleiotropy, the Leslie matrix — `Anthro.LifeHistory.ForceOfSelection`, `Anthro.LifeHistory.Leslie`

Setting as in §4: index `x : Fin n` is age `x + 1`, net maternity `m x = l x · b x`.
Survivorship is built from survival probabilities, `l x = ∏_{k ≤ x} p k`. `root m` is the
Euler–Lotka root of an admissible schedule.

THESIS (not proved): this is the formal core of the evolutionary theory of senescence.
Selection cannot see what happens after the force has fallen to zero, and it weighs late
effects less than early ones. So genes with late harms accumulate, or are kept for their
early benefits. Whether human ageing is mostly explained this way is an empirical question.
The theorems fix the weights, not the genetic architecture.

| Declaration | Statement in words | Label | Source |
|---|---|---|---|
| `root`, `survivorship`, `perturb`, `early`, `tailDisc`, `genTime`, `dW`, `force`, `pleio` | Root of an admissible schedule; `∏_{k ≤ x} p k`; schedule multiplied by `e^h` from index `j`; discounted net fecundity before and from `j`; generation-time sum `∑ (x+1) m x e^{−r(x+1)}`; derivative helper; force `= tailDisc / genTime` at the root; survival pleiotropy | DEFINITION | — |
| `root_lt_iff`, `root_le_iff` | Roots compare as `∑ₓ (m' − m)ₓ e^{−r(x+1)}` at the old root | PROVED | — |
| `survivorship_update`, `perturb_survival` | Multiplying `p j` by `e^h` multiplies survivorship from index `j` on by `e^h` | PROVED | — |
| `hasDerivAt_root_perturb` | `dr/dh` at `h = 0`, for log survival at transition `j`, equals `force m j = ∑_{x ≥ j} m x e^{−r(x+1)} / ∑ₓ (x+1) m x e^{−r(x+1)}`. Proved by inverting `h = log((1 − A(r))/B(r))`, with continuity of the root proved directly; no implicit-function theorem is assumed | BRIDGE | Hamilton 1966, *The moulding of senescence by natural selection*, J. Theor. Biol. 12, 12–45 [verify] |
| `hasDerivAt_root_survival` | The same derivative stated for survival probabilities `p` and fecundity `b` | BRIDGE | Hamilton 1966 [verify] |
| `force_antitone` | The force is non-increasing in age | PROVED | Hamilton 1966 [verify] |
| `force_eq_zero_of` | The force is zero from an index after which net fecundity is zero (after the last reproductive age) | PROVED | Hamilton 1966 [verify] |
| `force_pos_iff` | The force is positive iff some net fecundity remains from that index on | PROVED | — |
| `pleiotropy_survival_iff` | Log survival up by `h₁` at transition `j`, down by `h₂` at a later `k`: `r` rises iff `(e^{h₁} − 1) ∑_{j ≤ x < k} m x e^{−r(x+1)} + (e^{h₁−h₂} − 1) ∑_{x ≥ k} m x e^{−r(x+1)} > 0` | PROVED | Williams 1957, Evolution 11, 398–411 [verify] |
| `medawar_survival` | With `h₁ = h₂ = h > 0` the root never falls, at any growth rate, and rises iff some net fecundity lies in `[j, k)`: the late cost is discounted by the smaller force | PROVED | Medawar 1952, *An Unsolved Problem of Biology* [verify]; Williams 1957 [verify] |
| `fecundity_change_iff` | A fecundity change `db` raises `r` iff `∑ₓ l x db x e^{−r(x+1)} > 0` | PROVED | — |
| `survivorship_antitone`, `fecundityWeight_antitone` | With `p ∈ [0, 1]` and `r ≥ 0`, survivorship and the weight `l x e^{−r(x+1)}` are non-increasing in age | PROVED | — |
| `medawar_fecundity` | With `r ≥ 0` and `p ∈ [0, 1]`, a fecundity gain `β` at index `a` and a loss `0 ≤ γ < β` at a later index raise `r` (if `l a > 0`) | PROVED | Medawar 1952 [verify]; Williams 1957 [verify] |
| `leslie`, `surv`, `stableVec` | Leslie matrix (fertilities `F` in row 0, survival `P` on the subdiagonal); `ℓ i = ∏_{k < i} P k`; stable vector `ℓ i λ^{−i}` | DEFINITION | Leslie 1945, Biometrika 33, 183–212 [verify] |
| `leslie_mulVec_stable` | If `λ > 0` solves `∑ⱼ ℓ j F j λ^{−(j+1)} = 1`, then `L v = λ v` for the stable vector | BRIDGE | Leslie 1945 [verify] |
| `leslie_eigen_of_lotka` | With `m j = ℓ j F j` and Euler–Lotka root `r`, `e^r` is an eigenvalue with the stable vector | BRIDGE | Leslie 1945 [verify]; Caswell 2001 [verify] |
| `stableVec_pos` | With all `P k > 0` the stable vector is strictly positive | PROVED | — |
| `eigenvector_eq_stable` | Every eigenvector for an eigenvalue `λ ≠ 0` is `v₀` times the stable vector | PROVED | — |
| `lotka_of_leslie_eigen`, `positive_eigenvalue_unique` | `L v = λ v` with `λ > 0`, `v ≠ 0` implies `lotka m (log λ) = 1`. So for an admissible schedule, `e^r` is the only positive real eigenvalue | PROVED | — |

Not proved: that `e^r` dominates every complex eigenvalue in modulus (Perron–Frobenius;
strict dominance needs the matrix to be primitive). The fecundity Medawar result needs
`r ≥ 0`. With `r < 0` the discount factor grows with age and the weight need not fall. The
survival form `medawar_survival` holds at any `r`.

---

## 8. Offspring size and number — `Anthro.LifeHistory.SmithFretwell`

Model (DEFINITION): budget `R > 0`, offspring size `s > 0`, `R / s` offspring (continuous
approximation), each with fitness `f s`. Parental fitness is `R f(s) / s`.

| Declaration | Statement in words | Label | Source |
|---|---|---|---|
| `parentFitness` | `R f(s) / s` | DEFINITION | Smith & Fretwell 1974, Am. Nat. 108, 499–506 [verify] |
| `optimum_independent_of_budget` | `s*` maximises parental fitness over `s > 0` for budget `R` iff it does for any other positive budget | PROVED | Smith & Fretwell 1974 [verify] |
| `marginal_value_necessary` | At an interior local maximum where `f` is differentiable, `f'(s*) = f(s*)/s*` (the tangent passes through the origin) | BRIDGE | Smith & Fretwell 1974 [verify] |
| `marginal_value_sufficient` | If `f` is concave on `(0, ∞)` and the marginal value condition holds at `s* > 0`, then `s*` maximises parental fitness over all `s > 0` | BRIDGE | Smith & Fretwell 1974 [verify] |

Not modelled: integer brood sizes, a minimum viable size, and sibling-dependent offspring
fitness. Charnov's life-history invariants were not attempted.

---

## Not attempted, or deferred

* Continuous-time Euler–Lotka (`∫ e^{−ra} l(a) b(a) da = 1`): the discrete form was done; the
  integral form needs a dominated-convergence argument for the limits and was not attempted.
* Leslie matrix: `e^r` is shown to be an eigenvalue, and the only positive real one (§7),
  but not shown to dominate the complex spectrum (Perron–Frobenius).
* Charnov's life-history invariants: not attempted.
* Phenotypic Hamilton's rule with the premise `Cov(residual, g) = 0` derived from a model of
  gene expression: not attempted; it remains a named premise.

## Declaration count

| Module | Theorems/lemmas | Definitions |
|---|---:|---:|
| `EulerLotka` | 13 | 3 |
| `Hamilton` | 13 | 5 |
| `SexRatio` | 6 | 7 |
| `Grandmother` | 4 | 1 |
| `DualInheritance` | 26 | 6 |
| `ForceOfSelection` | 26 | 9 |
| `Leslie` | 8 | 3 |
| `SmithFretwell` | 3 | 1 |

Labels on the rows of this document (sections 2–8, this library only): BRIDGE 11, PROVED 44,
CONDITIONAL 8, DEFINITION 12 (rows naming several declarations count once). Section 1 lists 6
upstream BRIDGE rows with no new Lean. Three THESIS statements are in prose (§5, §6, §7).
Labels on the rows of this document (sections 2–6, this library only): BRIDGE 5, PROVED 30,
CONDITIONAL 8, DEFINITION 9 (rows naming several declarations count once). Section 1 lists 6
upstream BRIDGE rows with no new Lean. Two THESIS statements are in prose (§5, §6).
Labels on the rows of this document (sections 2–5, this library only): BRIDGE 5, PROVED 17,
CONDITIONAL 1, DEFINITION 6 (rows naming several declarations count once). Section 1 lists 6
upstream BRIDGE rows with no new Lean. One THESIS is stated in prose (§5).
