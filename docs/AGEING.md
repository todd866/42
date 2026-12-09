# The evolution of ageing: force of selection, pleiotropy, soma and menopause, in Lean 4

Models in [`lean/Anthro/Ageing/`](../lean/Anthro/Ageing/) (aggregator `Anthro.Ageing`). The
modules cover the declining force of natural selection on mortality with age, antagonistic
pleiotropy between early fecundity and late survival, the disposable soma, and menopause as
stopping own reproduction to help grandchildren. All concern human populations. Each model
is stated with its assumptions. Interpretations are **THESIS** and are kept out of theorem
statements.

Related work: §§1, 2 and 4 build on `Anthro.LifeHistory.EulerLotka`,
`Anthro.LifeHistory.ForceOfSelection` and `Anthro.LifeHistory.Grandmother` (see
[`LIFE_HISTORY.md`](LIFE_HISTORY.md)). Those modules already prove Hamilton's sensitivity of
`r` to log survival (`hasDerivAt_root_perturb`), that the force is non-increasing and zero
once no fecundity remains (`force_antitone`, `force_eq_zero_of`), survival-against-survival
pleiotropy, the fecundity form of Medawar's argument, and the grandmother trade-off. They are
reused here and not counted again. `FortyTwo.Bridge.Ageing` treats a different subject, the
physiology of ageing and lagging biomarkers.

All theorems depend only on `[propext, Classical.choice, Quot.sound]`; no `sorry`, `admit`,
`native_decide` or custom axioms (24 theorems checked with `#print axioms`). Citations marked
[verify] have not been checked against the source for volume, page or exact wording.

Status legend as in [`LIFE_HISTORY.md`](LIFE_HISTORY.md). Each row carries one label:
**PROVED**, **PROVED-WEAKER**, **CONDITIONAL**, **DEFINITION**, **ILLUSTRATION**,
**NAMED PREMISE**, **THESIS**, **BRIDGE**. Classical results are labelled BRIDGE only where
the model is faithful to the source.

---

## 1. The declining force of selection — `Anthro.Ageing.Hamilton`

Medawar 1952, *An unsolved problem of biology*, H. K. Lewis [verify]; Hamilton 1966, *The
moulding of senescence by natural selection*, Journal of Theoretical Biology 12, 12–45
[verify].

**Model (DEFINITION).** Discrete Euler–Lotka setting of `ForceOfSelection`: index `x` is age
`x + 1`, survivorship `l x = ∏_{k ≤ x} p k`, net maternity `m x = l x b x`, root `r`.
Raising the mortality hazard at transition `j` by `δ` multiplies `p j` by `e^{-δ}`, hence
`m x` by `e^{-δ}` for every `x ≥ j`. `T = ∑ₓ (x+1) m x e^{-r(x+1)}` is the generation-time sum
and `force m j` the discounted net fecundity from `j` on divided by `T`.

| Declaration | Statement in words | Label | Source |
|---|---|---|---|
| `hasDerivAt_root_mortality` | Admissible `m`: raising mortality at transition `j` changes `r` at rate `−force m j` | PROVED | — |
| `tailDisc_eq_lotka` | No net fecundity before `j`: the discounted tail from `j` is the whole Euler–Lotka sum | PROVED (helper) | — |
| `force_before_first` | No net fecundity before `j`: `force m j = 1/T` | PROVED | — |
| `force_strict_drop` | `j ≤ x < k`, `m x > 0`: `force m k < force m j` | PROVED | — |
| `hamilton_bridge` | Fecundity zero before `α` and after `ω`: `∂r/∂μ_j = −force m j`; the force is `1/T` for `j ≤ α`, non-increasing in `j`, and zero for `j > ω` | BRIDGE | Hamilton 1966 |

Hamilton's gradient `∂r/∂μ` is negative: raising mortality lowers fitness. The statements
are about its magnitude, the force. It is flat at `1/T` through the pre-reproductive ages,
falls strictly across every age that carries reproduction, and is zero after the last.

THESIS (not proved): senescence in people is in large part the accumulated result of this
weakening. Late-acting harmful effects meet little selection, so they are not removed.

---

## 2. Antagonistic pleiotropy — `Anthro.Ageing.Pleiotropy`

Williams 1957, *Pleiotropy, natural selection, and the evolution of senescence*, Evolution
11, 398–411 [verify]; Hamilton 1966 as above.

**Model (DEFINITION).** Survival probabilities `p ≥ 0` and fecundity `b ≥ 0` by age index. An
allele raises fecundity at index `a₁` by `Δ₁ ≥ 0` and cuts survival at a later transition
`a₂ > a₁` by the proportion `0 ≤ Δ₂ < 1`: `p a₂` becomes `(1 − Δ₂) p a₂`. An absolute cut `δ`
in `p a₂` is the proportion `Δ₂ = δ / p a₂`. The allele spreads iff the mutant schedule has
the larger Euler–Lotka root.

| Declaration | Statement in words | Label | Source |
|---|---|---|---|
| `survivorship_scale` | Scaling `p j` by `s` scales survivorship from index `j` on by `s` | PROVED | — |
| `mutant` | Mutant net maternity from the modified `p` and `b` | DEFINITION | — |
| `mutant_apply` | Pointwise: `m x + [x = a₁] Δ₁ l x − [x ≥ a₂] Δ₂ m x` | PROVED (helper) | — |
| `survivorship_nonneg` | `p ≥ 0` gives `l ≥ 0` | PROVED (helper) | — |
| `mutant_admissible` | The mutant schedule is admissible (derived, not assumed) | PROVED | — |
| `pleiotropy_iff` | The allele raises `r` iff `Δ₂ ∑_{x ≥ a₂} m x e^{-r(x+1)} < Δ₁ l(a₁) e^{-r(a₁+1)}` | PROVED | — |
| `pleiotropy_iff_force` | Equivalently `Δ₂ · force(a₂) · T < Δ₁ · l(a₁) e^{-r(a₁+1)}` | PROVED | — |
| `late_cost_free` | Survival cut after the last net fecundity: the allele spreads iff `Δ₁ l(a₁) > 0` | PROVED | — |

The condition is exact for finite effects, not a first-order approximation. The late loss is
weighted by `force(a₂) · T`, Hamilton's force at `a₂` (the proved sensitivity of `r` to
survival there) times the discounted tail `T`. The early gain is weighted by the discounted
survivorship `l(a₁) e^{-r(a₁+1)}`.

---

## 3. The disposable soma — `Anthro.Ageing.Soma`

Kirkwood 1977, *Evolution of ageing*, Nature 270, 301–304 [verify]; Kirkwood & Rose 1991,
*Evolution of senescence: late survival sacrificed for reproduction*, Philosophical
Transactions of the Royal Society B 332, 15–24 [verify].

**Model (DEFINITION).** A fraction `m ∈ [0, 1]` of energy goes to maintenance and repair,
`1 − m` to reproduction at rate `1 − m`. Death comes at constant hazard `μ + d(m)`:
extrinsic mortality `μ` plus intrinsic damage `d(m)`. Lifetime reproduction is
`F(m) = (1 − m)/(μ + d(m))`. A repair level `m₀ ∈ (0, 1]` is one with `d = 0` on `[m₀, 1]`.

| Declaration | Statement in words | Label | Source |
|---|---|---|---|
| `fit` | `(1 − m)/(μ + d(m))` | DEFINITION | — |
| `IsOpt` | `m` maximises `fit` on `[0, 1]` | DEFINITION | — |
| `exists_optimal` | `d` continuous and `μ + d > 0` on `[0, 1]`: an optimum exists | PROVED | — |
| `optimal_lt_one` | `μ + d(0) > 0`: every optimum has `m* < 1` | PROVED | — |
| `optimal_lt_repair` | `μ > 0`, repair level `m₀`, `d` with left derivative `d′` at `m₀` and `−d′ · (1 − m₀) < μ`: every optimum has `m* < m₀` | PROVED | — |
| `optimal_antitone` | `μ_L < μ_H`, `μ_L + d > 0` on `[0, 1]`: every optimum under `μ_H` is at most every optimum under `μ_L` | PROVED | — |
| `foc` | Interior optimum, `d` differentiable there: `μ + d(m) + (1 − m) d′(m) = 0` | PROVED (helper) | — |
| `optimal_strictAnti` | In addition the `μ_L` optimum is interior with `d` differentiable there: the `μ_H` optimum is strictly lower | PROVED | — |

`optimal_lt_one` is the weak form. It holds even with no extrinsic mortality, because full
maintenance leaves nothing for reproduction. Kirkwood's claim is `optimal_lt_repair`: repair
stops short of the level that would remove intrinsic damage, provided extrinsic mortality
exceeds the product `−d′ · (1 − m₀)` of the left derivative of damage at `m₀` with the
residual reproduction `1 − m₀`. The derivative is taken from the left, so damage may reach zero
at a kink. With slope `d′ < 0` there the condition `−d′ · (1 − m₀) < μ` is a real restriction, and `μ > 0`
alone is not enough. When damage fades smoothly (`d′ = 0`) it reduces to `μ > 0`. `optimal_antitone` is a
monotone comparative static: investment in repair does not fall as extrinsic mortality
falls, and it uses only `μ + d > 0`. `optimal_strictAnti` makes it strict at an interior
optimum: the first-order condition pins `μ` down, so one `m` cannot be optimal for two
mortality levels.

THESIS (not proved): human lifespans lengthened where extrinsic mortality fell over
evolutionary time, and the body's repair is tuned to a world with more accidents, violence
and infection than many people now face.

---

## 4. Menopause and grandmothering — `Anthro.Ageing.Menopause`

Williams 1957 as above; Hawkes, O'Connell, Blurton Jones, Alvarez & Charnov 1998,
*Grandmothering, menopause, and the evolution of human life histories*, PNAS 95, 1336–1339
[verify]; Rogers 1993, *Why menopause?*, Evolutionary Ecology 7, 406–420 [verify].

**Model (DEFINITION).** Own net maternity `m`, admissible, root `r`. Stopping own reproduction
at index `A` forgoes `m x` for `x ≥ A`. Help then adds grandchild births `g ≥ 0`.
Relatedness to own offspring is `R_o > 0`, to grandchildren `R_g ≥ 0` (conventionally `1/2`
and `1/4`). The inclusive schedule is `Grandmother.inclusiveSchedule` with ratio `R_g/R_o`.
Some own births are assumed to come before `A`.

NAMED PREMISE (from `Anthro.LifeHistory.Grandmother`): the growth rate of the
relatedness-weighted schedule measures the selective value of stopping (Hamilton 1966;
Charlesworth & Charnov 1981, *Kin selection in age-structured populations*, Journal of
Theoretical Biology 88, 103–119 [verify]). It is not derived here.

| Declaration | Statement in words | Label | Source |
|---|---|---|---|
| `stopLoss` | `m x` for `x ≥ A`, else 0 | DEFINITION | — |
| `helpDisc` | `G = ∑ₓ g x e^{-r(x+1)}` | DEFINITION | — |
| `stoppingCost_eq_force` | Discounted own births forgone by stopping at `A` equal `force(A) · T` | PROVED | — |
| `incl_admissible` | The inclusive schedule after stopping is admissible | PROVED (helper) | — |
| `menopause_iff` | Stopping at `A` raises the inclusive growth rate iff `R_o ∑_{x ≥ A} m x e^{-r(x+1)} < R_g G` | CONDITIONAL | — |
| `menopause_iff_force` | Equivalently `R_o · force(A) · T < R_g · G` | CONDITIONAL | — |
| `menopause_half_quarter` | At `R_o = 1/2`, `R_g = 1/4`: stopping pays iff `G` exceeds twice the discounted own births forgone | ILLUSTRATION | — |
| `later_stop_pays` | If stopping at `A` pays, stopping at any `A′ ≥ A` with help of at least the same discounted value also pays | CONDITIONAL | — |

The cost of stopping is the force of selection at the stopping age, scaled by `T`. Because
the force declines, the set of stopping ages that pay is closed upwards, provided the help
gained is held fixed. With grandchildren half as related as children, help must deliver more
than twice the discounted births it replaces.

THESIS (not proved): human menopause was favoured because late own births, carrying little
weight under a declining force and growing risk to mother and child, were worth less than
the help an older woman gives her daughters' children.

---

## Where this runs counter to the program's ontology

What the source gets right: the force of selection on a trait does fall with age, because
a deleterious effect late in life is felt by fewer carriers and weighs less in the growth
rate; Medawar, Williams, Hamilton and Kirkwood all state this, and the Lean statements
reproduce the exact finite-effect versions. Trade-offs between early and late performance
are real, and so is the idea that repair costs energy that could have gone to reproduction.

Where it runs counter. (i) The models are built on one scalar, the growth rate `r` of a
life table, and treat survival, fecundity and repair investment as low-dimensional schedules
(vectors `p`, `b`, a single fraction `m`). A body is a high-dimensional system whose
survival is a coarse record of many coupled repair, damage and immune processes; reading
`d(m)` as one damage function is a low-dimensional proxy. The proved comparative statics
bind the proxy, and whether they transfer to the high-dimensional system is THESIS.
(ii) The schedules are indexed by whole years on a clock, in discrete age classes.
Physiological time is not clocked this way; the discretisation is a modelling choice, not a
finding. (iii) Mortality is a constant-hazard background plus a damage term; natural
variation between individuals in damage and repair is averaged away rather than modelled.
(iv) Selection is read as acting through `r` alone, which assumes a stable age distribution
at equilibrium growth; frequency dependence and cultural transmission of help are outside
the model. (v) Menopause is stated as one woman's trade between own births and help to
grandchildren, with relatedness as fixed weights; the weights are inputs, not derived from
the structure of kin networks.

None of this makes the theorems false. It limits what they show: exact results for stated
schedules, not a mechanism of ageing.

---

## Counts

| Module | Theorems | Definitions |
|---|---|---|
| `Hamilton` | 5 | 0 |
| `Pleiotropy` | 7 | 1 |
| `Soma` | 6 | 2 |
| `Menopause` | 6 | 2 |

Theorem counts include helper lemmas. Labels on the rows of this document: BRIDGE 1, PROVED 14,
PROVED (helper) 5, CONDITIONAL 3, ILLUSTRATION 1, DEFINITION 5, plus three THESIS paragraphs.
