# Decisions: error management, frugal heuristics and scoring

Lean library `lean/Anthro/Decisions/` (aggregator `lean/Anthro/Decisions.lean`, namespace
`Unification.Anthro.Decisions`). It extends `Unification.Anthro.ErrorManagement` from
`nine-fourths`, which already proves the Haselton–Buss threshold, its likelihood-ratio form,
the cost-optimality of the threshold rule and the Goldstein–Gigerenzer `n = N − 1`
comparison. Nothing here re-proves those; they are listed under "Imported" below.

Every declaration uses only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`;
`ttb_eq_gt_of_first` uses `propext` alone). There is no `sorry`, no `native_decide` and no
added axiom.

Each declaration carries one label. PROVED means the Lean statement is the sentence and the
result is not taken from a source. BRIDGE means a published result, stated faithfully and
proved here. DEFINITION and THESIS have their usual meaning. Citations marked [verify] have
not been checked against the source text.

## Sources

- **[HB00]** M. G. Haselton, D. M. Buss (2000), *Error management theory: A new perspective on
  biases in cross-sex mind reading*, Journal of Personality and Social Psychology 78(1), 81–91.
- **[GS66]** D. M. Green, J. A. Swets (1966), *Signal Detection Theory and Psychophysics*,
  Wiley [verify edition].
- **[MC]** N. A. Macmillan, C. D. Creelman, *Detection Theory: A User's Guide* [verify edition]
  (the bias index `c`).
- **[MH02]** L. Martignon, U. Hoffrage (2002), *Fast, frugal, and fit: Simple heuristics for
  paired comparison*, Theory and Decision 52, 29–71 [verify theorem numbering].
- **[GG02]** D. G. Goldstein, G. Gigerenzer (2002), *Models of ecological rationality: The
  recognition heuristic*, Psychological Review 109(1), 75–90.
- **[B53]** D. Blackwell (1953), *Equivalent comparisons of experiments*, Annals of Mathematical
  Statistics 24, 265–272 [verify].

## 1. Error management in Gaussian signal detection (`ErrorManagementSDT.lean`)

Imported from upstream, not re-proved here:
- `emt_act_optimal_iff`, `emtThreshold_eq_half_iff`, `emtThreshold_lt_half_iff`;
- `emt_likelihood_ratio_threshold`: act iff the likelihood ratio is at least the cost ratio
  times the prior odds of absence;
- `emt_rule_minimizes_expectedCost`;
- `accuracy_misclassifies_emt_optimum`: it assumes positive cue mass strictly between the two
  posterior thresholds.

| Declaration | Statement in words | Label | Source |
|---|---|---|---|
| `lrCriterion`, `criterionShift` | Cost ratio times the prior odds of absence; the optimal criterion minus the midpoint of the two means. | DEFINITION | — |
| `gaussian_likelihood_ratio` | For equal-variance Gaussians the likelihood ratio is `exp((μ₁ − μ₀)(x − (μ₀ + μ₁)/2)/v)`. | PROVED | — |
| `sdt_optimal_criterion` | The posterior of presence is at least the EMT threshold `emtThreshold cFP cFN` iff `x ≥ (μ₀ + μ₁)/2 + v·log((cFP/cFN)((1 − π)/π))/(μ₁ − μ₀)`. With the imported `emt_act_optimal_iff` this reads: acting has expected cost at most that of not acting iff that inequality holds. | BRIDGE | HB00 threshold on the GS66 axis |
| `criterionShift_eq_zero_iff` | The optimal criterion is at the midpoint iff `cFP(1 − π) = cFN π`. | PROVED | — |
| `criterionShift_neg_iff` | `criterionShift < 0` iff `cFP(1 − π) < cFN π`. | PROVED | — |
| `equal_prior_biased_iff_costs_differ` | With `π = 1/2`, `criterionShift ≠ 0` iff `cFP ≠ cFN`, and `criterionShift < 0` iff `cFP < cFN`. | PROVED | — |

Reading the shift as the bias index `c` of [MC] relies on the equal-variance identity
`c = criterion − midpoint` (in SD units when `v = 1`). That identity is cited [verify], not
proved here.

## 2. Take-the-best and weighted linear rules (`TakeTheBest.lean`)

| Declaration | Statement in words | Label | Source |
|---|---|---|---|
| `ttb` | Take-the-best on ordered binary cues: the first discriminating cue decides, and the result is `eq` if no cue discriminates. It uses no weights. | DEFINITION | MH02 |
| `score`, `linearRule` | The weighted additive score; the linear rule compares scores. | DEFINITION | MH02 |
| `Noncompensatory` | Each weight strictly exceeds the sum of all later weights. | DEFINITION | MH02 |
| `ttb_eq_gt_of_first` | If two profiles agree before cue `i`, and cue `i` is positive for `a` and negative for `b`, take-the-best chooses `a`. | PROVED | — |
| `Noncompensatory.pos` | Non-compensatory weights are positive. | PROVED | — |
| `linear_eq_ttb_of_noncompensatory` | With non-compensatory weights the linear rule and take-the-best give the same verdict on every pair of binary profiles, ties included. | BRIDGE | MH02 |
| `noncompensatory_of_linear_eq_ttb` | A linear rule that agrees with take-the-best on every pair has non-compensatory weights. The witness pair is cue `i` alone against all cues after `i`. | PROVED | extension, not claimed for MH02 |
| `linear_eq_ttb_iff` | A weighted linear rule reproduces take-the-best on every pair iff its weights are non-compensatory. | PROVED | — |

## 3. Recognition heuristic (`LessIsMore.lean`)

Imported from upstream:
- `recognitionAccuracy`: upstream writes the closed form as a definition;
- `less_is_more_at_N_minus_one` and `less_is_more_iff`: the `n = N − 1` comparison;
- `less_is_more_continuous_optimum`.

| Declaration | Statement in words | Label | Source |
|---|---|---|---|
| `pairCorrect`, `pairAverage` | The success probability on an ordered pair (α if one is recognised, 1/2 if neither, β if both), and its average over all ordered pairs of distinct objects. | DEFINITION | GG02 |
| `pairAverage_eq_recognitionAccuracy` | For every recognised set `S` of size `n`, the pair average equals `(2n(N−n)α + (N−n)(N−n−1)/2 + n(n−1)β)/(N(N−1))`. The formula is derived from the model. | BRIDGE | GG02 |
| `accuracy_step` | `f(n+1) − f(n) = (2α(N − 2n − 1) − (N − n − 1) + 2βn)/(N(N−1))`. | PROVED | — |
| `accuracy_monotone_iff` | For `N ≥ 2`, accuracy is nondecreasing in `n` on `0..N` iff `1/2 ≤ α` and `α ≤ β`. | PROVED | — |
| `less_is_more_iff_of_valid_recognition` | If `1/2 ≤ α`, accuracy fails to be nondecreasing in `n` iff `β < α`. | PROVED | — |
| `exists_beats_full_iff` | Some `n < N` strictly beats full recognition iff `β < α` or `β < 1/2`. | PROVED | — |

The exact condition proved: [GG02] state the less-is-more condition as `α > β` [verify
wording], which is exact when `1/2 ≤ α`. Without that assumption, accuracy is also
non-monotone whenever `α < 1/2`. Partial recognition beats full recognition whenever
`β < 1/2`, because at `n = 0` the agent guesses and scores `1/2`.

## 4. The scoring gap (`ScoringGap.lean`)

States are vectors of a real inner-product space `V` of any dimension. The readout rows
assume `V` is complete (a Hilbert space), because they use Riesz representation. The payoff
is linear, `⟪c, x⟫`. It is not an expectation: the Lean has no probability here. The score is
`σ(P x)` for a continuous linear readout `P : V → W` and score `σ : W → ℝ`. The feasible set
is the closed unit ball.

| Declaration | Statement in words | Label | Source |
|---|---|---|---|
| `Feasible`, `scoreVector` | The unit ball, and the Riesz vector of `σ ∘ P` (Hilbert space). | DEFINITION | — |
| `maximiser_eq` | On the unit ball, `⟪c, ·⟫` with `c ≠ 0` has exactly one maximiser, `c/‖c‖`. | PROVED | — |
| `scoring_gap_iff` | Take a nonzero payoff vector `c` and score vector `a`. Every payoff maximiser has strictly lower score and strictly higher payoff than every score maximiser iff `c` is not a positive multiple of `a`. | PROVED | — |
| `gap_values` | The payoff maximiser scores `⟪a, c⟫/‖c‖` and earns `‖c‖`; the score maximiser scores `‖a‖` and earns `⟪c, a⟫/‖a‖`. | PROVED | — |
| `no_gap_of_positive_multiple` | If the payoff is a positive multiple of the score, every payoff maximiser is a score maximiser. | PROVED | — |
| `readout_scoring_gap` | Hilbert space; every readout `P` and score `σ` with `σ ∘ P ≠ 0`. If the payoff reads a direction the readout discards (`P k = 0`, `⟪c, k⟫ ≠ 0`), every payoff maximiser has strictly lower score and strictly higher payoff than every score maximiser. | PROVED | — |
| `scoring_gap_exists_of_ker` | Hilbert space; every readout with a nonzero kernel vector `k`, and every nonzero score through it. For the payoff `σ(P x) + ⟪k, x⟫`, the maximisers are exhibited (`c/‖c‖` for payoff, `a/‖a‖` for score) and the gap holds for all maximisers. The payoff maximiser's score is exactly `‖a‖²/‖a + k‖ < ‖a‖`. | PROVED | — |

Upstream `Unification.Alignment.Readout.projection_goodhart` is one numerical instance on
`ℕ × ℕ` (the numerical step is `feasible_step_is_projection`, `(0,5)` against `(3,0)`). Here
every continuous linear readout with a nontrivial kernel, and every nonzero continuous
linear score through it, admits the payoff `σ(P x) + ⟪k, x⟫` (`P k = 0`, `k ≠ 0`) with the
stated gap, and a payoff that is a positive multiple of the score has none. An injective
readout has no such `k`.

## 5. One decision rule at two resolutions (`TwoResolutions.lean`)

The setting has finite states with weights `μ`, finite actions and a loss `L`. A record is
`r : Ω → R`, and a coarser record is `g ∘ r`. There are no sign conditions on `μ` or `L`.
"Resolution" here means the fineness of the record. It is not the character/trajectory
distinction of `Signalling.ByResolution`. For squared error the analogous monotonicity is
`Swarm.Readout.refinement_lowers_withinVar`.

| Declaration | Statement in words | Label | Source |
|---|---|---|---|
| `cellCost`, `cellMin`, `bayesRisk`, `mergeGap` | The weighted loss of an action on a record cell; its minimum; the sum of the minima; the loss from merging the fine cells of one coarse cell. | DEFINITION | — |
| `bayesRisk_le_coarsen` | For one weighted loss (`μ` unrestricted in sign or sum), a record never has higher Bayes risk than a deterministic coarsening `g ∘ r` of it. This is the easy deterministic case of the setting of B53 [verify]: no stochastic garbling, no converse; it is not Blackwell's equivalence theorem. | PROVED | — |
| `cellMin_coarsen` | The coarse cell's minimum is the minimum over actions of the summed fine-cell costs. | PROVED | — |
| `coarsen_gap_eq` | The risk gap equals the sum over coarse cells of `mergeGap`, a minimum of sums minus a sum of minima. | PROVED | — |
| `bayesRisk_lt_coarsen_iff` | The coarse record does strictly worse iff some coarse cell contains no action that is optimal in every fine cell it merges. | PROVED | — |
| (prose only) | Fast and slow judgement are the same weighted-loss minimiser run on records of different resolution. | THESIS | — |

## Not done

- The scoring gap is not stated for expected payoff, that is, payoff as an expectation over
  a distribution of states. Here the payoff is linear in the state.
- `criterionShift` is identified with the bias index `c` by citation only. There is no proof
  through the inverse normal CDF.
- Root `Anthro` (with the new import line) was not built locally; only `Anthro.Decisions` and
  its modules were built.
