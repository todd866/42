# Decisions: error management, frugal heuristics and scoring

Lean library `lean/Anthro/Decisions/` (aggregator `lean/Anthro/Decisions.lean`, namespace
`Unification.Anthro.Decisions`). It extends `Unification.Anthro.ErrorManagement` from
`nine-fourths`, which already proves the Haselton–Buss threshold, its likelihood-ratio form,
the cost-optimality of the threshold rule and the Goldstein–Gigerenzer `n = N - 1`
comparison. Nothing here re-proves those; they are listed under "Imported" below.

Every declaration has standard axioms only (`propext`, `Classical.choice`, `Quot.sound`;
`ttb_eq_gt_of_first` uses `propext` alone). No `sorry`, `native_decide` or added axioms.

Labels: PROVED (the Lean statement is the sentence), PROVED-WEAKER, CONDITIONAL, DEFINITION,
ILLUSTRATION, NAMED PREMISE, THESIS, BRIDGE (a published result, stated faithfully and proved
here). Citations marked [verify] have not been checked against the source text.

## Sources

- M. G. Haselton, D. M. Buss (2000), *Error management theory: A new perspective on biases in
  cross-sex mind reading*, Journal of Personality and Social Psychology 78(1), 81–91.
- D. M. Green, J. A. Swets (1966), *Signal Detection Theory and Psychophysics*, Wiley [verify edition].
- N. A. Macmillan, C. D. Creelman, *Detection Theory: A User's Guide* [verify edition] (the bias index `c`).
- L. Martignon, U. Hoffrage (2002), *Fast, frugal, and fit: Simple heuristics for paired
  comparison*, Theory and Decision 52, 29–71 [verify theorem numbering].
- D. G. Goldstein, G. Gigerenzer (2002), *Models of ecological rationality: The recognition
  heuristic*, Psychological Review 109(1), 75–90.
- D. Blackwell (1953), *Equivalent comparisons of experiments*, Annals of Mathematical
  Statistics 24, 265–272 [verify that the partition case is stated there in this form].

## 1. Error management in Gaussian signal detection (`ErrorManagementSDT.lean`)

Imported, not re-proved: `emt_act_optimal_iff`, `emtThreshold_eq_half_iff`,
`emtThreshold_lt_half_iff`, `emt_likelihood_ratio_threshold` (act iff the likelihood ratio is
at least cost ratio times prior odds of absence), `emt_rule_minimizes_expectedCost`,
`accuracy_misclassifies_emt_optimum` (needs positive cue mass between the two thresholds; with
none, the two rules make the same choices and no error-rate difference is measured).

| Declaration | Statement in words | Label |
|---|---|---|
| `lrCriterion`, `criterionShift` | Cost ratio times prior odds of absence; optimal criterion minus the midpoint of the two means. | DEFINITION |
| `gaussian_likelihood_ratio` | For equal-variance Gaussians the likelihood ratio is `exp((μ₁ − μ₀)(x − (μ₀ + μ₁)/2)/v)`. | PROVED |
| `sdt_optimal_criterion` | Acting minimises expected cost iff `x ≥ (μ₀ + μ₁)/2 + v·log((cFP/cFN)((1 − π)/π))/(μ₁ − μ₀)`. | PROVED (BRIDGE: Haselton & Buss 2000 threshold on the Green & Swets observation axis) |
| `criterionShift_eq_zero_iff` | The optimal criterion is at the midpoint iff `cFP(1 − π) = cFN π`. | PROVED |
| `criterionShift_neg_iff` | The optimal criterion is below the midpoint (more "present" responses) iff `cFP(1 − π) < cFN π`. | PROVED |
| `equal_prior_biased_iff_costs_differ` | With equal priors, the cost-optimal judge has a nonzero criterion shift iff `cFP ≠ cFN`, and the shift is toward false positives iff `cFP < cFN`. | PROVED |

Reading the shift as the bias index `c` relies on the equal-variance identity `c = criterion −
midpoint` (in SD units when `v = 1`); that identity is cited [verify], not proved here.

## 2. Take-the-best and weighted linear rules (`TakeTheBest.lean`)

| Declaration | Statement in words | Label |
|---|---|---|
| `ttb` | Take-the-best on ordered binary cues: the first discriminating cue decides; `eq` if none. Uses no weights. | DEFINITION |
| `score`, `linearRule` | Weighted additive score; the linear rule compares scores. | DEFINITION |
| `Noncompensatory` | Each weight strictly exceeds the sum of all later weights. | DEFINITION |
| `ttb_eq_gt_of_first` | If profiles agree before cue `i` and cue `i` is positive for `a` and negative for `b`, take-the-best chooses `a`. | PROVED |
| `Noncompensatory.pos` | Non-compensatory weights are positive. | PROVED |
| `linear_eq_ttb_of_noncompensatory` | With non-compensatory weights the linear rule and take-the-best return the same verdict on every pair of binary profiles, ties included. | PROVED (BRIDGE: Martignon & Hoffrage 2002) |
| `noncompensatory_of_linear_eq_ttb` | A linear rule that agrees with take-the-best on every pair has non-compensatory weights (witness: cue `i` alone against all cues after `i`). | PROVED (extension; not claimed for the source) |
| `linear_eq_ttb_iff` | A weighted linear rule reproduces take-the-best on every pair iff its weights are non-compensatory. | PROVED |

## 3. Recognition heuristic (`LessIsMore.lean`)

Imported: `recognitionAccuracy` (upstream writes the closed form as a definition),
`less_is_more_at_N_minus_one`, `less_is_more_iff` (the `n = N − 1` comparison),
`less_is_more_continuous_optimum`.

| Declaration | Statement in words | Label |
|---|---|---|
| `pairCorrect`, `pairAverage` | Success probability on an ordered pair (α one recognised, 1/2 neither, β both); its average over all ordered pairs of distinct objects. | DEFINITION |
| `pairAverage_eq_recognitionAccuracy` | For every recognised set `S` of size `n`, the pair average equals `(2n(N−n)α + (N−n)(N−n−1)/2 + n(n−1)β)/(N(N−1))`. The formula is derived from the model. | PROVED (BRIDGE: Goldstein & Gigerenzer 2002) |
| `accuracy_step` | `f(n+1) − f(n) = (2α(N − 2n − 1) − (N − n − 1) + 2βn)/(N(N−1))`. | PROVED |
| `accuracy_monotone_iff` | For `N ≥ 2`, accuracy is nondecreasing in `n` on `0..N` iff `1/2 ≤ α` and `α ≤ β`. | PROVED |
| `less_is_more_iff_of_valid_recognition` | If `1/2 ≤ α`, accuracy is not nondecreasing in `n` iff `β < α`. | PROVED |
| `exists_beats_full_iff` | Some `n < N` strictly beats full recognition iff `β < α` or `β < 1/2`. | PROVED |

Exact condition: Goldstein and Gigerenzer state the less-is-more condition as `α > β`
[verify wording]; that is exact under `1/2 ≤ α`. Without it, accuracy is also non-monotone
when `α < 1/2`, and partial recognition beats full recognition whenever `β < 1/2`
(at `n = 0` the guess gets `1/2`).

## 4. The scoring gap (`ScoringGap.lean`)

States are vectors of a real inner-product space `V` (any dimension); the payoff is linear,
`⟪c, x⟫` (not an expectation: the Lean has no probability here); the score is `σ(P x)` for a
continuous linear readout `P : V → W` and score `σ : W → ℝ`; the feasible set is the closed
unit ball.

| Declaration | Statement in words | Label |
|---|---|---|
| `Feasible`, `scoreVector` | The unit ball; the Riesz vector of `σ ∘ P`. | DEFINITION |
| `maximiser_eq` | On the unit ball `⟪c, ·⟫` (`c ≠ 0`) has exactly one maximiser, `c/‖c‖`. | PROVED |
| `scoring_gap_iff` | For nonzero payoff vector `c` and score vector `a`: every payoff maximiser has strictly lower score and strictly higher payoff than every score maximiser iff `c` is not a positive multiple of `a`. | PROVED |
| `gap_values` | The payoff maximiser scores `⟪a, c⟫/‖c‖` and earns `‖c‖`; the score maximiser scores `‖a‖` and earns `⟪c, a⟫/‖a‖`. | PROVED |
| `readout_scoring_gap` | For every readout `P` and score `σ` with `σ ∘ P ≠ 0`: if the payoff reads a direction the readout discards (`P k = 0`, `⟪c, k⟫ ≠ 0`), every payoff maximiser has strictly lower score and strictly higher payoff than every score maximiser. | PROVED |
| `scoring_gap_exists_of_ker` | For every readout with a nonzero kernel vector `k` and every nonzero score through it, the payoff `σ(P x) + ⟪k, x⟫` produces the gap; the payoff maximiser's score is exactly `‖a‖²/‖a + k‖ < ‖a‖`. | PROVED |
| `no_gap_of_positive_multiple` | If the payoff is a positive multiple of the score, every payoff maximiser is a score maximiser. | PROVED |

Upstream `Unification.Alignment.Readout.projection_goodhart` is one numerical instance on
`ℕ × ℕ`; these results cover every readout and every score.

## 5. One decision rule at two resolutions (`TwoResolutions.lean`)

Finite states with weights `μ`, finite actions, loss `L`; a record `r : Ω → R`; a coarser
record `g ∘ r`. No sign conditions on `μ` or `L`.

| Declaration | Statement in words | Label |
|---|---|---|
| `cellCost`, `cellMin`, `bayesRisk`, `mergeGap` | Weighted loss of an action on a record cell; its minimum; the summed minima; the loss from merging the fine cells of one coarse cell. | DEFINITION |
| `bayesRisk_le_coarsen` | A record never has higher Bayes risk than any coarsening of it. | PROVED (BRIDGE: Blackwell 1953, partition case [verify]) |
| `coarsen_gap_eq` | The risk gap equals the sum over coarse cells of the merge gaps. | PROVED |
| `bayesRisk_lt_coarsen_iff` | The coarse record does strictly worse iff some coarse cell contains no action that is optimal in every fine cell it merges. | PROVED |
| Fast and slow judgement are the same expected-loss minimiser on records of different resolution. | — | THESIS |

## Not done

- An expected-payoff version of the scoring gap (payoff as an expectation over a
  distribution of states) is not stated; the payoff here is linear in the state.
- The bias index `c` is identified with `criterionShift` by citation, not by a proof through
  the inverse normal CDF.
