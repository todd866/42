# Political Economy in Lean 4 and Rust

Machine-checked formalizations of fourteen multilevel political-economy modules under
`Unification.Anthro.PoliticalEconomy.*` (1,306 declarations, 538 theorems, standard
axioms `[propext, Classical.choice, Quot.sound]` only), paired with an exact rational
and simulation crate in `rust/political-economy` (CLI binary `pe`, 63 Lean-verified
golden vectors). Every module rests on a
five-tier chain of nested partitions of individuals (`individual ≤ unit ≤ band ≤
community ≤ state`, instantiated as `Polity s := Nested.MultilevelSociety s 4` in
`Tiers.lean`). Players are always individuals; groups enter strictly as cells of a
partition parameterized by structural quantities (legitimacy, enforcement reliability,
debt stress, badge visibility, protection), never as identity-group primitives. Every
empirical or historical identification is explicitly labelled **CONJECTURE** both in
prose and via `ClaimStatus.conjecture`.

---

## Shared Foundation (`Tiers.lean`)

`Tiers.lean` defines the five-tier index `Tier`, `ClaimStatus`, and `Polity s :=
Nested.MultilevelSociety s 4`. It proves tier refinement monotonicity (`Polity.tier_mono`),
boundary identification (`Polity.individual_eq_bot`, `Polity.state_eq_top`), antitone
out-of-cell encounter overlap along the hierarchy (`Polity.tier_overlap_antitone`,
reusing `Badge.overlap_antitone_refinement`), and exact individual-to-cell summation
(`Polity.sum_eq_sum_tier_parts`).

---

## Module 1: Monopoly on Violence (`Monopoly.lean`)

Enforcement capacity for each individual can sit at the state tier or across the four
sub-state tiers (`individual`, `unit`, `band`, `community`). Assuming each individual's
enforcement demand `d i` must still be met when state-tier enforcement is removed
(`e' i .state = 0`), `enforcement_conservation`, `enforcement_strict_relocation`,
`embodied_violence_revealed`, and `population_relocation_bound` prove that removing
state enforcement relocates enforcement to lower tiers by at least the removed state
capacity `e i .state` rather than eliminating it. Under normalized lower-tier weights
`w` (`lowerWeightSum w = 1`) and retaliation escalation `κ ≥ 1`, `relocated_meets_demand`,
`total_violence_change_exact`, and `population_violence_change_exact` prove that
realized violence changes by exactly `e i .state * (κ * lowerViolenceRate v w - v .state)`:
realized violence strictly rises iff `v .state < κ * lowerViolenceRate v w`
(`violence_rises_iff`, a violence-saving state monopoly), strictly falls iff
`κ * lowerViolenceRate v w < v .state` (`violence_falls_iff`, a predatory state), and
is invariant at parity (`violence_invariant_at_boundary`), decomposing cleanly by cell
at every tier (`multilevel_violence_tier_decomposition`). **CONJECTURE**
(`weberEliasConjecture`): identifying historical state pacification (Weber 1919; Elias
1939) or predatory collapse with the sign of `κ * lowerViolenceRate v w - v .state` is
an empirical parameterisation.

---

## Module 2: Honour Versus Rule Culture (`HonourCulture.lean`)

An individual facing a dispute of value `D > 0` and weakness-reputation cost `cW ≥ 0`
compares state-deference loss `(1 - L * r) * (D + cW)` against self-help honour loss
`(1 - η) * (D + cW) + cH + r * sPen`, parameterized solely by perceived state
legitimacy `L`, enforcement reliability `r`, deterrence efficacy `η`, conflict cost `cH`,
and state sanction `sPen`. `honour_beats_rule_iff`,
`honour_iff_reliability_below_threshold`, and `honour_iff_legitimacy_below_threshold`
prove the exact thresholds below which honour strictly beats rule-following;
`honour_advantage_strictAnti_legitimacy`, `honour_advantage_strictAnti_reliability`,
`legitimacyThreshold_strictMono_weakness_cost`, and
`reliabilityThreshold_strictMono_weakness_cost` prove that higher weakness costs widen
the honour regime while higher legitimacy or enforcement reliability shrink it. Crucially,
`same_parameters_same_strategy` and `same_individual_flips_under_parameters` prove that
the decisive variable is institutional legitimacy and enforcement rather than identity:
identical parameters force identical strategies across cells, and one fixed individual
flips between honour and rule when `(L, r)` crosses the threshold. **CONJECTURE**
(`honourLiteratureConjecture`): mapping regional or neighbourhood honour norms (Nisbett
& Cohen 1996; Cohen et al. 1996; Anderson 1999; Roth 2009; Weber 1919; Elias 1939) onto
`(L, r, cW, sPen)` is an empirical parameterisation.

**Part 2 Upgrade — Honour as a Predicate, Not a Number:** `HonourCulture.lean` also
rebuilds honour over full finite interaction histories `History Sit`, open-ended
unanticipated affronts `Sit`, and iterated third-party belief hierarchies
`BeliefHierarchy Sit` (`CommonKnowledgeRetaliation B h := ∀ n, B.level n h`). Honour is
the predicate `IsHonourable B h := NoObservedYield h ∧ CommonKnowledgeRetaliation B h`,
and an honour disposition is a total strategy family `Disposition Sit := History Sit →
Sit → Response`. `observed_yield_breaks_honour`, `observed_yield_collapses_canonical_hierarchy`,
`unobserved_event_preserves_canonical_honour`, and `observed_retaliation_preserves_canonical_honour`
prove that a single observed yield collapses every level `n : ℕ` of the belief hierarchy
while unobserved events leave third-party common knowledge intact. Quantified over all
histories, situations, alternative dispositions, and belief hierarchies,
`honour_equilibrium_exists_iff`, `no_honour_equilibrium_without_visibility`,
`strong_state_eliminates_honour_equilibrium`, and `honour_equilibrium_visibility_lower_bound`
prove that a subgame-perfect honour equilibrium exists iff retaliation is visible to third
parties and state enforcement is weaker than personal deterrence plus visible reputation
cost (`r * (L * D + sPen) + cH ≤ η * D + v * V_rep`). Finally,
`no_finite_rule_list_reproduces_unanticipated_honour` and the Myhill–Nerode theorem
`no_finite_state_classifier_reproduces_history_honour` prove that no finite condition-action
rule list and no finite-state history classifier `R : History ℕ → Fin k` (for any `k : ℕ`)
can reproduce a history-sensitive honour disposition on the full history space. The Rust
crate samples histories only for concrete illustration; the universal proofs live in Lean.

---

## Module 3: Weapons Versus Badges (`WeaponsBadges.lean`)

This module separates an individual formidability cue (the weapon channel) from a
cell-level membership badge (`Unification.Anthro.Badge`, `Signalling.Classical`,
`Signalling.PhysicsLinks.Honesty`). Modelling retractability as cost-recovery fraction
`ρ ∈ [0, 1]`, `separatingWindow_eq`, `separatingWindow_strictAnti`,
`irreversibility_maximizes_separating_window`, `retractable_game_separating_iff`,
`full_retraction_destroys_separation`, and `developmental_bone_floor` prove that
complete irreversibility (`ρ = 0`, bounded physically by the Landauer floor) uniquely
maximizes the Spence–Grafen separating window `(1 - ρ) * (cLow - cHigh)`, while full
retraction (`ρ = 1`) destroys strict separation. For higher-dimensional dominance
`D = wS * somatic + wC * coalition + wP * prestige`, `coalition_overrides_formidability_iff`,
`formidability_cue_not_determinant`, `conditional_dominance_variance_eq`,
`conditional_dominance_variance_pos`, and `formidability_positive_covariance` prove that
a 1D somatic cue is an informative probabilistic readout (`Cov(somatic, D) > 0` under
positive somatic variation and nonnegative social covariance) yet never a determinant:
coalition and prestige reverse somatic rankings and keep conditional dominance variance
strictly positive at fixed somatic cue. **CONJECTURE** (`weaponsBadgesEmpiricalConjecture`):
identifying developmental bone buttressing (Morgan & Carrier 2013; Carrier & Morgan 2015),
facial strength and throwing cues (Sell et al. 2009; Gallup, Windhager & Tonsi Eldakar
2026), and prestige hierarchies (Henrich & Gil-White 2001) with the `ρ = 0` limit and
`(s, c, p)` readout model is an empirical parameterisation.

---

## Module 4: Scapegoat Under Debt Stress (`Scapegoat.lean`)

Under state-level debt or extraction stress `σ ≥ 0`, candidate target cells enter solely
through badge visibility `vis`, protection `prot`, believers' attribution `bAttr`, and
true ledger share `actualLedgerShare`. `scapegoat_triggered_iff` and
`scapegoatPayoff_strictMono_debtStress` prove that attacker payoff
`α * σ * vis * bAttr - κ * prot - cAct` strictly rises with debt stress whenever
`α * vis * bAttr > 0`, triggering above `(κ * prot + cAct) / (α * vis * bAttr)`.
`thomas_theorem_decoupling` and `zero_ledger_relief_under_misattribution` formalize the
Thomas theorem: realized violence depends on believers' attribution and visibility while
being strictly invariant to `actualLedgerShare`, so a target holding `0` share of the
ledger suffers real harm `h > 0` while producing `0` debt relief. `badge_selects_target`,
`badge_lowers_stress_threshold`, and `violence_follows_embodiment_not_ledger` prove that
higher badge visibility lowers the stress trigger and steers violence toward a visible,
weakly protected embodiment rather than an opaque, well-protected actual creditor ledger.
**CONJECTURE** (`england1290Conjecture`, `weimarConjecture`, checked in
`worked_conjectures_select_visible_target`): the worked parameterisations for medieval
English crown extraction and the 1290 expulsion of Jewish lenders and for Weimar Germany
(reparations, 1923 inflation, 1929 Depression; actual creditors Allied governments and
US banks under the Dawes and Young plans) are explicitly labelled conjectures citing
Graeber (2011), Girard (1986), and Thomas & Thomas (1928).

---

## Module 5: Costly Signalling as Political Religion (`PoliticalReligion.lean`)

Combining Iannaccone–Sosis club screening with `Badge.badgeBenefit` and
`WeaponsBadges.netSignalCost`, `strictness_screens_free_riders` and
`screening_window_nonempty` prove that code strictness `s` excludes free-riders while
retaining committed individuals iff `B / cLow < s < B / cHigh` (under `0 < cHigh < cLow`).
Linking code strength `s ≥ 0` directly to `Badge` error reduction `e(s) = e₀ / (1 + s)`
at linear carrying cost `c > 0`, `codeWelfare_diff_from_optimum`,
`codeWelfare_unique_interior_optimum`, `badge_linked_code_optimum`,
`codeWelfare_strictAnti_above_optimum`, and `codeWelfare_neg_when_overstretched` prove
that net welfare `M * s / (1 + s) - c * s` has a unique interior optimum
`s* = √(M / c) - 1 > 0` (when `0 < c < M`) and falls strictly past `s*`, turning negative
above `M / c - 1`. In a mass society, `uniform_signal_stops_separating` shows any
universal uniform signal pools without separation; `escalating_race_overshoots_optimum`
and `escalating_race_turns_negative` prove that any constant-step signalling race
`s₀ + n * Δ` (`Δ > 0`) overshoots `s*` and eventually drives net welfare below zero.
Finally, `complicity_binds_by_exit_cost` and `irreversible_complicity_strongest_lockin`
prove that irreversible complicity (`ρ = 0`) locks in individuals who initially preferred
exit whenever `exitPenalty > uDefect - uStay`. **CONJECTURE**
(`politicalReligionConjecture`): linking these mechanics to Gentile (1990, 2000),
Iannaccone (1994), Sosis (2003), Sosis & Ruffle (2003), and Browning (1992) is an
empirical parameterisation.

---

## Module 6: Rules and the Good (`RulesAndGood.lean`)

This module proves four linked structural claims. (a) `low_dim_rule_merges_states`,
`low_dim_rule_cannot_determine_good`, and `coordinate_cut_blind_to_dropped_axis` prove
by pigeonhole and coordinate projection that no finite low-dimensional rule set
`R : Ω → Fin k` (`k < Fintype.card Ω`) determines a high-resolution goodness function on
`Ω`. (b) Reusing `Unification.Alignment.Readout.FaithfulReadout`,
`strict_rule_without_override_collapses_complexity`, `uniform_rule_destroys_variation`,
and `total_rule_collapses_welfare` prove that strictly enforcing a finite rule with the
override removed bounds distinguishable behaviours and horizon-`n` futures by `k < |X|`
and drives multilevel welfare `a * (B - a) - k * (a - θ * B)^2` at `a = 0` below zero.
(c) `unconstrained_agency_collapses_welfare` and `mirror_collapse_symmetry` prove the
exact mirror collapse at the opposite single-axis extreme `a = B` (maximizing one tier's
unconstrained agency). (d) `multilevelWelfare_at_optimum`,
`multilevelWelfare_diff_from_optimum`, `goodOptimum_interior`,
`goodOptimum_positive_welfare`, `good_region_strictly_interior`,
`goodOptimum_strictMono_conditions`, and `fixed_rule_exits_good_region` prove that the
positive-welfare good region is strictly interior (`0 < a < B`), its unique maximizer
`B * (1 + 2 * k * θ) / (2 * (1 + k))` moves strictly with conditions `θ ∈ (0, 1)`, and
a rule pinned at old conditions exits the good region when conditions shift.
**CONJECTURE** (`thiel2025Conjecture`): identifying the `a = B` single-axis agency
boundary with Peter Thiel's late-2025 San Francisco Antichrist lectures is an explicit
conjecture.

---

## Module 7: Authority Gradient and the Learner (`AuthorityGradient.lean`)

An individual learner forms a weighted average over `m ≥ 1` definitional cuts of the
same data, weighting authority cut `0` by `(1 + g) / (m + g)` and every other cut by
`1 / (m + g)` for authority gradient `g ≥ 0` (`cutWeight_nonneg`, `cutWeight_sum_one`).
`authorityTarget_eq_convex_combo`, `authorityTarget_sub_balancedMean`, and
`authorityTarget_sub_authorityCut` decompose the weighted target into
`(m / (m + g)) * balancedMean y + (g / (m + g)) * y 0`, and `learnerIter_sub_target` /
`learnerIter_abs_sub_target` prove geometric contraction at rate `(1 - α)^t` onto that
attractor for `0 < α ≤ 1`. Consequently, `steep_gradient_traps_near_authority_cut` and
`bias_error_strictMono_gradient` prove that a steep gradient traps the learner arbitrarily
close to the single cut `y 0` with strictly growing bias whenever `y 0 ≠ balancedMean y`,
while `shallow_gradient_recovers_structure` proves that `g = 0` recovers the exact
balanced mean across projections. Comparing repeated inferences inside one biased cut
(`δ^2 + sampleVar / n`) against balanced cuts (`sampleVar / (m * n)`),
`singleCutMSE_bounded_below_by_bias`, `balancedCutMSE_lt_singleCutMSE`, and
`certainty_on_inferences_recovers_structure` prove that certainty on inferences, not on
a single definition, recovers the underlying structure.

---

## Module 8: The Layered Stack (`LayeredStack.lean`)

This module compares three architectures over a partitioned population: (1) censoring
partition-level variation at the truth layer, (2) applying an uncensored low-D truth
readout directly as individual verdicts, and (3) a layered stack pairing an uncensored
truth layer with a high-D individual applier layer. Invoking `Price.law_of_total_variance`,
`censoring_truth_layer_loses_accuracy` and `censoring_strictly_loses_accuracy` prove
that censoring raises truth-layer MSE by exactly `truthBetweenVar = Var_G(E[z | g]) ≥ 0`.
Invoking `Badge.cue_misdirected_cost` and `Badge.cue_missed_threat_cost`,
`unconnected_truth_incurs_badge_misclassification` and `unconnected_total_verdict_cost`
prove that applying the low-D truth cue directly as verdicts incurs exact false-positive
cost `(1 - q) * e * cFP` (plus `q * e * cFN`). `applier_reduces_verdict_cost`,
`stacked_weakly_dominates_both`, and `stacked_strictly_dominates_both` prove that a
high-D applier (`0 ≤ eApp ≤ e`) saves `(1 - q) * (e - eApp) * cFP` in false-positive
verdict cost while keeping uncensored truth accuracy, so the layered stack weakly
dominates both alternatives (and strictly dominates both under positive between-cell
variance and strictly improved applier accuracy). **CONJECTURE** (`egfrConjecture`,
checked in `egfr_conjecture_stack_strictly_better`): parameterising the clinical shift
from race-corrected creatinine eGFR (Levey et al. 2009) toward race-free creatinine plus
cystatin C estimation (Inker et al. 2021; Delgado et al. 2021/2022) is an explicit
conjecture.

---

## Module 9: Debt as a Code Layer (`DebtCodeLayer.lean`)

Models social obligations between individuals as many-dimensional and particular
(`Obligation d := Fin d → ℝ`, `d ≥ 2`), whereas debt cuts a many-dimensional obligation
to one transferable, enforceable scalar number (`debtNumber p x = ∑ k, p k * x k`).
(a) `stranger_credit_equilibrium_iff`, `no_enforcement_breaks_stranger_credit`,
`quantification_enables_stranger_cooperation`, `strangerSurplus_strictMono_scale`, and
`polity_stranger_surplus_gain` prove the exact enforcement-reliability threshold
`R / (R + F)` for stranger lending and show that quantified debt strictly expands trade
surplus in proportion to out-of-cell encounter share `q = Badge.overlap`.
(b) `debt_kernel_nontrivial`, `strict_scalar_enforcement_diverges_arbitrarily`,
`strict_enforcement_distorts_original_obligation`, and `debt_scalar_blind_to_relational_axis`
prove that for `d ≥ 2`, obligations sharing the exact same scalar debt number can diverge
by arbitrarily large full-dimensional distance, and strictly enforcing the scalar number
with no override under contextual shocks doubles relational distortion relative to a
balanced override.
(c) Linked directly to `Badge.badgeBenefit`, `PoliticalReligion.codeWelfare`, and
`RulesAndGood.multilevelWelfare`, `debt_enforcement_unique_interior_optimum`,
`debt_badge_linked_optimum`, `debtOptimum_strictMono_scale`,
`debtOptimum_strictAnti_fragility`, and `debt_override_balance_interior_optimum` prove a
unique interior optimum `s* = √(M / c) - 1 > 0` in debt enforcement strength rising with
stranger-trade scale and falling with relational fragility.
(d) `unreset_debt_turns_negative_forever`, `jubilee_cycle_avg_welfare_eq`,
`jubilee_strictly_beats_never_resetting`, `jubilee_cadence_diff_from_optimum`,
`jubilee_cadence_unique_optimum`, `jubilee_cadence_comparative_statics`, and
`overfrequent_reset_harms_welfare` prove that unreset arrearage overhang turns welfare
negative forever, whereas periodic clean-slate resets (jubilees) strictly improve long-run
welfare and admit a unique interior optimal reset cadence `T* = √(2 * cReset / (κ * δ))`.
Finally, `necessary_evil_caste_equilibrium`, `necessary_evil_caste_selected_as_scapegoat`,
and `necessary_evil_caste_lower_threshold` prove that a socially necessary but stigmatised
function concentrates in a visible specialist caste (`rent > stigma`), which Module 4
(`Scapegoat`) then selects over opaque sovereign beneficiaries under debt stress.
**CONJECTURE** (`nearEastJubileeConjecture`, `executionerCasteConjecture`,
`creditorCasteConjecture`, checked in `necessary_evil_worked_case_check`): identifying
ancient Near Eastern clean-slate decrees (*misharum* / *andurarum*; Graeber 2011; Hudson
1993, 2002, 2018), hereditary executioner castes (Frantz Schmidt of Nuremberg, Harrington
2013; the Sanson dynasty of Paris, 1688–1847), and stigmatised moneylenders with these
structures is explicitly tagged `ClaimStatus.conjecture`.

---

## Module 10: History as a Stack of Code Layers (`HistoryStack.lean`)

Formalises the institutional game — five tiers (`kin`, `lord`, `church`, `guild`, `crown`),
jurisdiction matrix `canEnforce`, and enforcement cost `enforceCost` — starting from
`baseAgrarianGame` (depth `0`) and stacking historical code layers (`coinage`,
`stateCredit`, `centralBank`, `performativePricing`).
`symmetric_tier_equilibrium_invariant_to_population` proves that for every finite
population size `N : ℕ`, pure-strategy Nash equilibria of the `N`-individual `NormalGame`
are characterized by five tier-level inequalities independent of `N`. Bridging directly
to `Unification.Engine.Performativity` (MacKenzie 2006) and
`Unification.Engine.PublicPrediction` (Grunberg & Modigliani 1954; Simon 1954),
`performative_layer_requires_self_inclusion`, `base_agrarian_game_is_nonreflexive`,
`positive_stack_is_engine`, `performative_stack_branches_eq_two_pow`,
`performative_stack_strictly_grows_with_depth`, and
`continuous_performative_layer_shifts_equilibrium` prove that every performative layer
adds reflexivity (no camera-only model omitting the layer's published theory can track it)
and doubles the count of self-fulfilling equilibrium branches (`2^k`), so formal difficulty
grows with stack depth `k` rather than population size `N`.
Deriving virtual-credit vs bullion regime conditions directly from the game,
`credit_dominates_bullion_iff`, `bullion_dominates_credit_iff`,
`credit_advantage_strictMono_local_legitimacy`,
`credit_advantage_strictMono_local_observability`,
`bullion_advantage_strictMono_strangers`,
`bullion_advantage_strictMono_mobile_violence`,
`bullion_advantage_strictMono_army_coin`,
`transition_cancellation_restores_credit_viability`, and
`stack_layer_lowers_credit_loss` establish exact regime boundaries and comparative statics.
**CONJECTURE** (`graeberErasConjecture`, `mackenzieStackConjecture`, checked in
`graeber_base_model_fits_and_misfits`): tested against Graeber's five eras (*Debt*,
chs. 8–12), the base local-enforcement model fits Eras 1–4 (First Agrarian Empires, Axial
Age, Middle Ages, Great Capitalist Empires — noting hybrid credit/coin nuances) and
explicitly **misfits** Era 5 (Post-1971 fiat/virtual credit under high stranger share),
which flips to virtual credit once the stacked central-bank/state-credit clearing layer
(`instCoverage`) is included.

---

## Module 11: Voluntary Signal Versus Enforced Rule (`VoluntarySignal.lean`)

Prices forgoing an informative readout feature via `LayeredStack.censoring_truth_layer_loses_accuracy`
(`forgone_feature_cost_eq_exposure_times_betweenVar`, exact cost `exposure * truthBetweenVar`)
and `ErrorManagement.emtThreshold` (`forgone_feature_bayes_risk_gap`).
(a) `voluntary_forgoing_separating_iff`, `voluntary_separating_window_nonempty`, and
`voluntary_protects_exposed_nonchoosers` prove that voluntary feature-forgoing is a strict
`SpenceGrafen.Separating` equilibrium iff `λ_H * ΔI < S < λ_L * ΔI`, while exposed
individuals opt out at zero informational loss.
(b) `mandate_destroys_separation`, `mandate_transfers_cost_to_nonchoosers`, and
`population_mandate_loss_tier_decomposition` prove that mandating the same cost on
everyone forces `SpenceGrafen.Pooling` (`¬ Separating`), destroying the signal while
transferring uncompensated informational loss `λ_i * ΔI` onto non-choosers.
(c) `mandate_is_override_removed_rule`, `mandate_cost_strictMono_exposure`, and
`luxury_belief_net_asymmetry` connect the enforced mandate directly to Module 6's
override-removed rule (`RulesAndGood.uniform_rule_destroys_variation` and
`total_rule_collapses_welfare`) and prove that welfare loss rises strictly with exposure
`λ_i`, producing the status-to-signaller / cost-to-exposed transfer gap `S + (λ_L - λ_H) * ΔI`.
**CONJECTURE** (`hendersonLuxuryBeliefConjecture`, checked in `luxury_belief_worked_case_check`):
linking this asymmetric status-vs-exposure transfer to Rob Henderson's "luxury beliefs"
(2019, 2024) is explicitly tagged `ClaimStatus.conjecture`.

---

## Module 12: Synchrony as the Primitive (`SynchronyPrimitive.lean`)

Rebuilds costly signalling from a coupled-oscillator primitive: each individual carries a
collective ritual/movement phase `θ_i`, heterogeneous natural frequency `ω_i` (natural
variation, never noise), and `d` internal degrees of freedom (`CoupledIndividual d`),
reusing `AlignmentArrow.kuramotoField`, `AlignmentArrow.orderParamSq`,
`AlignmentArrow.FullPhaseAlignment`, `OrderParameter.orderParameter`,
`NeuroMeasure.prMatrix` / `prVec`, `TwoOscillatorLock.adler_fixed_point_iff`, and
`WeakEntrainment.adler_no_lock`.
(a) `payoff_projection_loses_internal_modes`, `sync_projects_to_weapons_badges_separating`,
`sync_full_retraction_destroys_separation`, `sync_projects_to_strictness_screening`,
`sync_projects_to_code_welfare_optimum`, `sync_projects_to_voluntary_signal_separating`,
and `sync_mandate_destroys_separation` prove that projecting synchrony onto a 1D payoff
axis (`B * r - cType * K`) discards internal degrees of freedom while recovering the
signalling theorems of Modules 3 (`WeaponsBadges`), 5 (`PoliticalReligion`), and 11
(`VoluntarySignal`) as direct corollaries.
(b) `equiCorr_prMatrix_eq`, `equiCorr_prVec_eq`, `full_phase_lock_pr_eq_one`,
`phaseCorrMatrix_pr_eq_one_of_fullAlignment`, `partial_sync_pr_gt_one`,
`syncEffectiveDim_strictAnti`, `partial_sync_pr_strictly_above_threshold`, and
`partial_sync_retains_internal_dimension` prove that the participation ratio
`N / (1 + (N - 1) * r^2)` equals `1` at full phase-lock (`r = 1` or
`FullPhaseAlignment θ`) and stays strictly above `1` (exceeding any threshold `M` with
`M * r^2 < 1` at large `N`, plus retained internal modes) under partial synchrony.
(c) `forcedKuramoto_divergence`, `forcedKuramoto_divergence_at_lock`,
`strong_forcing_locks_all_individuals`, `strong_forcing_squeezes_phase_spread`,
`weak_voluntary_preserves_variation`, `imposed_lock_rebuilds_module6_total_rule`,
`uncoupled_extreme_rebuilds_module6_unconstrained_agency`, and
`imposed_lock_collapses_behaviours_to_one` prove that external forcing
`F * sin (ψ - θ_i)` drives every individual into phase lock and removes internal
variation, rebuilding Module 6's override-removed rule (`a = 0`) as full phase-lock
(`r = 1`), whereas weak voluntary coupling preserves individual dynamics.
(d) `syncWelfare_diff_from_optimum`, `optimalCoherence_strictly_partial`,
`sync_good_region_is_partial_synchrony`, `optimalCoupling_pos`,
`syncCouplingWelfare_unique_interior_optimum`, and `good_optimum_preserves_high_dimension`
prove that the positive-welfare good region is strictly partial synchrony (`0 < r < 1`),
achieved uniquely at finite positive coupling `K* > 0` with effective dimension strictly
above `1`.
(e) `escalating_forcing_coherence_strictMono`, `escalating_forcing_overshoots_partial_sync`,
`escalating_forcing_turns_welfare_negative`, and
`escalating_forcing_squeezes_dimension_toward_one` prove that escalating mass-rally
forcing `F_n = F₀ + n * ΔF` overshoots `r*`, drives welfare negative, and squeezes
effective dimension arbitrarily close to `1`.
**CONJECTURE** (`durkheimMcNeillWiltermuthConjecture`, `chimeraPartialSyncConjecture`,
`massRallyForcingConjecture`): identifying collective effervescence (Durkheim 1912),
muscular bonding (McNeill 1995), synchronous cooperation (Wiltermuth & Heath 2009),
chimera partial synchrony (Kuramoto 1975, 1984; Abrams & Strogatz 2004), and fascist mass
rallies (Gentile 1990) with these equations is explicitly tagged `ClaimStatus.conjecture`.

---

## Module 13: Channel Saturation and Faster-is-Slower Jamming (`ChannelSaturation.lean`)

Models upstream high-dimensional sources with total entropy rate `H = ∑_i h_i` forced
through a shared low-capacity channel (slogan, salute, badge, ritual, exit) of Shannon
capacity `C` with `H ≫ C`.
(a) `overflowRate_eq_sub`, `excessRatio_eq_load_sub_one`, `excessRatio_strictMono_load`,
`dissipatedFraction_strictMono_load`, `overflowHeat_strictMono_upstream` (reusing
`Unification.Landauer.ThermalBath`), and `channel_observer_reads_overflow_as_signalling_cost`
prove that dissipated excess grows strictly with `H / C` (and carries a strictly rising
Landauer heat floor), that an observer of the channel alone cannot distinguish pure
bottleneck overflow (`designWaste = 0`) from intentionally designed costly signalling,
and that widening `C` to `H` eliminates the apparent cost without changing upstream
preferences (cost = overflow, not design).
(b) `jamThroughput_shortfall`, `jamThroughput_unique_peak`,
`jamThroughput_strictMono_below_threshold`, `faster_is_slower_above_threshold`,
`jamDissipated_strictMono_above_threshold`, and
`jamThroughput_arbitrarily_small_under_panic` prove that
`jamThroughput C uCrit u = 2 * C * uCrit * u / (uCrit^2 + u^2)` peaks uniquely at
`u = uCrit` (`T = C`) and enters a strict faster-is-slower regime for all `u > uCrit`,
where higher push drive strictly reduces throughput toward `0` while escalating wasted
dissipation.
(c) `multiChannel_overflow_strictAnti`, `multiChannel_eliminates_overflow`,
`multiChannel_relieves_jam`, `multiChannel_restores_full_capacity`,
`multilevel_tiers_restore_throughput`, and `polity_cell_channels_eliminate_overflow`
(reusing `Polity.sum_eq_sum_tier_parts`) prove that adding parallel channels or routing
across the five nested tiers of `Polity s` restores throughput and eliminates overflow
without reducing any individual's upstream complexity `h_i`.
**CONJECTURE** (`escapePanicChannelConjecture`, `sloganBottleneckConjecture`): mapping
escape-panic exit arching (Helbing, Farkas & Vicsek 2000) and slogan/salute/ritual
bottlenecks onto this throughput law is explicitly tagged `ClaimStatus.conjecture`.

---

## Module 14: Rule Lifecycle, Corruption, and Politics (`RuleLifecycle.lean`)

Models a rule code fixed at introduction (`r₀ = θ₀`, optimal at `τ = 0`) while the world
drifts at rate `v > 0` (`δ = v * τ`).
- **Drift-driven welfare gap (`rule_good_at_introduction`, `ruleWelfareGap_eq`,
  `strictRuleWelfare_links_module6`, `welfareGap_strictMono_drift`,
  `fixed_rule_degenerates_to_negative_welfare`):** aligned rules start at positive
  welfare `W₀ > 0`, but the gap `κ * δ^2` (directly bridging Module 6's
  `multilevelWelfare_diff_from_optimum`) grows strictly with drift and eventually turns
  strict enforcement strictly negative.
- **Corruption as informal override (`informalWelfare_diff_from_optimum`,
  `greaseWelfare_eq_sub_loss`, `corruptionShare_bounds`, `corruptionShare_strictMono_drift`,
  `corruption_raises_welfare_in_grease_regime`, `grease_vs_sand_threshold`):** routing
  transaction share `φ` through informal override (personal relationships, *blat*, side
  payments) yields unique equilibrium corruption `φ*(δ) = κ * δ^2 / (κ * δ^2 + cInf)`,
  which starts at `0`, rises strictly with the welfare gap, and strictly raises welfare
  above rigid strict enforcement by `(κ * δ^2)^2 / (κ * δ^2 + cInf) > 0` while formal
  override is absent (with exact grease-vs-sand extraction threshold).
- **Three-stage lifecycle and reset crossover (`strict_break_crossover_iff`,
  `corrupt_empire_break_crossover_iff`, `grease_stretches_empire_middle_regime`,
  `reset_eliminates_gap_and_corruption`):** young rules beat breaking; in the intermediate
  grease-empire window (`cBreak < κ * δ^2 < cInf * cBreak / (cInf - cBreak)`), strict
  enforcement already loses to breaking while corruption holds welfare above `W₀ - cBreak`;
  beyond the crossover, breaking/resetting the rule strictly improves welfare and drops
  corruption back to `0`.
- **Politics as continuous override (`politics_beats_strict_enforcement_and_lowers_corruption`,
  `politics_dominates_both_strict_and_corrupt`):** continuous bargaining at adjustment
  rate `p > 0` bounds lag at `v / p`, keeping the gap small, lowering corruption, and
  dominating both rigid enforcement and informal corruption when bargaining friction is
  cheaper than grease loss.
- **Falsifiable prediction (`prediction_corruption_scales_with_dimensionless_age_and_resets`):**
  equilibrium corruption depends solely on dimensionless rule-set age `v * τ` (rule-set
  age relative to the rate of change of its world), rises strictly with `τ` and `v`, and
  falls back to `0` after resets.
**CONJECTURE** (`greaseRegimeConjecture`, `crickPoliticsConjecture`,
`graeberBureaucracyConjecture`, `empiricalAgeResetPrediction`): mapping these mechanisms
to Leff (1964), Huntington (1968), Ledeneva (1998, Soviet *blat*), Scott (1985), Crick
(1962), and Graeber's analyses of rigid quantified codes (*Debt*, 2011) and impersonal
bureaucratic rules (*The Utopia of Rules*, 2015, without unverified quotations) is
explicitly tagged `ClaimStatus.conjecture`.

---

## Verified References

All journal DOIs, volumes, issues, and page ranges below were verified against OpenAlex
on 7 December 2026; book monographs are cited by author, title, publisher, and year:

1. **Anderson, E. (1999).** *Code of the Street: Decency, Violence, and the Moral Life of the Inner City.* W. W. Norton.
2. **Browning, C. R. (1992).** *Ordinary Men: Reserve Police Battalion 101 and the Final Solution in Poland.* HarperCollins.
3. **Carrier, D. R. & Morgan, M. H. (2015).** Protective buttressing of the hominin face. *Biological Reviews* **90**(1), 330–346. doi `10.1111/brv.12112`.
4. **Cohen, D., Nisbett, R. E., Bowdle, B. F. & Schwarz, N. (1996).** Insult, aggression, and the southern culture of honor: An "experimental ethnography." *Journal of Personality and Social Psychology* **70**(5), 945–960. doi `10.1037/0022-3514.70.5.945`.
5. **Delgado, C., Baweja, M., Crews, D. C. et al. (2021/2022).** A Unifying Approach for GFR Estimation: Recommendations of the NKF-ASN Task Force on Reassessing the Inclusion of Race in Diagnosing Kidney Disease. *JASN* **32**(12), 2994–3015, doi `10.1681/asn.2021070988`; *AJKD* **79**(2), 268–288.e1, doi `10.1053/j.ajkd.2021.08.003`.
6. **Elias, N. (1939).** *Über den Prozess der Zivilisation* (*The Civilizing Process*).
7. **Gallup, A. C., Windhager, S. & Tonsi Eldakar, O. (2026).** Faces reveal accurate information about overhand throwing ability in men. *Animal Behaviour* **237**, 123621. doi `10.1016/j.anbehav.2026.123621`.
8. **Gentile, E. (1990).** Fascism as Political Religion. *Journal of Contemporary History* **25**(2), 229–251. doi `10.1177/002200949002500204`.
9. **Gentile, E. & Mallett, R. (2000).** The Sacralisation of politics: Definitions, interpretations and reflections on the question of secular religion and totalitarianism. *Politics, Religion & Ideology* **1**(1), 18–55. doi `10.1080/14690760008406923`.
10. **Girard, R. (1986).** *The Scapegoat* (trans. Y. Freccero). Johns Hopkins University Press.
11. **Graeber, D. (2011).** *Debt: The First 5,000 Years.* Melville House.
12. **Henrich, J. & Gil-White, F. J. (2001).** The evolution of prestige: freely conferred deference as a mechanism for enhancing the benefits of cultural transmission. *Evolution and Human Behavior* **22**(3), 165–196. doi `10.1016/s1090-5138(00)00071-4`.
13. **Iannaccone, L. R. (1994).** Why Strict Churches Are Strong. *American Journal of Sociology* **99**(5), 1180–1211. doi `10.1086/230409`.
14. **Inker, L. A., Eneanya, N. D., Coresh, J. et al. (2021).** New Creatinine- and Cystatin C–Based Equations to Estimate GFR without Race. *New England Journal of Medicine* **385**(19), 1737–1749. doi `10.1056/nejmoa2102953`.
15. **Levey, A. S., Stevens, L. A., Schmid, C. H. et al. (2009).** A New Equation to Estimate Glomerular Filtration Rate. *Annals of Internal Medicine* **150**(9), 604–612. doi `10.7326/0003-4819-150-9-200905050-00006`.
16. **Morgan, M. H. & Carrier, D. R. (2013).** Protective buttressing of the human fist and the evolution of hominin hands. *Journal of Experimental Biology* **216**(2), 236–244. doi `10.1242/jeb.075713`.
17. **Nisbett, R. E. & Cohen, D. (1996).** *Culture of Honor: The Psychology of Violence in the South.* Westview Press.
18. **Roth, R. (2009).** *American Homicide.* Belknap Press / Harvard University Press.
19. **Sell, A. N., Tooby, J. & Cosmides, L. (2009).** Formidability and the logic of human anger. *PNAS* **106**(35), 15073–15078. doi `10.1073/pnas.0904312106`.
20. **Sosis, R. (2003).** Why aren't we all Hutterites? Costly signaling theory and religious behavior. *Human Nature* **14**(2), 91–127. doi `10.1007/s12110-003-1000-6`.
21. **Sosis, R. & Ruffle, B. J. (2003).** Religious Ritual and Cooperation: Testing for a Relationship on Israeli Religious and Secular Kibbutzim. *Current Anthropology* **44**(5), 713–722. doi `10.1086/379260`.
22. **Thomas, W. I. & Thomas, D. S. (1928).** *The Child in America: Behavior Problems and Programs.* Alfred A. Knopf.
23. **Weber, M. (1919).** *Politik als Beruf* (*Politics as a Vocation*).
24. **Grunberg, E. & Modigliani, F. (1954).** The Predictability of Social Events. *Journal of Political Economy* **62**(6), 465–478. doi `10.1086/257604`.
25. **Harrington, J. F. (2013).** *The Faithful Executioner: Life and Death, Honor and Shame in the Turbulent Sixteenth Century.* Farrar, Straus and Giroux.
26. **Henderson, R. (2019).** Luxury beliefs are the latest status symbol for rich Americans. *New York Post* (17 August 2019); **Henderson, R. (2024).** *Troubled: A Memoir of Foster Care, Family, and Social Class.* Gallery Books / Simon & Schuster.
27. **Hudson, M. (1993).** *The Lost Tradition of Biblical Debt Cancellations* (Henry George School of Social Science); **Hudson, M. & Van De Mieroop, M., eds. (2002).** *Debt and Economic Renewal in the Ancient Near East* (CDL Press); **Hudson, M. (2018).** *...and Forgive Them Their Debts: Lending, Foreclosure and Redemption from Bronze Age Finance to the Jubilee Year.* ISLET-Verlag.
28. **MacKenzie, D. (2006).** *An Engine, Not a Camera: How Financial Models Shape Markets.* MIT Press. doi `10.7551/mitpress/9780262134606.001.0001`.
29. **Simon, H. A. (1954).** Bandwagon and Underdog Effects and the Possibility of Election Predictions. *Public Opinion Quarterly* **18**(3), 245–253. doi `10.1086/266513`.
30. **Abrams, D. M. & Strogatz, S. H. (2004).** Chimera States for Coupled Oscillators. *Physical Review Letters* **93**, 174102. doi `10.1103/PhysRevLett.93.174102`.
31. **Crick, B. (1962).** *In Defence of Politics.* Weidenfeld & Nicolson.
32. **Durkheim, É. (1912).** *Les formes élémentaires de la vie religieuse* (*The Elementary Forms of Religious Life*). Félix Alcan.
33. **Graeber, D. (2015).** *The Utopia of Rules: On Technology, Stupidity, and the Secret Joys of Bureaucracy.* Melville House.
34. **Helbing, D., Farkas, I. & Vicsek, T. (2000).** Simulating dynamical features of escape panic. *Nature* **407**(6803), 487–490. doi `10.1038/35035023`.
35. **Huntington, S. P. (1968).** *Political Order in Changing Societies.* Yale University Press.
36. **Kuramoto, Y. (1975).** Self-entrainment of a population of coupled non-linear oscillators. In H. Araki (ed.), *International Symposium on Mathematical Problems in Theoretical Physics*, Lecture Notes in Physics **39**, 420–422, Springer; **Kuramoto, Y. (1984).** *Chemical Oscillations, Waves, and Turbulence.* Springer-Verlag.
37. **Ledeneva, A. V. (1998).** *Russia's Economy of Favours: Blat, Networking and Informal Exchange.* Cambridge University Press.
38. **Leff, N. H. (1964).** Economic Development Through Bureaucratic Corruption. *American Behavioral Scientist* **8**(3), 8–14. doi `10.1177/000276426400800303`.
39. **McNeill, W. H. (1995).** *Keeping Together in Time: Dance and Drill in Human History.* Harvard University Press.
40. **Scott, J. C. (1985).** *Weapons of the Weak: Everyday Forms of Peasant Resistance.* Yale University Press.
41. **Wiltermuth, S. S. & Heath, C. (2009).** Synchrony and Cooperation. *Psychological Science* **20**(1), 1–5. doi `10.1111/j.1467-9280.2008.02253.x`.
