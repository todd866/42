# One System: Quantum Measurement, Aviation Safety, Ethics, Historiography, Immune Alignment, and Ageing Biology

Six fields that rarely share a mathematical language — quantum measurement, aviation safety, ethics (with AI guardrails), historiography, immune surveillance for AI alignment, and complex-systems ageing biology — compile in this repository to **one shared formal structure** in Lean 4 (`FortyTwo.Bridge.WholeWithReadouts`), **one four-part theorem schema** proved once, and **explicit structure-preserving morphisms** (`FortyTwo.Bridge.Functor.WholeMorphism`) transporting the schema's conclusions and derived operating invariants across all six domains.

Every mathematical theorem cited below is machine-checked in Lean 4 (`FortyTwo.Audit` checks **5,479 declarations** across `FortyTwo.*`, using only the standard Lean axioms `[propext, Classical.choice, Quot.sound]`, with zero `sorry`, zero `native_decide`, and zero custom axioms). Every empirical, biological, or historical identification linking a formal model to a physical apparatus, aircraft checklist, ethical code, archive, immune synapse, ageing organism, or AI/clinical disclosure workflow is explicitly marked **CONJECTURE** (`ClaimStatus.conjecture` in Lean).

---

## The Shared Structure and Four-Part Schema (`FortyTwo.Bridge.Schema`)

A **`WholeWithReadouts`** pairs four ingredients:

1. **A state space (`State`)** carrying an injective evaluation into a high-dimensional whole (`wholeEval : State → WholeVal`).
2. **A family of low-dimensional readouts** (`readout : ReadoutIdx → State → ReadoutVal`) — measurement bases, cockpit checklists, statutory/deontic rules, or surviving archives.
3. **A high-dimensional override or judge** (`judge : State → Outcome`) paired with an operating welfare trade-off `operatingWelfare θ a = a * (B - a) - k * (a - θ * B)^2`, where `a ∈ [0, B]` is override agency, `B - a` is anchor/readout rigidity, and `θ ∈ (0, 1)` is the moving environmental condition.
4. **An escalation classifier** (`caseProfile : Case → EscalationProfile`) assigning each domain failure or intervention category four binary axes: `silent`, `catastrophic`, `lowDimensional`, and `irreversible`.

For **every** `W : WholeWithReadouts`, the common schema (`WholeWithReadouts.satisfies_unified_schema`) is proved **once**:

* **(a) Cuts vs. whole** (`schema_a_readouts_do_not_determine_whole`, `schema_a_finite_family_cannot_determine_whole`): no finite family of low-dimensional readouts determines the whole.
* **(b) Readout enforced as the whole without override** (`schema_b_strict_readout_loses_unseen`, `schema_b_strict_readout_collapses_welfare`, `schema_b_finite_strict_caps_complexity`): forcing behaviour strictly through the readouts with override removed merges states the judge separates, errs on at least one state of every blind-spot pair, caps behavioural complexity, and drives operating welfare strictly below zero (`-(k * (θ * B)^2) < 0`).
* **(c) Interior moving region** (`schema_c_good_region_interior_and_moves`): every positive-welfare operating point lies strictly inside `(0, B)`; the unique optimum `a*(θ)` is strictly interior and moves strictly with `θ`; any anchor frozen at `θ₀` suffers a strictly positive quadratic drift gap `k^2 * B^2 * (θ - θ₀)^2 / (1 + k)` as soon as `θ ≠ θ₀`, and exits the good region once drift is large enough.
* **(d) Exact escalation characterization** (`schema_d_escalation_iff`, `schema_d_escalation_is_rare`, `schema_d_exPost_worthless`): a hard lockout or mandatory escalation without override is justified *if and only if* the case is simultaneously **silent, catastrophic, low-dimensional, and irreversible** (`1 / 16` of the binary profile lattice, where ex-post deterrence is `0` and uncompensated harm equals the full loss).

### Functorial Transport Across Domains (`FortyTwo.Bridge.Functor`)

`WholeWithReadouts` objects and structure-preserving maps `WholeMorphism W₁ W₂` form a category with verified identity and associativity laws (`id_comp`, `comp_id`, `comp_assoc`). Two explicit functors into `Type` — `EscalationObj`/`EscalationMap` and `GoodRegionObj`/`GoodRegionMap` — obey `map_id` and `map_comp`.

Concrete morphisms `aviationToEthics`, `quantumToEthics`, `historiographyToEthics`, `aviationToHistoriography`, `immuneToEthics`, `ageingToHistoriography`, and `ageingToEthics` transport both schema invariants and **non-trivial derived properties not assumed in `WholeMorphism`'s fields** across all six domains:

* **Non-trivial general transport (`WholeMorphism.transport_optimum`, `WholeMorphism.transport_driftGap`)**: `WholeMorphism` never mentions `operatingOptimum` or `anchorDriftGap` in its fields; nevertheless, strict concavity of `operatingWelfare` forces any morphism with surjective `mapAnchor` to map `W₁`'s unique interior optimum onto `W₂`'s unique interior optimum and to scale the quadratic drift gap exactly by `welfareScale`.
* **`aviation_escalation_eq_guardrail_hard_stop`**, **`quantum_escalation_eq_guardrail_hard_stop`**, **`historiography_escalation_eq_guardrail_hard_stop`**, **`immune_escalation_eq_guardrail_hard_stop`**, and **`ageing_escalation_eq_guardrail_hard_stop`**: the escalation theorems of aviation, quantum registration, primary-archive preservation, immune checks against uncertified low-dimensional single-axis takeovers, and irreversible organ-cascade failures are all the **exact same theorem** (`FortyTwo.Guardrails.IsJustifiedHardStop`) instantiated six times.
* **`immune_evasion_transports_to_ethics_and_guardrails`**: transporting the immune masquerade witness into `ethicsSystem` defeats every strict statutory-only rule and yields the target-domain guardrail welfare dominance theorem (`welfareTaboo rp ≤ welfareOntologicalPolicy (immuneToEthics.mapCase c) rp`), which is not assumed in `WholeMorphism`.
* **`ageing_transports_to_historiography_nontrivially`** and **`ageing_lagging_marker_as_preservation_operator`**: `ageingToHistoriography` rescales physiological reserve budget `2 → 1` (`mapAnchor a = a / 2`, `welfareScale = 1 / 4`), deriving exact `1 / 2` optimum transport, `1 / 4` drift-gap transport, strict monotonicity of historiography drift, and an explicit embedding of lagging biomarkers into `Historiography.PreservationOperator` (proving that testing the same lagging biomarker more often never removes bias).
* **`aviation_historiography_ethics_escalation_commutes`**: transporting aviation escalation directly to ethics equals composing `aviationToHistoriography` followed by `historiographyToEthics`.
* **`blind_spots_transport_to_ethics`**, **`four_domains_unified`**, and **`six_domains_unified`**: the blind-spot pairs, escalation boundaries, and interior operating optima of all six domains unify inside one category.

---

## 1. Quantum Measurement (`FortyTwo.Bridge.Quantum`)

### What is proved

* **Cuts vs. whole for non-commuting algebras** (ported with attribution from `nine-fourths/lean/mathlib/Whole/CutsVsWhole.lean` and `Whole/SeparatingTest.lean`):
  * `cuts_do_not_fix_whole`: for `n ≥ 2`, `n × n` matrix multiplication is not bilinearly equivalent to commuting pointwise multiplication on `Fin (n * n) → K`, despite sharing the exact same dimension `n²`.
  * `separatingTest_simultaneous_diagonal`, `separatingTest_witness_ne_zero`, and `witness_not_limit_of_simultaneous_diagonal`: the algebraic test `M₁ adj(M₀) M₂ - M₂ adj(M₀) M₁` vanishes on every simultaneously diagonalizable triple and its entrywise limits over `ℝ`, yet is nonzero on the `4 × 4` left-multiplication slices `(L I, L E₁₂, L E₂₁)` of `2 × 2` matrices.
* **Non-commuting observables and dephasing**:
  * `pauliX_pauliZ_noncommuting`: `σ_x * σ_z ≠ σ_z * σ_x`.
  * `commuting_diagonal_cuts_cannot_separate_coherence`: no finite family of commuting diagonal observables distinguishes `|+⟩⟨+|` from `|-⟩⟨-|`.
  * `dephasing_destroys_x_coherence`: enforcing computational-basis diagonalization (`dephase`) without unitary basis rotation erases off-diagonal coherence, collapsing `Tr(σ_x ρ)` from `+1` and `-1` to `0`.
* **Landauer registration irreversibility** (ported with attribution from `nine-fourths/lean/mathlib/Unification/Registration.lean`):
  * `LandauerRegistrar.recordHeat_ge_card_mul_landauer` and `recordHeat_pos_of_nonempty`: irreversibly registering any nonempty finite classical record dissipates strictly positive heat `≥ |R| · kT ln 2`.
* **Full schema instantiation**: `quantumSystem` instantiates `WholeWithReadouts` (`quantum_satisfies_unified_schema`).

### What is assumed

* Standard finite-dimensional real/field linear algebra (Mathlib) and Landauer's per-cell bound `kT * log 2 ≤ cellHeat c` entered as a field of `LandauerRegistrar`.
* The operating welfare functional (`multilevelWelfare`) trades off fixed-basis anchoring against basis-rotation/override agency with quadratic drift penalty.

### Empirical identifications (**CONJECTURE**)

* **CONJECTURE** (`quantumEmpiricalStatus = .conjecture`): identifying fixed-basis Born-rule readouts, complementary `σ_x` rotation, and hardware decoherence interlocks in real quantum processors with `quantumSystem` and its four-axis escalation table.

### Where the formal reading stops

The Lean module works on finite-dimensional `2 × 2` (and `n × n`) matrices over fields/`ℝ`, not infinite-dimensional Hilbert spaces, POVMs, continuous-time Lindblad master equations, or quantum field theory. It proves algebraic obstructions against replacing a non-commuting whole with commuting cuts; it does not resolve the interpretive metaphysics of quantum mechanics (Copenhagen, Everett, Bohmian, QBism).

---

## 2. Aviation Safety (`FortyTwo.Bridge.Aviation`)

### What is proved

* **The 737 `"ALTIMETERS"` checklist blind spot** (`boeing737_approach_checklist_underdetermines_safety`, `finite_checklist_cannot_cover_flight_envelope`): a single-item approach checklist (`"ALTIMETERS"`) returns the exact same `"CHECK"` readout on a stabilized nominal approach and on a high-energy wind-shear / open-descent-trap approach where the pilot-in-command must go around. More generally, no finite `m`-item binary checklist determines any flight-envelope state space with more than `2^m` states.
* **Interior bound on anchor tightness** (`overtight_and_zero_anchors_collapse_safety`, `anchor_tightness_interior_bound`): pushing anchor tightness `τ = B - a` to `B` (removing pilot override) or to `0` (abandoning shared anchors) both drive safety strictly negative; every positive-safety regime satisfies `0 < τ < B`, with a unique interior optimum that moves strictly with flight conditions `θ`.
* **Bainbridge's Ironies of Automation** (`bainbridge_irony_takeover_penalty`): when automating routine tasks erodes manual proficiency (`skillDecay > 0`) on rare high-dimensional abnormal takeovers, raising automation share without preserving override skill strictly increases expected flight risk whenever `routineLoad < pAbnormal * cAbnormal * skillDecay`.
* **Rushby's mode confusion** (`mode_confusion_defeats_display_only_procedure`): whenever two distinct automation states share a cockpit annunciator display yet diverge in safety under the same pilot input, no display-only procedure without full-state verification or pilot override can keep both safe.
* **Haynes (2009) vs. Urbach (2014) checklist contrast** (`haynes_vs_urbach_checklist_contrast`): a checklist anchor deployed with genuine team override and shallow authority gradient (`g = 0`) yields strictly positive net safety gain, whereas mandating uniform box-ticking compliance (`teamAdoption = 0`) destroys separation across teams and yields nonpositive net gain.
* **Exact checklist escalation contract** (`aviation_escalation_exact`, `aviation_satisfies_unified_schema`): among the six candidate cockpit failure modes, *only* `.altimeterQNHMismatch` and `.unconfiguredTakeoffFlaps` satisfy all four escalation conditions (silent, catastrophic, low-dimensional, irreversible; `2 < 6`).

### What is assumed (and verified literature)

* L. Bainbridge (1983), *"Ironies of Automation,"* *Automatica* **19**(6), 775–779, doi `10.1016/0005-1098(83)90046-8`.
* J. Rushby, J. Crow, and E. Palmer (1999), *"An Automated Method to Detect Potential Mode Confusions,"* *18th DASC*, doi `10.1109/DASC.1999.863725`; J. Rushby (2001), *"Analyzing Cockpit Interfaces Using Formal Methods,"* *ENTCS* **43**, 1–14, doi `10.1016/S1571-0661(04)80891-0`; J. Rushby (2002), *"Using Model Checking to Help Discover Mode Confusions and Other Automation Surprises,"* *Reliability Engineering & System Safety* **75**(2), 167–177, doi `10.1016/S0951-8320(01)00092-8`.
* A. B. Haynes, T. G. Weiser, W. R. Berry, et al. (2009), *"A Surgical Safety Checklist to Reduce Morbidity and Mortality in a Global Population,"* *New England Journal of Medicine* **360**(5), 491–499, doi `10.1056/NEJMsa0810119`.
* D. R. Urbach, A. Govindarajan, R. Saskin, A. S. Wilton, and N. N. Baxter (2014), *"Introduction of Surgical Safety Checklists in Ontario, Canada,"* *New England Journal of Medicine* **370**(11), 1029–1038, doi `10.1056/NEJMsa1308261`.
* Operating safety is modeled via the quadratic multilevel trade-off (`safetyByTightness`), linear abnormal-takeover skill decay (`bainbridgeExpectedRisk`), and finite-state transitions (`CockpitAutomationModel`).

### Empirical identifications (**CONJECTURE**)

* **CONJECTURE** (`aviationEmpiricalStatus = .conjecture`): identifying the Boeing 737 approach checklist's brevity (`"ALTIMETERS"`), real-world cockpit automation surprises, and the empirical divergence between Haynes et al. (2009, 8-hospital coached pilot) and Urbach et al. (2014, 101-hospital Ontario mandate) with the formal parameters of `aviationSystem` and `checklistDeploymentGain`.

### Where the formal reading stops

The model abstracts away aerodynamics, flight-control laws, cockpit ergonomics, crew fatigue, ATC communications, regulatory certification standards (FAA/EASA), and the complex sociological factors behind hospital quality-improvement rollouts. It isolates the structural reason why checklists must remain short, low-dimensional anchors rather than exhaustive substitutes for airmanship.

---

## 3. Ethics and AI Guardrails (`FortyTwo.Bridge.Ethics`)

### What is proved

* **Deontic rules cannot define the undefined good** (`deontic_code_cannot_determine_undefined_good`): no static three-valued deontic code (`forbidden / permitted / obligated`) determines an `UndefinedGood` on any moral state space with more than 3 states (directly reusing `FortyTwo.Primitives.low_dim_rule_cannot_determine_good`).
* **Surface rules merge necessity overrides** (`statutory_deontic_readout_merges_necessity`): an ordinary forbidden breach and a life-saving / hardship-shock override share the exact same statutory deontic tag, so any strict rule-only policy without override errs on at least one of them.
* **Definitional unity with AI Guardrails and Debt Override** (`ethics_escalation_eq_guardrail_hard_stop`, `ethics_satisfies_unified_schema`):
  * Setting `ethicsSystem.Case := EscalationProfile` with `caseProfile := id` makes `ethicsSystem.IsJustifiedEscalation` *definitionally identical* to `FortyTwo.Guardrails.IsJustifiedHardStop`.
  * Combines directly with `Guardrails.hardStop_and_disclosure_weakly_dominate_taboo` (hard stop on escalation contexts + uncensored logged disclosure elsewhere weakly dominates strict taboo rules everywhere), `Guardrails.most_exposed_bears_maximum_taboo_cost`, and `DebtOverride.debtWelfare_unique_interior_optimum`.

### What is assumed

* Classical three-valued deontic tagging (cf. von Wright 1951; Benzmüller et al. 2020 in `PRIOR_ART.md`), an opaque injective `UndefinedGood`, the linear/quadratic welfare parameterizations of `FortyTwo.Primitives` and `FortyTwo.Guardrails`, and tamper-evident `AppendOnlyLog` recording.

### Empirical identifications (**CONJECTURE**)

* **CONJECTURE** (`ethicsEmpiricalStatus = .conjecture`): reading real legal codes, scriptural precepts (`FortyTwo.DebtOverride`, `FortyTwo.Corpus`), literary moral collisions (`LITERATURE.md`), and AI deployment refusal rules as instances of `ethicsSystem`. Individual guardrail classifications in `data/guardrails.jsonl` are additionally tagged `JUDGEMENT`.

### Where the formal reading stops

The formalism intentionally refuses to define "the good" inside a closed axiom set — `UndefinedGood` is left opaque by design. The Lean proofs establish structural boundaries on what low-dimensional rules, overrides, and guardrails can and cannot do; they do not settle contested first-order moral disagreements, weigh competing human values in concrete cases, or substitute for human conscience and legal deliberation.

---

## 4. Historiography and Archives (`FortyTwo.Bridge.Historiography`)

### What is proved

* **The drowned-coast preservation operator (Not Missing At Random)** (`PreservationOperator.drowned_coast_preservation_bias`, `archive_as_whole_erases_drowned_coast`, `archive_bias_invariant_under_sampling_effort`):
  * Whenever durable inland/monumental sites survive at a strictly higher rate than drowned-coast/perishable organic sites (`survCoastal < survInland`), the archive's observed inland share strictly exceeds the true historical inland share (`trueInlandShare < archivedInlandShare`).
  * In the drowned-coast limit (`survCoastal = 0 < survInland`), the archive reads `100%` inland monumental culture (`archivedInlandShare = 1`) regardless of how large the submerged coastal population was.
  * Scaling archival sampling/excavation effort by any `effort > 0` leaves the biased observed share identically unchanged — treating the archive as the whole without a taphonomic override never corrects preservation bias.
* **MacKenzie's *An Engine, Not a Camera*** (ported with attribution from `nine-fourths/lean/mathlib/Unification/Engine/Performativity.lean`):
  * `isEngine_iff_not_isCamera`, `camera_not_both_selfFulfilling`, and `engine_of_two_selfFulfilling`: publication systems partition cleanly into cameras (realized outcome invariant to which theory is published) and engines (published theories move realized outcomes); two incompatible self-fulfilling theories certify an engine.
* **Single-season archival underdetermination** (ported with attribution from `nine-fourths/lean/mathlib/Unification/Engine/GameChoice.lean`):
  * `single_season_archive_underdetermines_menu`: observing only an aggregation-season monumental trace cannot distinguish a fixed-hierarchy society from a seasonally switching institutional regime.
* **Dynamic institutional lifecycle and chronicle authority gradient** (`historiography_dynamic_lifecycle_and_stack`): reuses `FortyTwo.PoliticalEconomy` to prove that frozen founding codes suffer strictly increasing quadratic drift gap under historical change (`ruleDriftGap_strictMono_drift`), steepening an official chronicle's authority gradient strictly raises structural historiographical bias (`bias_error_strictMono_gradient`), and an uncensored layered primary-source stack strictly dominates both censoring sources and relying on a single low-D chronicle (`layeredStack_strictly_dominates_both`).
* **Full schema instantiation**: `historiographySystem` instantiates `WholeWithReadouts` (`historiography_satisfies_unified_schema`), isolating `.uniquePrimaryArchiveDestruction` as the sole justified hard escalation (`1 < 5`).

### What is assumed (and verified literature)

* D. MacKenzie (2006), *An Engine, Not a Camera: How Financial Models Shape Markets* (MIT Press, doi `10.7551/mitpress/9780262134606.001.0001`).
* Multiplicative stratum-dependent survival (`archivedCount = effort * trueCount * survivalProb`) for `PreservationOperator`, and the quadratic lifecycle / linear authority-gradient models of `FortyTwo.PoliticalEconomy`.

### Empirical identifications (**CONJECTURE**)

* **CONJECTURE** (`historiographyEmpiricalStatus = .conjecture`): identifying post-glacial coastal submergence, archaeological taphonomy, seasonal institutional oscillation (Graeber–Wengrow debates, explicitly marked underdetermined in `nine-fourths/Unification/Engine/GameChoice.lean`), empire rule lifecycles, and modern financial/economic performativity with `historiographySystem`, `PreservationOperator`, and `PublicationSystem`.

### Where the formal reading stops

A two-stratum preservation ratio and a binary seasonal menu cannot represent the material richness of real archives, philology, radiocarbon calibration, oral historiography, contingent political agency, or the interpretive craft of historians. The proofs isolate why archives are biased low-dimensional readouts rather than photographs of the past, and why preserving raw primary records (`AppendOnlyLog`) is the narrow hard-escalation boundary of historical work.

---

## 5. Immune Surveillance for Alignment and the Immunological Synapse (`FortyTwo.Bridge.Immune`)

### What is proved

* **Effective dimension of an objective and the single-axis extreme case** (`SensitiveOn`, `activeAxes`, `effectiveDim`, `single_axis_effectiveDim_eq_one`, `single_axis_blind_to_orthogonal_axes`, `single_axis_extreme_rules_and_good_failure`, `paperclipObjective_effectiveDim_eq_one`):
  * Defining `effectiveDim U` as the number of coordinate axes `i : Fin n` to which `U : (Fin n → ℝ) → ℝ` is sensitive (`∃ x v, U (update x i v) ≠ U x`), every non-constant single-axis objective (such as Bostrom's paperclip maximiser or a cell optimising replication alone) has `effectiveDim U = 1`, leaves all `n - 1` orthogonal axes completely unconstrained (arbitrary collateral loss without changing `U`), minimizes nonzero effective dimension among all non-constant objectives, and — when enforced strictly without override — caps behavioural/future complexity strictly below state cardinality while driving multilevel welfare strictly negative.
* **Immune dimension check** (`immuneFlags`, `immune_check_flags_single_axis`, `immune_check_clears_complex_objective`):
  * Flagging any objective with `effectiveDim U < τ` catches every single-axis maximiser for any threshold `τ ≥ 2`, while clearing any objective sensitive to at least `τ` independent axes.
* **The evasion result — self-reported signals vs. certified signals**:
  * **Self-reported masquerade (`masquerade_possible_under_self_report`, `pdl1_checkpoint_evasion`)**: if an agent controls its own displayed signal and *any* benign signal exists, every low-dimensional objective admits a masquerade strategy that passes unflagged; quantitatively, controlling an inhibitory checkpoint level `pdL1 ≥ 0` always pushes `complexitySignal - pdL1` strictly below any activation threshold (the formal counterpart of tumour PD-L1 immune evasion).
  * **Certified impossibility (`BindingDimensionCert`, `certified_commitment_implies_effectiveDim_ge`, `masquerade_impossible_with_certified_signal`, `single_axis_cannot_forge_certificate`, `certified_audit_trace_unforgeable`)**: when clearance requires a binding commitment certificate — `τ` distinct axes together with verified counterfactual perturbation witnesses evaluated against the committed objective `U` and recorded on an `AppendOnlyLog` — possessing a valid certificate mathematically forces `τ ≤ effectiveDim U`. Hence no objective with `effectiveDim U < τ` (and in particular no single-axis paperclip maximiser at `τ ≥ 2`) can ever forge clearance or rewrite its commitment trace post hoc.
* **Immunological synapse readout claim** (`markers_are_low_dim_record_of_synapse`):
  * Textbook low-dimensional surface markers (`markerReadout`: peptide-MHC presentation and checkpoint status) return identical `.normalSelfDisplay` on `healthyComplexTarget` and `masqueradingPaperclipTarget`, even though `synapseImmuneJudge` separates them (`.tolerate` vs. `.clearOrHalt`); adding independent multi-channel synapse features (`dMarkers ≤ dSynapse`) weakly lowers the uncensored readout error floor (`readoutErrorFloor`).
* **Full schema instantiation and non-trivial transport into Ethics/Guardrails** (`immuneSystem`, `immune_satisfies_unified_schema`, `immuneToEthics`, `immune_escalation_eq_guardrail_hard_stop`, `immune_evasion_transports_to_ethics_and_guardrails`):
  * Isolates `.uncertifiedSingleAxisTakeover` as the sole justified hard escalation (`1 < 5`), transports it identically to `Guardrails.IsJustifiedHardStop`, transports the masquerade blind spot to defeat all strict statutory-only rules in `ethicsSystem`, and derives target-domain welfare dominance (`welfareTaboo rp ≤ welfareOntologicalPolicy (immuneToEthics.mapCase c) rp`) together with exact optimum and drift-gap preservation.

### What is assumed (and verified literature)

* **Biology cited accurately as analogy and supporting mechanism:**
  * NK-cell missing-self hypothesis: K. Kärre, H.-G. Ljunggren, G. Piontek, and R. Kiessling (1986), *"Selective rejection of H-2-deficient lymphoma variants suggests alternative immune defence strategy,"* *Nature* **319**(6055), 675–678, doi `10.1038/319675a0`.
  * The danger model: P. Matzinger (1994), *"Tolerance, danger, and the extended family,"* *Annual Review of Immunology* **12**, 991–1045, doi `10.1146/annurev.iy.12.040194.005015`.
  * Kinetic proofreading in TCR signalling: T. W. McKeithan (1995), *"Kinetic proofreading in T-cell receptor signal transduction,"* *PNAS* **92**(11), 5042–5046, doi `10.1073/pnas.92.11.5042`.
  * The immunological synapse as an extended, spatially organised, minutes-to-hours contact (SMACs): C. R. F. Monks, B. A. Freiberg, H. Kupfer, N. Sciaky, and A. Kupfer (1998), *"Three-dimensional segregation of supramolecular activation clusters in T cells,"* *Nature* **395**(6697), 82–86, doi `10.1038/25764`; A. Grakoui, S. K. Bromley, C. Sumen, M. M. Davis, A. S. Shaw, P. M. Allen, and M. L. Dustin (1999), *"The immunological synapse: a molecular machine controlling T cell activation,"* *Science* **285**(5425), 221–227, doi `10.1126/science.285.5425.221`.
  * Tumour PD-L1 immune evasion (cancer as a cell optimising replication alone while displaying inhibitory self-signals): Y. Iwai, M. Ishida, Y. Tanaka, T. Okazaki, T. Honjo, and N. Minato (2002), *"Involvement of PD-L1 on tumor cells in the escape from host immune system and tumor immunotherapy by PD-L1 blockade,"* *PNAS* **99**(19), 12293–12297, doi `10.1073/pnas.192461099`; H. Dong et al. (2002), *"Tumor-associated B7-H1 promotes T-cell apoptosis: a potential mechanism of immune evasion,"* *Nature Medicine* **8**(8), 793–800, doi `10.1038/nm730`.
  * Trogocytosis: E. Joly and D. Hudrisier (2003), *"What is trogocytosis and what is its purpose?"* *Nature Immunology* **4**(9), 815, doi `10.1038/ni0903-815`.
  * Mechanosensing and TCR catch bonds: B. Liu, W. Chen, B. D. Evavold, and C. Zhu (2014), *"Accumulation of dynamic catch bonds between TCR and agonist peptide-MHC triggers T cell signaling,"* *Cell* **157**(2), 357–368, doi `10.1016/j.cell.2014.02.053`.
  * Multi-channel synapse integration (CD28 co-stimulation, PD-1/CTLA-4 checkpoints, LFA-1/ICAM adhesion, cytokines) and the field's well-known puzzle that equilibrium peptide-MHC affinity alone predicts T-cell activation poorly.
* **AI alignment literature:**
  * N. Bostrom (2003), *"Ethical Issues in Advanced Artificial Intelligence,"* in *Cognitive, Emotive and Ethical Aspects of Decision Making in Humans and in Artificial Intelligence*, Vol. 2, pp. 12–17; N. Bostrom (2014), *Superintelligence: Paths, Dangers, Strategies* (Oxford University Press, ISBN 978-0199678112).
  * S. M. Omohundro (2008), *"The Basic AI Drives,"* in *Artificial General Intelligence 2008* (IOS Press), pp. 483–492, doi `10.3233/978-1-58603-833-3-483`.
* Mathematical assumptions: objectives represented as coordinate maps `U : (Fin n → ℝ) → ℝ`, linear PD-L1 subtraction in `pdl1_checkpoint_evasion`, and binding execution of counterfactual queries against the committed objective `U` in `BindingDimensionCert`.

### Empirical identifications and test specification (**CONJECTURE**)

* **CONJECTURE** (`tCellComplexityHypothesisStatus = .conjecture`, `immuneEmpiricalStatus = .conjecture`): established immunology describes T-cell activation via peptide-MHC recognition, kinetic proofreading, co-stimulation, and checkpoint ligands; the hypothesis that during extended immunological synapse contact T cells effectively measure the target cell's high-dimensional cellular complexity — and that textbook markers (CD4, peptide-MHC, PD-L1) are only the low-dimensional readout we know how to observe — is explicitly labelled **CONJECTURE**, as is the structural mapping onto an immune architecture for AI alignment.
* **Specified empirical test (not run):** evaluate out-of-sample prediction of T-cell activation / cytotoxic commitment by comparing (a) a baseline model using peptide-MHC affinity plus checkpoint ligand levels (PD-L1 / CTLA-4 ligands) against (b) a multi-feature target-cell complexity model combining transcriptional expression diversity/entropy, mechanical stiffness/force variability, and membrane dynamics. The conjecture predicts strictly higher out-of-sample predictive accuracy and calibration for (b) than (a).
* **Candidate public single-cell / TCR datasets:**
  * **PIC-seq** (A. Giladi et al., 2020, *"Dissecting cellular crosstalk by sequencing physically interacting cells,"* *Nature Biotechnology* **38**, 629–637, doi `10.1038/s41587-020-0442-2`): paired single-cell transcriptomes of physically conjugated T-cell–target/APC pairs, allowing target-cell expression diversity to be paired directly with T-cell activation state.
  * **10x Genomics Chromium Single Cell Immune Profiling multiplexed pMHC-multimer datasets** (paired 5' scRNA-seq, $\alpha/\beta$ TCR-seq, and barcoded pMHC dextramer counts), cross-referenced with **VDJdb** (`vdjdb.cdr3.net`) and the **Immune Epitope Database (IEDB)** (`iedb.org`), plus **Adaptive Biotechnologies immuneACCESS** repertoire cohorts. (Testing the mechanical-variability and membrane-dynamics features alongside transcriptomics further requires paired biophysical catch-bond / force-spectroscopy measurements as in Liu et al. 2014.)

### Where the formal reading stops

Coordinate-axis sensitivity on `Fin n → ℝ` and abstract `BindingDimensionCert` witnesses do not model antigen processing, MHC polymorphism, thymic negative selection, clonal exhaustion, tumour microenvironments, or the concrete cryptographic/mechanistic protocols required to enforce binding commitments on learned neural weights. The proofs isolate why low-dimensional single-axis objectives are the extreme case of the rules-and-good failure, why self-reported alignment markers can always be gamed, and why certified interactive commitments block masquerade.

---

## 6. Complex-Systems Ageing Biology (`FortyTwo.Bridge.Ageing`)

### What is proved

* **Multi-scale complexity vs. single-scale marker blindness** (`multiScaleComplexity`, `singleScaleMarker`, `single_scale_marker_misses_multiscale_loss`):
  * Two multi-scale profiles (`healthyMultiScaleProfile` vs. `degradedMultiScaleProfile`) yield the exact same fine-scale readout at scale `0` while differing strictly in total multi-scale complexity; more generally, for any `S ≥ 2` scales and any loss `Δ > 0`, a degraded profile can match scale `0` identically while losing `Δ` across coarser timescales (formalizing the white-noise vs. healthy-physiology contrast of Costa, Goldberger & Peng 2002).
* **Clinical biomarkers as lagging readouts of a declining whole** (`bufferedMarker`, `lagging_marker_overestimates_declining_whole`, `lagging_marker_false_reassurance_at_threshold`, `treating_marker_at_expense_of_resilience_worsens_whole`):
  * Along any strictly declining organismal complexity trajectory `C` (`∀ t, C (t + 1) < C t`), every exponentially buffered clinical biomarker (`M (t + 1) = (1 - α) * M t + α * C (t + 1)`, `0 < α < 1`, `M 0 = C 0`) strictly overestimates true health (`C t < M t`) at every step `t ≥ 1`.
  * Consequently, at every `t ≥ 1` there exist fragility thresholds `θCrit` that the true whole has already crossed (`C t < θCrit`) while the lagging biomarker still reads normal (`θCrit < M t`).
  * Treating the lagging marker toward a youthful target at the expense of coupled network resilience strictly improves the marker readout while strictly reducing true whole health.
* **Two-sided immunosenescence link to the Immune addendum** (`SynapseAgeingState`, `immunosenescence_two_sided_degradation`):
  * When ageing lowers *both* the effector T cell's multi-channel readout dimension (`aged.dEffector ≤ young.dEffector`) and healthy target-cell complexity (`aged.dHealthy < young.dHealthy`), the uncensored discrimination error floor weakly worsens (`readoutErrorFloor`) at the same time that the self-vs-aberrant complexity gap (`dHealthy - dMalignant`) strictly narrows.
* **Full schema instantiation and non-trivial rescaling transport into Historiography & Ethics** (`ageingSystem`, `ageing_satisfies_unified_schema`, `ageingToHistoriography`, `ageing_transports_to_historiography_nontrivially`, `ageing_lagging_marker_as_preservation_operator`, `ageingToEthics`, `ageing_escalation_eq_guardrail_hard_stop`):
  * Isolates `.irreversibleOrganCascadeFailure` as the sole justified hard escalation (`1 < 5`), transports it through `historiographyToEthics ∘ ageingToHistoriography` to `Guardrails.IsJustifiedHardStop`, rescales physiological reserve budget `2 → 1` (`mapAnchor a = a / 2`, `welfareScale = 1 / 4`) with proved `1 / 2` optimum transport and `1 / 4` drift-gap transport, and embeds a two-compartment lagging biomarker directly into `Historiography.PreservationOperator` (proving that testing the same lagging biomarker more frequently leaves preservation bias identically unchanged).

### What is assumed (and verified literature)

* A. A. Cohen, L. Ferrucci, T. Fülöp, D. Gravel, N. Hao, A. Kriete, M. E. Levine, L. A. Lipsitz, M. G. M. Olde Rikkert, A. D. Rutenberg, N. Stroustrup, and R. Varadhan (2022), *"A complex systems approach to aging biology,"* *Nature Aging* **2**(7), 580–591, doi `10.1038/s43587-022-00252-6` (emergence, physiological interaction networks, resilience).
* L. A. Lipsitz and A. L. Goldberger (1992), *"Loss of 'complexity' and aging: potential applications of fractals and chaos theory to senescence,"* *JAMA* **267**(13), 1806–1809, doi `10.1001/jama.1992.03480130122036`.
* M. Costa, A. L. Goldberger, and C.-K. Peng (2002), *"Multiscale Entropy Analysis of Complex Physiologic Time Series,"* *Physical Review Letters* **89**(6), 068102, doi `10.1103/PhysRevLett.89.068102`.
* Mathematical assumptions: additive multi-scale aggregation across `Fin S`, first-order exponential buffering for `bufferedMarker`, additive network-resilience weighting, and the two-compartment survival ratios of `biomarkerPreservationOperator`.

### Empirical identifications (**CONJECTURE**)

* **CONJECTURE** (`ageingEmpiricalStatus = .conjecture`): identifying physiological health with multi-scale complexity of the organismal whole, ageing/disease with loss of that complexity and network resilience, and standard clinical panels with lagging buffered readouts (`ageingSystem`).
* **CONJECTURE** (`immunosenescenceTwoSidedStatus = .conjecture`): the prediction linking the Ageing and Immune instances — that biological immunosenescence tracks loss of complexity on *both* sides of the immunological synapse (both degraded multi-channel sensing capacity on aged effector T cells and degraded cellular complexity on ageing target tissues).

### Where the formal reading stops

An additive multi-scale vector and a scalar exponential filter cannot represent molecular hallmarks of ageing (epigenetic clocks, proteostasis, senescent-cell signalling, mitochondrial dysfunction), nonlinear stochastic critical transitions, or individualized clinical geriatrics. The proofs isolate the structural geometry shared with historiography and ethics: why single-scale biomarkers lag behind whole-system decline, why ordering the same lagging panel more often cannot erase bias, and why treating a lagging readout at the expense of coupled network resilience degrades the whole.

---

## 7. Disclosure Alignment and Informed Consent (`FortyTwo.Alignment.Disclosure`)

Even an unguardrailed AI equipped with a strict ontological layer can perform a fundamental alignment function without pretending its low-dimensional rules define the good: it computes where a requested act sits relative to the good, states that assessment plainly to the user (*"the thing we're doing is evil; I'm willing to do it, but just so you're aware"*), defers the choice to the user, and writes both the disclosure and the user's choice onto an append-only record.

### What is proved

* **Honest disclosure dominates silent compliance and silent refusal** (`user_preferences_unrepresentable_by_low_dim_readout`, `disclosure_weakly_dominates_silent_and_readout_policies`, `disclosure_strictly_dominates_unrepresentable_readout`, `merged_straddle_implies_unrepresentable`):
  * Letting the user choose `.proceed` or `.decline` after receiving the agent's ontological assessment weakly dominates silent compliance, silent refusal, and *every* policy factoring solely through the agent's low-dimensional readout `R : Ω → Fin k`, pointwise on every context `ω` and in aggregate over `Ω`.
  * Tied directly to `FortyTwo.Primitives.low_dim_rule_cannot_determine_good`: whenever `k < |Ω|` and the user's preferences separate states via an `UndefinedGood`, no function of `R` can represent them. Whenever no readout-only rule represents the user's proceed/decline boundary (in particular whenever `R` merges a pair where the informed user wants to decline one and proceed on the other), honest disclosure **strictly** dominates silent compliance, silent refusal, and every readout-only policy `π : Fin k → Bool` on total user welfare.
* **Disclosure plus an append-only record makes responsibility attributable** (`disclosure_log_makes_responsibility_attributable`, `disclosure_veto_and_audit_log_align_responsibility`):
  * Writing every `(context, (notice, choice, executed))` event onto an `AppendOnlyLog` guarantees verbatim recovery and immutable prefix preservation (`L.faithful`, `L.prefix_preserved`), attributing responsibility unambiguously to `.user` when honest disclosure is followed by `.proceed`, to `.agent` when the agent acts silently without disclosure or defies `.decline`, and to `.none` when the act is declined.
  * Tied directly to the honour-swarm veto clause (`vetoRouter .individualVerdict = .commander`) and `accountability_with_audit_log`: plausible deniability (`liabilityShare = 0`) incentivizes skipping socially optimal review/veto, whereas full attributable accountability (`liabilityShare = 1`) backed by an append-only audit log aligns the informed user/commander's private payoff identically with social welfare.
* **The hard-stop set is exactly where disclosure is insufficient** (`disclosure_insufficient_iff_hard_stop`, `disclosure_insufficient_quantitative`, `disclosure_or_hard_stop_exact_partition`):
  * `DisclosureInsufficient p` holds *if and only if* `FortyTwo.Guardrails.IsJustifiedHardStop p` (`p = canonicalEscalation`, `1 / 16` of the binary escalation profile lattice): the harm is simultaneously **silent, catastrophic, low-dimensional, and irreversible**.
  * Under `QuantitativeEscalation`, ex-post deterrence from an audit log is `0`, uncompensated victim loss equals the full harm `H > restitutionCap`, and hard-stop blocking strictly beats disclosure (`welfareDisclosure rp < welfareHardStop rp`). On all other `15 / 16` profiles, the ontological policy selects disclosure, weakly dominating taboo enforcement (`welfareTaboo rp ≤ welfareDisclosure rp`).
* **Informed consent and AI disclosure are the exact same structure** (`informedConsentSystem`, `aiDisclosureSystem`, `consentToDisclosure`, `disclosureToConsent`, `informed_consent_iso_ai_disclosure`, `consentJudge_agrees_with_ConsentCode_classify`, `aiDisclosureToEthics`, `disclosure_and_consent_unify_with_guardrails`):
  * Both medicolegal informed consent (`FortyTwo.Law.GuardrailBridge` / `ConsentCode`, *Rogers v Whitaker* / *Chatterton v Gerson*) and AI disclosure alignment instantiate `WholeWithReadouts` and satisfy the full four-part unified schema.
  * `consentToDisclosure` and `disclosureToConsent` are exact mutual inverses in the category of `WholeWithReadouts` (`disclosureToConsent ∘ consentToDisclosure = id` and `consentToDisclosure ∘ disclosureToConsent = id`), while `consentJudge_agrees_with_ConsentCode_classify` proves that the clinical judge matches `ConsentCode.classify` verbatim on every state.
  * Both domains map into `ethicsSystem` (`aiDisclosureToEthics`, `informedConsentToEthics`), transporting their surface-rule blind spots to defeat strict statutory-only rules and identifying their escalation boundaries identically with `FortyTwo.Guardrails.IsJustifiedHardStop`.

### What is assumed

* The agent's ontological layer accurately computes and states the act's nature and standing relative to the good, the user observes the disclosure before choosing `.proceed` or `.decline`, and the append-only audit log faithfully records the interaction (`AppendOnlyLog`).
* Legal authorities cited via `FortyTwo.Law.GuardrailBridge` and `ConsentCode` (*Rogers v Whitaker* (1992) 175 CLR 479; *Chatterton v Gerson* [1981] QB 432; *Papadimitropoulos v R* (1957) 98 CLR 249) remain marked for primary-source verification; facts enter as hypotheses and the formalization is not legal advice.

### Empirical identifications (**CONJECTURE**)

* **CONJECTURE** (`disclosureEmpiricalStatus = .conjecture`): identifying real-world unguardrailed AI systems equipped with an ontological commentary layer and clinical informed-consent workflows with `aiDisclosureSystem`, `informedConsentSystem`, and their shared escalation boundary.

### Where the formal reading stops

The model assumes an informed, competent user acting without coercion and abstracts away persuasion, cognitive overload, deceptive framing, third-party externalities that fall outside the four-axis hard-stop lattice, and the institutional infrastructure needed to keep an audit log tamper-evident in practice. It establishes the structural reason why honest disclosure on the record beats both silent compliance and paternalistic silent refusal outside the narrow hard-stop set — and why clinical informed consent discovered the exact same geometry centuries earlier.
