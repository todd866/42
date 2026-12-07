//! Differential tests verifying `published-papers` bit-for-bit against Lean 4 golden vectors
//! exported from Lean 4 and checking published tables/figures.

use published_papers::Rational;
use published_papers::beyond_bayesian::{
    bayes_cue_q, capped_time_q, classify_interval_q, stored_weight_q,
};
use published_papers::coherence_time::{
    alpha_entrainment_reduction_q, deff_compound_q, deff_saturation_q, invert_von_mises_kappa,
    participation_ratio_q, tau_coh_int_q, tau_coh_table1, tau_power_q, tau_snr_q, tau_subj_q,
    von_mises_p1,
};
use published_papers::falsifiability::{
    energy_ratio_q, eq1_fraction_q, f1_entropy_fraction, johnson_nyquist_mean_sq_q,
    johnson_nyquist_vrms, landauer_energy_j, predictability_horizon, specification_bits,
};
use published_papers::intelligence::{
    collapse_bits_and_energy, d_crit_q, h_dyn_q, i_gain, meg_deff_q, power_bit_rate_ceiling,
    vas_2d_paper_min_steps,
};
use published_papers::ipi_thermodynamic_foundation::{
    deff_f64, det_ratio_q, geom_cost_f64, rel_fisher_gap_q, struct_info_nats,
};
use published_papers::json::{JsonValue, parse_json};
use published_papers::maxwell_timing::{
    appendix_a1_endpoints_q, degeneracy_exponent_factor_q, factorial_i128,
    ispc_witness_quad_form_q, log10_path_degeneracy, multinom_count_q, projection_bound_nats,
    refinement_ratio_q, stirling_log2_lower, trb_log2_factorial, trb_uniform_reset_energy,
};

const GOLDEN_JSON: &str = include_str!("golden/published_papers_ref.json");

fn get_obj<'a>(
    parent: &'a JsonValue,
    key: &str,
) -> &'a std::collections::BTreeMap<String, JsonValue> {
    parent
        .as_object()
        .expect("JSON object")
        .get(key)
        .and_then(JsonValue::as_object)
        .expect(key)
}

fn get_rat(obj: &std::collections::BTreeMap<String, JsonValue>, key: &str) -> Rational {
    obj.get(key)
        .expect(key)
        .as_rational()
        .expect("valid canonical rational")
}

#[test]
fn coherence_time_lean_golden_exact_q() {
    let root = parse_json(GOLDEN_JSON).expect("valid golden JSON");
    assert_eq!(
        root.as_object()
            .expect("root object")
            .get("schema")
            .and_then(JsonValue::as_str),
        Some("published_papers_lean_golden_v1")
    );

    let ct = get_obj(&root, "coherence_time");

    // Figure 3: compound-symmetry D_eff(N, r) and saturations 1/r^4
    let r07 = Rational::new(7, 10).expect("7/10");
    let r03 = Rational::new(3, 10).expect("3/10");
    let gamma = deff_compound_q(50, r07).expect("gamma D_eff");
    let alpha = deff_compound_q(500, r03).expect("alpha D_eff");
    let fold = alpha.checked_div(gamma).expect("fold ratio");
    assert_eq!(gamma, get_rat(ct, "fig3_gamma_deff"));
    assert_eq!(alpha, get_rat(ct, "fig3_alpha_deff"));
    assert_eq!(fold, get_rat(ct, "fig3_fold_ratio"));
    assert_eq!(
        deff_saturation_q(r03).expect("sat 0.3"),
        get_rat(ct, "fig3_sat_r03")
    );
    assert_eq!(
        deff_saturation_q(r07).expect("sat 0.7"),
        get_rat(ct, "fig3_sat_r07")
    );
    assert!((gamma.to_f64() - 3.917).abs() < 0.002);
    assert!((alpha.to_f64() - 99.169).abs() < 0.002);
    assert!((fold.to_f64() - 25.32).abs() < 0.01);

    // Figure 4: pharmacological quadrant ratios (Eq. 11)
    let base =
        tau_subj_q(Rational::from_int(5), Rational::new(11, 2).expect("11/2")).expect("base");
    let psych =
        tau_subj_q(Rational::new(17, 2).expect("17/2"), Rational::from_int(2)).expect("psych");
    let anaesth = tau_subj_q(
        Rational::new(3, 2).expect("3/2"),
        Rational::new(7, 2).expect("7/2"),
    )
    .expect("anaesth");
    let stim = tau_subj_q(Rational::from_int(6), Rational::from_int(9)).expect("stim");
    let delir =
        tau_subj_q(Rational::new(19, 5).expect("19/5"), Rational::from_int(2)).expect("delir");
    assert_eq!(base, get_rat(ct, "fig4_baseline"));
    assert_eq!(psych, get_rat(ct, "fig4_psychedelics"));
    assert_eq!(anaesth, get_rat(ct, "fig4_anaesthetics"));
    assert_eq!(stim, get_rat(ct, "fig4_stimulants"));
    assert_eq!(delir, get_rat(ct, "fig4_deliriants"));
    assert!(stim < base, "stimulant compresses under Eq. (11)");
    assert!(delir > base, "deliriant dilates under Eq. (11)");

    // Exact integer-exponent coherence time (Eq. 3)
    assert_eq!(
        tau_coh_int_q(Rational::from_int(126), r07, 7).expect("tau_coh M=8"),
        get_rat(ct, "tau_coh_int_m8_p07")
    );
    assert_eq!(
        tau_coh_int_q(Rational::from_int(126), r07, 5).expect("tau_coh M=6"),
        get_rat(ct, "tau_coh_int_m6_p07")
    );

    // Power & SNR timescales (§2.1, §2.4)
    let tau_pow_land = tau_power_q(
        Rational::new(3, 10_i128.pow(21)).expect("3e-21"),
        Rational::from_int(50),
        Rational::new(1, 10_000).expect("1e-4"),
    )
    .expect("tau_power Landauer");
    let tau_pow_bio = tau_pow_land
        .checked_mul(Rational::from_int(10_000_000))
        .expect("tau_power bio");
    assert_eq!(tau_pow_land, get_rat(ct, "tau_power_landauer"));
    assert_eq!(tau_pow_bio, get_rat(ct, "tau_power_bio"));
    assert_eq!(
        tau_snr_q(
            Rational::from_int(8),
            Rational::new(1, 1000).expect("1e-3"),
            Rational::new(4, 10).expect("0.4"),
        )
        .expect("tau_snr"),
        get_rat(ct, "tau_snr_example")
    );

    // Alpha entrainment 20% shift -> 1/6 reduction (§4.3 audit)
    assert_eq!(
        alpha_entrainment_reduction_q(Rational::new(1, 5).expect("1/5")).expect("alpha red"),
        get_rat(ct, "alpha_entrainment_20pct_reduction")
    );

    // Audit Gaussian diag(1, 0.01) PR = 10201 / 10001
    let pr_input: Vec<Rational> = ct
        .get("audit_pr_input")
        .and_then(JsonValue::as_array)
        .expect("audit_pr_input")
        .iter()
        .map(|v| v.as_rational().expect("rat"))
        .collect();
    assert_eq!(
        participation_ratio_q(&pr_input).expect("PR"),
        get_rat(ct, "audit_anisotropic_gaussian_pr")
    );
}

#[test]
fn coherence_time_table1_and_audit_correction() {
    let pi = core::f64::consts::PI;

    // Section 3.1 worked examples: r = 0.7 -> ~54 ms, r = 0.8 -> ~27 ms
    let t_r07 = tau_coh_table1(8, 0.7, pi / 2.0, 126.0, 0.7).expect("r=0.7") * 1000.0;
    let t_r08 = tau_coh_table1(8, 0.8, pi / 2.0, 126.0, 0.7).expect("r=0.8") * 1000.0;
    assert!((t_r07 - 54.13).abs() < 0.05, "r=0.7 got {t_r07}");
    assert!((t_r08 - 27.38).abs() < 0.05, "r=0.8 got {t_r08}");

    // Table 1 rows (ms):
    // Base (39), Lower M (25), Higher M (61), Lower r (75), Higher r (19),
    // Narrower eps=pi/3 (published 105 ms; audit exact 162.88 ms!), Faster lambda (26)
    let base = tau_coh_table1(8, 0.75, pi / 2.0, 126.0, 0.7).expect("base") * 1000.0;
    let low_m = tau_coh_table1(6, 0.75, pi / 2.0, 126.0, 0.7).expect("low_m") * 1000.0;
    let high_m = tau_coh_table1(10, 0.75, pi / 2.0, 126.0, 0.7).expect("high_m") * 1000.0;
    let low_r = tau_coh_table1(8, 0.65, pi / 2.0, 126.0, 0.7).expect("low_r") * 1000.0;
    let high_r = tau_coh_table1(8, 0.85, pi / 2.0, 126.0, 0.7).expect("high_r") * 1000.0;
    let narrow_eps = tau_coh_table1(8, 0.75, pi / 3.0, 126.0, 0.7).expect("narrow_eps") * 1000.0;
    let fast_lam = tau_coh_table1(8, 0.75, pi / 2.0, 189.0, 0.7).expect("fast_lam") * 1000.0;

    assert!((base - 38.87).abs() < 0.05);
    assert!((low_m - 24.69).abs() < 0.05);
    assert!((high_m - 61.20).abs() < 0.05);
    assert!((low_r - 74.53).abs() < 0.05);
    assert!((high_r - 18.72).abs() < 0.05);
    // Verified 2026-09-05 audit correction: published 105 ms -> exact 162.883 ms
    let kappa_075 = invert_von_mises_kappa(0.75).expect("kappa(0.75)");
    assert!((kappa_075 - 2.369_301_177_3).abs() < 1e-7);
    let p1_narrow = von_mises_p1(pi / 3.0, kappa_075).expect("p1(pi/3)");
    assert!((p1_narrow - 0.539_752_430_3).abs() < 1e-7);
    assert!((narrow_eps - 162.883).abs() < 0.01);
    assert!((fast_lam - 25.91).abs() < 0.05);

    // Joint corners (§3.1 line 472): optimistic ~9.77 ms (pub 10), pessimistic 282.69 ms (pub 190)
    let opt = tau_coh_table1(6, 0.85, pi / 2.0, 189.0, 0.7).expect("opt") * 1000.0;
    let pess = tau_coh_table1(10, 0.65, pi / 2.0, 63.0, 0.7).expect("pess") * 1000.0;
    assert!((opt - 9.77).abs() < 0.05);
    assert!((pess - 282.69).abs() < 0.05);
}

#[test]
fn maxwell_timing_lean_golden_and_tables() {
    let root = parse_json(GOLDEN_JSON).expect("valid golden JSON");
    let mt = get_obj(&root, "maxwell_timing");

    assert_eq!(
        factorial_i128(10).expect("10!"),
        mt.get("ten_factorial")
            .and_then(JsonValue::as_i128)
            .expect("ten_factorial")
    );
    assert_eq!(
        multinom_count_q(&[2, 2, 2]).expect("multinom 2,2,2"),
        get_rat(mt, "multinom_2_2_2")
    );
    assert_eq!(
        multinom_count_q(&[3, 2, 1]).expect("multinom 3,2,1"),
        get_rat(mt, "multinom_3_2_1")
    );
    assert_eq!(
        degeneracy_exponent_factor_q(Rational::from_int(50), Rational::from_int(2)).expect("50/2"),
        get_rat(mt, "neural_deff_over_kappa")
    );
    assert_eq!(
        refinement_ratio_q(Rational::from_int(20), Rational::new(1, 10).expect("0.1"))
            .expect("200"),
        get_rat(mt, "neural_refinement_ratio")
    );
    assert_eq!(
        ispc_witness_quad_form_q().expect("ispc witness"),
        get_rat(mt, "ispc_witness_quad_form")
    );
    let (a1_lo, a1_hi) = appendix_a1_endpoints_q().expect("A.1 endpoints");
    assert_eq!(a1_lo, get_rat(mt, "appendix_a1_low"));
    assert_eq!(a1_hi, get_rat(mt, "appendix_a1_high"));

    // Lemma 2.1 M=10 TRB benchmark at T = 300 K
    let bits_10 = trb_log2_factorial(10).expect("log2(10!)");
    let stirling_10 = stirling_log2_lower(10).expect("stirling 10");
    assert!((bits_10 - 21.791_061).abs() < 1e-4);
    assert!(stirling_10 < bits_10);
    let e_10 = trb_uniform_reset_energy(10, 300.0).expect("E_min(10)");
    assert!((e_10 - 6.256e-20).abs() < 1e-22);

    // Theorem 3.1 & §6.7 refutation: biased binary [0.75, 0.25] -> [1.0]
    let full_bound = projection_bound_nats(&[0.75, 0.25], &[1.0]).expect("full bound");
    let typical_set = 2.0_f64.ln();
    assert!(
        full_bound < typical_set,
        "typical-set overestimates biased binary"
    );
    assert!((full_bound - 0.562_335_144_6).abs() < 1e-8);

    // §4.2 neural worked example: log10(Omega) = 25 * log10(200) = 57.52575
    let neural_log10 = log10_path_degeneracy(50.0, 2.0, 200.0).expect("neural log10");
    assert!((neural_log10 - 57.525_75).abs() < 1e-4);

    // Table A.1 audit: (30, 2, 200) -> 34.515 (rounds to 35 vs printed 34);
    // (50, 2, 500) -> 67.474 (rounds to 67 vs printed 68)
    let tab_30_2_200 = log10_path_degeneracy(30.0, 2.0, 200.0).expect("30,2,200");
    let tab_50_2_500 = log10_path_degeneracy(50.0, 2.0, 500.0).expect("50,2,500");
    assert_eq!(tab_30_2_200.round() as i64, 35);
    assert_eq!(tab_50_2_500.round() as i64, 67);
}

#[test]
fn falsifiability_lean_golden_and_audit_scales() {
    let root = parse_json(GOLDEN_JSON).expect("valid golden JSON");
    let fl = get_obj(&root, "falsifiability");

    assert_eq!(
        eq1_fraction_q(10, 4).expect("1e-4"),
        get_rat(fl, "eq1_k10_n4")
    );
    assert_eq!(
        eq1_fraction_q(10, 12).expect("1e-12"),
        get_rat(fl, "eq1_k10_n12")
    );
    assert_eq!(
        energy_ratio_q(
            Rational::new(5, 10_i128.pow(20)).expect("5e-20"),
            Rational::new(3, 10_i128.pow(21)).expect("3e-21"),
        )
        .expect("ATP/Landauer"),
        get_rat(fl, "atp_over_landauer_pub")
    );

    let kb = Rational::new(1_380_649, 10_i128.pow(29)).expect("k_B");
    let jn_1m_100 = johnson_nyquist_mean_sq_q(
        kb,
        Rational::from_int(310),
        Rational::from_int(1_000_000),
        Rational::from_int(100),
    )
    .expect("JN 1M 100Hz");
    let jn_10m_1k = johnson_nyquist_mean_sq_q(
        kb,
        Rational::from_int(310),
        Rational::from_int(10_000_000),
        Rational::from_int(1_000),
    )
    .expect("JN 10M 1kHz");
    assert_eq!(jn_1m_100, get_rat(fl, "jn_meansq_1mohm_100hz"));
    assert_eq!(jn_10m_1k, get_rat(fl, "jn_meansq_10mohm_1khz"));

    // Audit F1: 1 / (100 log2 10) = 0.0030103 vs Eq. (1) 1e-100
    let f1 = f1_entropy_fraction(10, 100).expect("F1");
    assert!((f1 - 0.003_010_3).abs() < 1e-6);

    // §3.3 Landauer energy at 310 K: 2.9667e-21 J (pub 3.0e-21 J); ATP ratio 16.85 (pub 17)
    let e_l = landauer_energy_j(310.0).expect("Landauer 310K");
    assert!((e_l - 2.966_678e-21).abs() < 1e-25);
    assert!((5e-20 / e_l - 16.854).abs() < 0.01);

    // §4.1 Heisenberg factor-of-2 shift equals (ln 2) / lambda
    let t_exact = predictability_horizon(0.5, 1.0, 0.5e-15).expect("exact");
    let t_dropped = predictability_horizon(0.5, 1.0, 1.0e-15).expect("dropped");
    assert!(((t_exact - t_dropped) - core::f64::consts::LN_2 / 0.5).abs() < 1e-12);

    // §4.2 Eq. (5) specification bits: n=100, L/dx=10 -> 332.193 bits
    let bits = specification_bits(100, 10.0, 1.0).expect("spec bits");
    assert!((bits - 332.192_809).abs() < 1e-4);

    // §6.1 Johnson–Nyquist audit: 1 MOhm, 100 Hz -> 1.308 uV (>> printed 1e-10 V)
    let vrms_1m = johnson_nyquist_vrms(310.0, 1e6, 100.0).expect("Vrms 1M");
    assert!((vrms_1m - 1.308_4e-6).abs() < 1e-9);
    assert!((vrms_1m * vrms_1m - jn_1m_100.to_f64()).abs() < 1e-24);
}

#[test]
fn intelligence_lean_golden_and_worked_examples() {
    let root = parse_json(GOLDEN_JSON).expect("valid golden JSON");
    let intel = get_obj(&root, "intelligence");

    let meg = meg_deff_q(Rational::new(3, 10).expect("0.3"), 250, 4).expect("meg");
    let d_mid = d_crit_q(
        Rational::from_int(100),
        Rational::new(1, 10).expect("0.1"),
        Rational::new(6, 10).expect("0.6"),
        Rational::new(10, 3).expect("10/3"),
    )
    .expect("d_mid");
    let d_lo = d_crit_q(
        Rational::from_int(100),
        Rational::new(1, 10).expect("0.1"),
        Rational::new(6, 10).expect("0.6"),
        Rational::from_int(30),
    )
    .expect("d_lo");
    let d_hi = d_crit_q(
        Rational::from_int(100),
        Rational::ONE,
        Rational::new(6, 10).expect("0.6"),
        Rational::from_int(30),
    )
    .expect("d_hi");
    let h_meg = h_dyn_q(
        Rational::new(6, 10).expect("0.6"),
        Rational::from_int(3),
        Rational::from_int(300),
        Rational::new(1, 10).expect("0.1"),
    )
    .expect("h_meg");

    assert_eq!(meg, get_rat(intel, "meg_deff"));
    assert_eq!(d_mid, get_rat(intel, "cortex_dcrit_mid"));
    assert_eq!(d_lo, get_rat(intel, "cortex_dcrit_lo"));
    assert_eq!(d_hi, get_rat(intel, "cortex_dcrit_hi"));
    assert_eq!(h_meg, get_rat(intel, "cortex_hdyn_meg"));
    assert_eq!(
        meg.checked_div(d_hi).expect("ratio lo"),
        get_rat(intel, "cortex_ratio_lo")
    );
    assert_eq!(
        meg.checked_div(d_lo).expect("ratio hi"),
        get_rat(intel, "cortex_ratio_hi")
    );

    // §3.4-3.5 2D VAS BFS exact minimum is 8 (disproving published 4)
    let min_steps = vas_2d_paper_min_steps((5, 5)).expect("reachable");
    assert_eq!(
        i128::from(min_steps),
        intel
            .get("vas_2d_min_steps")
            .and_then(JsonValue::as_i128)
            .expect("vas_2d_min_steps")
    );

    // §4.3 collapse 1000 -> 10: 6.6439 bits, 1.971e-20 J (rounds to 2.0e-20 vs pub 1.9e-20)
    let (bits, energy) = collapse_bits_and_energy(1000.0, 10.0, 310.0).expect("collapse");
    assert!((bits - 6.643_856).abs() < 1e-4);
    assert!((energy - 1.971e-20).abs() < 1e-22);

    // §5.1 brain power bit-rate ceiling at 20 W, 310 K: 6.7415e21 bits/s
    let rate = power_bit_rate_ceiling(20.0, 310.0).expect("rate");
    assert!((rate - 6.7415e21).abs() < 1e18);

    // §5.2 I_gain monotonicity
    assert!(i_gain(0.5).expect("0.5") < i_gain(0.8).expect("0.8"));
}

#[test]
fn ipi_thermodynamic_foundation_lean_golden_and_fig2() {
    let root = parse_json(GOLDEN_JSON).expect("valid golden JSON");
    let ipi = get_obj(&root, "ipi_thermodynamic_foundation");

    let spec_a = [
        Rational::from_int(100),
        Rational::from_int(100),
        Rational::ONE,
    ];
    let spec_b = [Rational::from_int(10), Rational::ONE, Rational::ONE];
    let pr_a = participation_ratio_q(&spec_a).expect("PR A");
    let pr_b = participation_ratio_q(&spec_b).expect("PR B");
    let dr_a = det_ratio_q(&spec_a).expect("detRatio A");
    let dr_b = det_ratio_q(&spec_b).expect("detRatio B");
    assert_eq!(pr_a, get_rat(ipi, "counterexample_a_pr"));
    assert_eq!(pr_b, get_rat(ipi, "counterexample_b_pr"));
    assert_eq!(dr_a, get_rat(ipi, "counterexample_a_det_ratio"));
    assert_eq!(dr_b, get_rat(ipi, "counterexample_b_det_ratio"));
    assert!(pr_b < pr_a && dr_b < dr_a);

    let iso3 = [Rational::ONE, Rational::ONE, Rational::ONE];
    let mut confined10 = vec![Rational::ONE];
    let s001 = Rational::new(1, 100).expect("1/100");
    for _ in 0..9 {
        confined10.push(s001);
    }
    assert_eq!(
        rel_fisher_gap_q(&iso3).expect("iso3"),
        get_rat(ipi, "rel_fisher_gap_iso3")
    );
    assert_eq!(
        rel_fisher_gap_q(&confined10).expect("confined10"),
        get_rat(ipi, "rel_fisher_gap_d10_s001")
    );

    // Fig. 2 relaxation (D = 20, Sigma_0 = diag(1, 1e-4, ..., 1e-4), Sigma(t) = Sigma_0 + 2*t*I)
    let mut eigs_t0 = vec![1.0 + 2.0 * 1e-3];
    for _ in 0..19 {
        eigs_t0.push(1e-4 + 2.0 * 1e-3);
    }
    let mut eigs_t100 = vec![1.0 + 200.0];
    for _ in 0..19 {
        eigs_t100.push(1e-4 + 200.0);
    }
    let deff_t0 = deff_f64(&eigs_t0).expect("deff t0");
    let deff_t100 = deff_f64(&eigs_t100).expect("deff t100");
    let istruct_bits_t0 = struct_info_nats(&eigs_t0).expect("I t0") / core::f64::consts::LN_2;
    let istruct_bits_t100 = struct_info_nats(&eigs_t100).expect("I t100") / core::f64::consts::LN_2;
    assert!((deff_t0 - 1.0811).abs() < 1e-3);
    assert!((deff_t100 - 20.0).abs() < 1e-3);
    assert!((istruct_bits_t0 - 41.878).abs() < 0.01);
    assert!(istruct_bits_t100 < 1e-4);

    // Geometric contraction cost sign check: contracting > 0, isometric = 0, expanding < 0
    assert!((geom_cost_f64(&[1.0; 10]).expect("iso")).abs() < 1e-15);
    assert!(geom_cost_f64(&[0.5; 10]).expect("contract") > 6.9);
    assert!(geom_cost_f64(&[2.0; 10]).expect("expand") < -6.9);
}

#[test]
fn beyond_bayesian_lean_golden_exact_q() {
    let root = parse_json(GOLDEN_JSON).expect("valid golden JSON");
    let bb = get_obj(&root, "beyond_bayesian");

    let r4 = Rational::from_int(4);
    let r1 = Rational::ONE;
    let r10 = Rational::from_int(10);
    let r0 = Rational::ZERO;
    let w1 = Rational::new(4, 5).expect("4/5");
    let w2 = Rational::new(1, 5).expect("1/5");

    let base_b = bayes_cue_q(r4, r1, r10, r0).expect("base bayes");
    let base_s = stored_weight_q(w1, w2, r10, r0).expect("base stored");
    let shift_b = bayes_cue_q(r1, r4, r10, r0).expect("shift bayes");
    let shift_s = stored_weight_q(w1, w2, r10, r0).expect("shift stored");
    assert_eq!(base_b, base_s);
    assert_ne!(shift_b, shift_s);
    assert_eq!(base_b, get_rat(bb, "cue_baseline_bayes"));
    assert_eq!(base_s, get_rat(bb, "cue_baseline_stored"));
    assert_eq!(shift_b, get_rat(bb, "cue_shifted_bayes"));
    assert_eq!(shift_s, get_rat(bb, "cue_shifted_stored"));

    let t_succ = capped_time_q(true, Rational::from_int(3), Rational::from_int(5));
    let t_fail = capped_time_q(false, Rational::ONE, Rational::from_int(5));
    assert!(t_succ < t_fail);
    assert_eq!(t_succ, get_rat(bb, "capped_time_success_3_of_5"));
    assert_eq!(t_fail, get_rat(bb, "capped_time_fail_1_of_5"));

    let m = Rational::new(1, 100).expect("0.01");
    assert_eq!(
        classify_interval_q(
            Rational::new(6, 100).expect("0.06"),
            Rational::new(7, 100).expect("0.07"),
            m
        )
        .as_str(),
        bb.get("interval_added_power")
            .and_then(JsonValue::as_str)
            .expect("added_power")
    );
    assert_eq!(
        classify_interval_q(
            Rational::new(-1, 1000).expect("-0.001"),
            Rational::new(2, 1000).expect("0.002"),
            m
        )
        .as_str(),
        bb.get("interval_block_equiv")
            .and_then(JsonValue::as_str)
            .expect("block_equiv")
    );
    assert_eq!(
        classify_interval_q(
            Rational::new(5, 1000).expect("0.005"),
            Rational::new(2, 100).expect("0.02"),
            m
        )
        .as_str(),
        bb.get("interval_inconclusive")
            .and_then(JsonValue::as_str)
            .expect("inconclusive")
    );
}
