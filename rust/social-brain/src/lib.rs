//! Reproducible numerical audit of the social brain hypothesis.
//!
//! Pairs exact Rust computations on openly licensed comparative primate datasets
//! (`data/social-brain/`) with Lean theorems in `Anthro.SocialBrain.*`.

pub mod data;
pub mod golden;
pub mod layers;
pub mod ols;

#[cfg(test)]
mod tests {
    use crate::data::{
        HUMAN_NEOCORTEX_RATIO, published_rma_prediction, run_brain_body_extrapolations,
        run_diet_sociality_confound, run_neocortex_extrapolations, run_zhou_layer_audit,
    };
    use crate::golden::{golden_layer_ratios_three, golden_ols_vector};
    use crate::ols::{fit_ols, t_crit_two_sided_95};

    fn assert_close(actual: f64, expected: f64, tol: f64, label: &str) {
        let diff = (actual - expected).abs();
        assert!(
            diff <= tol,
            "{label}: actual={actual:.12}, expected={expected:.12}, diff={diff:.3e} > tol={tol:.3e}"
        );
    }

    #[test]
    fn golden_ols_matches_lean_exact_rationals() {
        let res = golden_ols_vector();
        assert!(res.is_ok());
        if let Ok((fit, pi)) = res {
            assert_eq!(fit.n, 4);
            assert_close(fit.mean_x, 0.5, 1e-12, "mean_x");
            assert_close(fit.mean_y, 1.5, 1e-12, "mean_y");
            assert_close(fit.sxx, 5.0, 1e-12, "Sxx");
            assert_close(fit.syy, 5.0, 1e-12, "Syy");
            assert_close(fit.sxy, 4.0, 1e-12, "Sxy");
            assert_close(fit.slope, 0.8, 1e-12, "slope");
            assert_close(fit.intercept, 1.1, 1e-12, "intercept");
            assert_close(fit.r_squared, 0.64, 1e-12, "R2");
            assert_close(fit.sse, 1.8, 1e-12, "SSE");
            assert_close(fit.s_squared, 0.9, 1e-12, "s2");
            assert_close(pi.y_hat, 3.5, 1e-12, "y_hat");
            assert_close(pi.leverage, 1.5, 1e-12, "leverage");
            assert_close(pi.pred_var_factor, 2.5, 1e-12, "pred_var_factor");
            assert_close(pi.pred_var, 2.25, 1e-12, "pred_var");
            assert_close(pi.se_pred, 1.5, 1e-12, "se_pred");
            assert_close(pi.pred_half_width, 3.0, 1e-12, "pred_half_width");
            assert_close(pi.mult_factor, 8.0, 1e-12, "mult_factor");
            assert_close(pi.pi_orig.1 / pi.pi_orig.0, 64.0, 1e-11, "upper/lower");
            assert!(pi.upper_arm > pi.lower_arm);
        }
    }

    #[test]
    fn golden_layer_ratios_match_lean_exact_rationals() {
        let r = golden_layer_ratios_three();
        let expected = [4.0, 13.0 / 4.0, 40.0 / 13.0, 121.0 / 40.0, 364.0 / 121.0];
        for i in 0..5 {
            assert_close(r[i], expected[i], 1e-12, "cumulative ratio at r=3");
            assert!(r[i] > 3.0);
            if i > 0 {
                assert!(r[i] < r[i - 1]);
            }
        }
    }

    #[test]
    fn student_t_quantiles_match_standard_tables() {
        let cases = [
            (2_usize, 4.302_652_729_911),
            (10, 2.228_138_851_986),
            (20, 2.085_963_447_266),
            (34, 2.032_244_509_318),
            (35, 2.030_107_928_250),
            (75, 1.992_102_153_690),
            (148, 1.976_122_493_603),
            (212, 1.971_217_006_982),
        ];
        for (df, expected) in cases {
            let res = t_crit_two_sided_95(df);
            assert!(res.is_ok());
            if let Ok(val) = res {
                assert_close(val, expected, 1e-8, "t_crit_two_sided_95");
            }
        }
    }

    #[test]
    fn published_rma_reproduces_147_8() {
        let pred = published_rma_prediction(HUMAN_NEOCORTEX_RATIO);
        assert_close(pred, 147.817, 0.02, "Dunbar 1992/1993 RMA at CR=4.1");
    }

    #[test]
    fn open_neocortex_extrapolations_show_wide_asymmetric_intervals() {
        let res = run_neocortex_extrapolations();
        assert!(res.is_ok());
        if let Ok(reports) = res {
            assert_eq!(reports.len(), 4);
            // All-genera Stephan x Street/PanTHERIA (n=37)
            let street_all = &reports[0];
            assert_eq!(street_all.fit.n, 37);
            assert!(street_all.fit.r_squared > 0.70);
            assert!(street_all.human_pi.pi_orig.0 < 25.0);
            assert!(street_all.human_pi.pi_orig.1 > 350.0);
            // Extrapolation increases interval width relative to x_bar
            assert!(street_all.human_pi.pred_half_width > street_all.mean_pi.pred_half_width);
            // Back-transformation is strictly asymmetric (upper arm > lower arm)
            for rep in &reports {
                assert!(rep.human_pi.upper_arm > rep.human_pi.lower_arm);
                assert!(rep.human_pi.pred_half_width > rep.human_pi.mean_half_width);
                assert!(rep.human_pi.mult_factor > 3.0);
            }
            // Powell genus fit (n=36)
            assert_eq!(reports[2].fit.n, 36);
            // Species-level fit (n=77)
            assert_eq!(reports[3].fit.n, 77);
        }
    }

    #[test]
    fn brain_body_extrapolations_and_confound_check_succeed() {
        let bb = run_brain_body_extrapolations();
        assert!(bb.is_ok());
        if let Ok(reps) = bb {
            assert_eq!(reps.len(), 2);
            assert_eq!(reps[0].fit.n, 151);
            assert_eq!(reps[1].fit.n, 215);
            for rep in &reps {
                assert!(rep.pi.1 / rep.pi.0 > 15.0);
            }
        }
        let conf = run_diet_sociality_confound();
        assert!(conf.is_ok());
        if let Ok(rep) = conf {
            assert_eq!(rep.n, 175);
            assert!(rep.joint_fit.r_squared >= rep.social_only_fit.r_squared);
            assert!(rep.joint_fit.r_squared >= rep.diet_only_fit.r_squared);
        }
    }

    #[test]
    fn zhou_layer_ratios_reproduced_and_non_monotone() {
        let res = run_zhou_layer_audit();
        assert!(res.is_ok());
        if let Ok((rows, summary)) = res {
            assert_eq!(rows.len(), 7);
            assert_eq!(summary.cumulative_ratios.len(), 6);
            // Published series has an upward jump at S_5/S_4 = 566.6/132.5 ≈ 4.276 > S_4/S_3 ≈ 3.110
            assert!(!summary.cumulative_strictly_decreasing);
            assert!(summary.first_non_decreasing_step.is_some());
            assert_close(summary.cumulative_ratios[4], 566.6 / 132.5, 1e-9, "S5/S4");
        }
    }

    #[test]
    fn collinear_predictors_yield_identical_r_squared() {
        let xs = [1.0, 2.0, 3.0, 4.0, 5.0];
        let zs: Vec<f64> = xs.iter().map(|&x| 3.0 + 2.5 * x).collect();
        let ys = [2.1, 4.3, 5.8, 8.2, 9.9];
        let fx = fit_ols(&xs, &ys);
        let fz = fit_ols(&zs, &ys);
        assert!(fx.is_ok() && fz.is_ok());
        if let (Ok(fx), Ok(fz)) = (fx, fz) {
            assert_close(fx.r_squared, fz.r_squared, 1e-12, "collinear R2");
            assert_close(fx.sse, fz.sse, 1e-12, "collinear SSE");
            assert_close(fx.slope, 2.5 * fz.slope, 1e-12, "collinear slope scaling");
        }
    }
}
