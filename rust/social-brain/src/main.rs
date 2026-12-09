//! Command-line runner printing the reproducible social-brain audit tables.

use std::process::ExitCode;

use social_brain::data::{
    HUMAN_BODY_MASS_G, HUMAN_ECV_CC, HUMAN_NEOCORTEX_RATIO, published_rma_prediction,
    run_brain_body_extrapolations, run_diet_sociality_confound, run_neocortex_extrapolations,
    run_zhou_layer_audit,
};
use social_brain::golden::{golden_layer_ratios_three, golden_ols_vector};
use social_brain::layers::theoretical_cumulative_ratio;

fn run() -> Result<(), Box<dyn std::error::Error>> {
    println!("=== 1. Published Dunbar (1992, 1993) RMA equation check ===");
    println!(
        "log10(N) = 0.093 + 3.389 * log10({:.2}) => N = {:.2}",
        HUMAN_NEOCORTEX_RATIO,
        published_rma_prediction(HUMAN_NEOCORTEX_RATIO)
    );

    println!("\n=== 2. Open-data neocortex-ratio regressions (CR_human = {HUMAN_NEOCORTEX_RATIO:.2}) ===");
    for rep in run_neocortex_extrapolations()? {
        let f = &rep.fit;
        let p = &rep.human_pi;
        println!(
            "{} (n={}):\n  OLS: log10(N) = {:.4} + {:.4}*log10(CR), R2={:.4}, s={:.4}\n  Human OLS point = {:.1} | 95% CI = [{:.1}, {:.1}] | 95% PI = [{:.1}, {:.1}] (x{:.2}, upper arm {:.1} vs lower arm {:.1})\n  Leverage at x0 = {:.4} (vs 1/n = {:.4}); PI half-width at x0 = {:.4} vs at x_bar = {:.4}\n  RMA: log10(N) = {:.4} + {:.4}*log10(CR) => Human RMA point = {:.1}",
            rep.label,
            f.n,
            f.intercept,
            f.slope,
            f.r_squared,
            f.s_squared.sqrt(),
            p.point_orig,
            p.ci_orig.0,
            p.ci_orig.1,
            p.pi_orig.0,
            p.pi_orig.1,
            p.mult_factor,
            p.upper_arm,
            p.lower_arm,
            p.leverage,
            1.0 / (f.n as f64),
            p.pred_half_width,
            rep.mean_pi.pred_half_width,
            f.rma_intercept,
            f.rma_slope,
            p.rma_point_orig
        );
    }

    println!(
        "\n=== 3. Open-data brain-volume + body-mass regressions (ECV={HUMAN_ECV_CC:.0}cc, Mass={HUMAN_BODY_MASS_G:.0}g) ==="
    );
    for rep in run_brain_body_extrapolations()? {
        println!(
            "{} (n={}): R2={:.4}, beta=[{:.4}, {:.4}, {:.4}]\n  Human OLS point = {:.1} | 95% CI = [{:.1}, {:.1}] | 95% PI = [{:.1}, {:.1}] | leverage = {:.4}",
            rep.label,
            rep.fit.n,
            rep.fit.r_squared,
            rep.fit.beta[0],
            rep.fit.beta[1],
            rep.fit.beta[2],
            rep.point,
            rep.ci.0,
            rep.ci.1,
            rep.pi.0,
            rep.pi.1,
            rep.leverage
        );
    }

    println!("\n=== 4. Diet vs. sociality confound check (Powell et al. 2017) ===");
    let c = run_diet_sociality_confound()?;
    println!(
        "n={} species: r(relECV, logGS)={:.4}, r(relECV, logFruit)={:.4}, r(logGS, logFruit)={:.4}",
        c.n, c.r_rel_ecv_group_size, c.r_rel_ecv_fruit, c.r_group_size_fruit
    );
    println!(
        "  ECV ~ Body + GS:         R2={:.4}, beta_GS={:.4} (t={:.2})",
        c.social_only_fit.r_squared, c.social_only_fit.beta[2], c.social_only_fit.t_stats[2]
    );
    println!(
        "  ECV ~ Body + Fruit:      R2={:.4}, beta_Fruit={:.4} (t={:.2})",
        c.diet_only_fit.r_squared, c.diet_only_fit.beta[2], c.diet_only_fit.t_stats[2]
    );
    println!(
        "  ECV ~ Body + GS + Fruit: R2={:.4}, beta_GS={:.4} (t={:.2}), beta_Fruit={:.4} (t={:.2})",
        c.joint_fit.r_squared,
        c.joint_fit.beta[2],
        c.joint_fit.t_stats[2],
        c.joint_fit.beta[3],
        c.joint_fit.t_stats[3]
    );

    println!("\n=== 5. Zhou et al. (2005) layer-ratio audit ===");
    let (rows, summary) = run_zhou_layer_audit()?;
    for i in 1..rows.len() {
        let rep_str = rows[i]
            .reported_ratio
            .map_or_else(|| "-".to_string(), |v| format!("{v:.2}"));
        let excl_ratio = if i >= 2 {
            format!("{:.3}", summary.exclusive_ratios[i - 2])
        } else {
            "-".to_string()
        };
        println!(
            "  S_{}/S_{} ({}): {:.1}/{:.1} = {:.3} (reported {}) | Delta_{} = {:.1} | Delta_{}/Delta_{} = {} | geom(r=3) = {:.3}",
            i,
            i - 1,
            rows[i].label,
            rows[i].mean_circle_size,
            rows[i - 1].mean_circle_size,
            summary.cumulative_ratios[i - 1],
            rep_str,
            i,
            summary.exclusive_increments[i - 1],
            i,
            i - 1,
            excl_ratio,
            theoretical_cumulative_ratio(3.0, i - 1)
        );
    }
    println!(
        "  Mean cumulative ratio = {:.3}, geometric mean = {:.3}, strictly decreasing = {}",
        summary.mean_cumulative_ratio,
        summary.geom_mean_cumulative_ratio,
        summary.cumulative_strictly_decreasing
    );

    println!("\n=== 6. Golden vectors (shared with Lean) ===");
    let (gfit, gpi) = golden_ols_vector()?;
    println!(
        "  OLS golden: slope={:.4}, intercept={:.4}, SSE={:.4}, s2={:.4}, y_hat(3)={:.4}, lev={:.4}, pred_var={:.4}, se_pred={:.4}, mult_factor(b=2,t=2)={:.4}",
        gfit.slope,
        gfit.intercept,
        gfit.sse,
        gfit.s_squared,
        gpi.y_hat,
        gpi.leverage,
        gpi.pred_var,
        gpi.se_pred,
        gpi.mult_factor
    );
    let gr = golden_layer_ratios_three();
    println!(
        "  Layers golden (r=3, k=0..4): [{:.6}, {:.6}, {:.6}, {:.6}, {:.6}]",
        gr[0], gr[1], gr[2], gr[3], gr[4]
    );
    Ok(())
}

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(err) => {
            eprintln!("social-brain error: {err}");
            ExitCode::FAILURE
        }
    }
}
