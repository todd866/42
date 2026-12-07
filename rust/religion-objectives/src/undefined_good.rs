//! Module 1 (`UndefinedGood`): pedagogical curriculum convergence without finite arrival
//! and the finger-for-moon authority-gradient trap.

use crate::{Error, Rational, Result};
use serde::{Deserialize, Serialize};

/// Exact input parameters for `UndefinedGood` golden-vector evaluation.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct UndefinedGoodInput {
    /// Initial uncertainty radius `r0 > 0`.
    pub r0: Rational,
    /// Per-guide contraction factor `rho in (0, 1)`.
    pub rho: Rational,
    /// Accumulated pedagogical guide weights `w_sum >= 0`.
    pub w_sum: Rational,
    /// Weight of the next added pedagogical guide `w_add > 0`.
    pub w_add: Rational,
    /// Number of guides applied so far `n`.
    pub steps: u32,
    /// Values of `m >= 1` pedagogical projections (`guides[0]` is the potentially reified finger).
    pub guides: Vec<Rational>,
    /// Authority-gradient reification weight `g >= 0` on `guides[0]`.
    pub reification: Rational,
    /// Definitional bias `delta` of a single reified projection.
    pub bias: Rational,
    /// Within-projection sampling variance `sample_var >= 0`.
    pub sample_var: Rational,
    /// Number of inferences `n_inf >= 1`.
    pub inferences: u32,
}

/// Exact output matching `Unification.Anthro.Religion.UndefinedGood`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct UndefinedGoodOutput {
    /// Geometric curriculum residual `r0 * (1 - rho)^steps`.
    pub geom_residual: Rational,
    /// Geometric curriculum residual after one more guide `r0 * (1 - rho)^(steps + 1)`.
    pub geom_next_residual: Rational,
    /// Whether `0 < geom_next_residual < geom_residual`.
    pub geom_shrunk_and_positive: bool,
    /// Harmonic residual `r0 / (1 + w_sum)`.
    pub harmonic_residual: Rational,
    /// Harmonic residual after adding `w_add`: `r0 / (1 + w_sum + w_add)`.
    pub harmonic_next_residual: Rational,
    /// Whether `0 < harmonic_next_residual < harmonic_residual`.
    pub harmonic_shrunk_and_positive: bool,
    /// Balanced curriculum mean `(sum guides) / m`.
    pub balanced_mean: Rational,
    /// Learner's attractor under reification gradient `g`.
    pub finger_target: Rational,
    /// Structural distance `|finger_target - balanced_mean|`.
    pub structural_error: Rational,
    /// Distance to the reified finger `|finger_target - guides[0]|`.
    pub dist_to_finger: Rational,
    /// Mean squared error inside the single reified cut `delta^2 + sample_var / inferences`.
    pub single_cut_mse: Rational,
    /// Mean squared error under raft posture `sample_var / (m * inferences)`.
    pub balanced_cut_mse: Rational,
    /// Whether raft posture strictly beats reification (`balanced_cut_mse < single_cut_mse`).
    pub raft_beats_reification: bool,
}

/// Evaluate exact rational formulas from `Unification.Anthro.Religion.UndefinedGood`.
pub fn evaluate(input: &UndefinedGoodInput) -> Result<UndefinedGoodOutput> {
    if input.guides.is_empty() {
        return Err(Error::InvalidDomain("guides must be non-empty"));
    }
    if input.inferences == 0 {
        return Err(Error::InvalidDomain("inferences must be positive"));
    }
    let one_minus_rho = Rational::ONE.checked_sub(input.rho)?;
    let geom_residual = input.r0.checked_mul(one_minus_rho.checked_pow(input.steps)?)?;
    let geom_next_residual = input
        .r0
        .checked_mul(one_minus_rho.checked_pow(input.steps.saturating_add(1))?)?;
    let geom_shrunk_and_positive =
        Rational::ZERO < geom_next_residual && geom_next_residual < geom_residual;

    let h_den1 = Rational::ONE.checked_add(input.w_sum)?;
    let h_den2 = h_den1.checked_add(input.w_add)?;
    let harmonic_residual = input.r0.checked_div(h_den1)?;
    let harmonic_next_residual = input.r0.checked_div(h_den2)?;
    let harmonic_shrunk_and_positive =
        Rational::ZERO < harmonic_next_residual && harmonic_next_residual < harmonic_residual;

    let m = Rational::integer(i128::try_from(input.guides.len()).map_err(|_| Error::Overflow)?);
    let mut g_sum = Rational::ZERO;
    for &g in &input.guides {
        g_sum = g_sum.checked_add(g)?;
    }
    let balanced_mean = g_sum.checked_div(m)?;
    let finger = input.guides[0];
    let den = m.checked_add(input.reification)?;
    let w_bal = m.checked_div(den)?;
    let w_fin = input.reification.checked_div(den)?;
    let finger_target = w_bal
        .checked_mul(balanced_mean)?
        .checked_add(w_fin.checked_mul(finger)?)?;
    let structural_error = finger_target.checked_sub(balanced_mean)?.checked_abs()?;
    let dist_to_finger = finger_target.checked_sub(finger)?.checked_abs()?;

    let n_inf = Rational::integer(i128::from(input.inferences));
    let bias_sq = input.bias.checked_mul(input.bias)?;
    let single_cut_mse = bias_sq.checked_add(input.sample_var.checked_div(n_inf)?)?;
    let balanced_cut_mse = input.sample_var.checked_div(m.checked_mul(n_inf)?)?;
    let raft_beats_reification = balanced_cut_mse < single_cut_mse;

    Ok(UndefinedGoodOutput {
        geom_residual,
        geom_next_residual,
        geom_shrunk_and_positive,
        harmonic_residual,
        harmonic_next_residual,
        harmonic_shrunk_and_positive,
        balanced_mean,
        finger_target,
        structural_error,
        dist_to_finger,
        single_cut_mse,
        balanced_cut_mse,
        raft_beats_reification,
    })
}

/// One row of the `undefined_good` parameter sweep.
#[derive(Debug, Clone, Copy)]
pub struct SweepRow {
    /// Number of added pedagogical projections.
    pub guides_added: u32,
    /// Reification gradient `g`.
    pub reification: f64,
    /// Geometric residual `r0 * (1 - rho)^n`.
    pub geom_residual: f64,
    /// Harmonic residual `r0 / (1 + n)`.
    pub harmonic_residual: f64,
    /// Learner attractor under reification `g`.
    pub finger_target: f64,
    /// Distance from balanced curriculum mean.
    pub structural_error: f64,
}

/// Sweep added pedagogical guides (`0..=15`) across reification regimes (`g in {0, 2, 10, 40}`).
pub fn sweep() -> Vec<SweepRow> {
    let mut rows = Vec::new();
    let r0 = 10.0_f64;
    let rho = 0.25_f64;
    let balanced_mean = 10.0_f64;
    let finger = 14.0_f64;
    let m = 5.0_f64;
    for reification in [0.0, 2.0, 10.0, 40.0] {
        let finger_target =
            (m / (m + reification)) * balanced_mean + (reification / (m + reification)) * finger;
        let structural_error = (finger_target - balanced_mean).abs();
        for guides_added in 0..=15_u32 {
            let geom_residual = r0 * (1.0 - rho).powi(guides_added as i32);
            let harmonic_residual = r0 / (1.0 + f64::from(guides_added));
            rows.push(SweepRow {
                guides_added,
                reification,
                geom_residual,
                harmonic_residual,
                finger_target,
                structural_error,
            });
        }
    }
    rows
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn curriculum_shrinks_and_raft_beats_finger() {
        let input = UndefinedGoodInput {
            r0: Rational::integer(10),
            rho: Rational::new(1, 4).unwrap_or(Rational::ZERO),
            w_sum: Rational::integer(2),
            w_add: Rational::integer(1),
            steps: 3,
            guides: vec![
                Rational::integer(14),
                Rational::integer(9),
                Rational::integer(9),
                Rational::integer(8),
            ],
            reification: Rational::integer(36),
            bias: Rational::integer(4),
            sample_var: Rational::integer(16),
            inferences: 64,
        };
        let out = evaluate(&input).unwrap_or_else(|_| unreachable!());
        assert!(out.geom_shrunk_and_positive);
        assert!(out.harmonic_shrunk_and_positive);
        assert!(out.raft_beats_reification);
        assert!(out.structural_error > Rational::ZERO);
    }
}
