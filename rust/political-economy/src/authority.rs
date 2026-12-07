//! Module 7: Authority gradient and the learner — attractor trapping vs multi-cut recovery.
//!
//! Mirrors `Unification.Anthro.PoliticalEconomy.AuthorityGradient`.

use crate::{Error, Rational, Result};
use serde::{Deserialize, Serialize};

/// Input for exact Module 7 evaluation.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct AuthorityInput {
    /// Values produced by `m >= 1` definitional cuts of the same data (cut `0` is the authority cut).
    pub cuts: Vec<Rational>,
    /// Authority gradient `g >= 0` (extra weight placed on cut `0`).
    pub gradient: Rational,
    /// Learner update step size `alpha in (0, 1]`.
    pub alpha: Rational,
    /// Initial learner estimate `x_0`.
    pub initial: Rational,
    /// Number of iterative learning steps `t`.
    pub steps: usize,
    /// Definitional bias `delta` of cut `0` for MSE comparison.
    pub definitional_bias: Rational,
    /// Within-cut sampling variance `sampleVar >= 0`.
    pub sample_var: Rational,
    /// Number of inferences `n >= 1`.
    pub inferences: usize,
}

/// Exact rational output for Module 7.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct AuthorityOutput {
    /// Balanced multi-cut mean (`g = 0`).
    pub balanced_mean: Rational,
    /// Authority-gradient weighted attractor `authorityTarget y g`.
    pub target: Rational,
    /// Bias gap `target - balanced_mean = (g / (m + g)) * (y_0 - balanced_mean)`.
    pub bias_from_balanced: Rational,
    /// Residual gap to the authority cut `target - y_0`.
    pub gap_to_authority_cut: Rational,
    /// Learner estimate `x_t` after `steps` iterations.
    pub estimate_after_steps: Rational,
    /// Single-cut MSE `delta^2 + sampleVar / n`.
    pub single_cut_mse: Rational,
    /// Balanced multi-cut MSE `sampleVar / (m * n)`.
    pub balanced_cut_mse: Rational,
    /// Whether balanced multi-cut MSE strictly beats single-cut MSE.
    pub balanced_beats_single: bool,
}

/// Evaluate exact authority-gradient attractor, iterative learner trajectory, and MSE comparison.
pub fn evaluate(input: &AuthorityInput) -> Result<AuthorityOutput> {
    if input.cuts.is_empty() {
        return Err(Error::InvalidDomain(
            "at least one definitional cut required",
        ));
    }
    if input.gradient < Rational::ZERO
        || input.alpha <= Rational::ZERO
        || input.alpha > Rational::ONE
        || input.sample_var < Rational::ZERO
        || input.inferences == 0
    {
        return Err(Error::InvalidDomain(
            "require g >= 0, 0 < alpha <= 1, sample_var >= 0, inferences >= 1",
        ));
    }

    let m = Rational::integer(input.cuts.len() as i128);
    let m_plus_g = m.checked_add(input.gradient)?;
    let sum_y = input
        .cuts
        .iter()
        .copied()
        .try_fold(Rational::ZERO, Rational::checked_add)?;
    let balanced_mean = sum_y.checked_div(m)?;

    let y0 = input.cuts[0];
    let w_bal = m.checked_div(m_plus_g)?;
    let w_auth = input.gradient.checked_div(m_plus_g)?;
    let target = w_bal
        .checked_mul(balanced_mean)?
        .checked_add(w_auth.checked_mul(y0)?)?;
    let bias_from_balanced = target.checked_sub(balanced_mean)?;
    let gap_to_authority_cut = target.checked_sub(y0)?;

    let one_minus_alpha = Rational::ONE.checked_sub(input.alpha)?;
    let mut x = input.initial;
    for _ in 0..input.steps {
        x = one_minus_alpha
            .checked_mul(x)?
            .checked_add(input.alpha.checked_mul(target)?)?;
    }

    let n = Rational::integer(input.inferences as i128);
    let delta_sq = input
        .definitional_bias
        .checked_mul(input.definitional_bias)?;
    let single_cut_mse = delta_sq.checked_add(input.sample_var.checked_div(n)?)?;
    let balanced_cut_mse = input.sample_var.checked_div(m.checked_mul(n)?)?;

    Ok(AuthorityOutput {
        balanced_mean,
        target,
        bias_from_balanced,
        gap_to_authority_cut,
        estimate_after_steps: x,
        single_cut_mse,
        balanced_cut_mse,
        balanced_beats_single: balanced_cut_mse < single_cut_mse,
    })
}

/// One row of the authority-gradient sweep across gradient `g` and inference count `n`.
#[derive(Debug, Clone, Copy, Serialize)]
pub struct AuthoritySweepRow {
    /// Authority gradient `g`.
    pub gradient: f64,
    /// Number of inferences `n`.
    pub inferences: usize,
    /// Balanced true mean across `m = 4` cuts.
    pub balanced_mean: f64,
    /// Biased authority cut value `y_0`.
    pub authority_cut: f64,
    /// Attractor `authorityTarget y g`.
    pub attractor: f64,
    /// Absolute structural bias `|attractor - balanced_mean|`.
    pub structural_bias: f64,
    /// Single-cut MSE `delta^2 + sampleVar / n`.
    pub single_cut_mse: f64,
    /// Balanced multi-cut MSE `sampleVar / (m * n)`.
    pub balanced_cut_mse: f64,
}

/// Sweep authority gradient `g` from `0` (shallow) to `64` (steep) and inferences `n`.
pub fn sweep() -> Vec<AuthoritySweepRow> {
    // m = 4 definitional cuts of the same data; true mean = 10.0, authority cut y_0 = 14.0 (bias = 4.0)
    let m = 4.0_f64;
    let balanced_mean = 10.0_f64;
    let y0 = 14.0_f64;
    let delta = y0 - balanced_mean;
    let sample_var = 16.0;

    let mut rows = Vec::new();
    for g in [0.0, 0.5, 1.0, 2.0, 4.0, 8.0, 16.0, 32.0, 64.0] {
        let attractor = (m / (m + g)) * balanced_mean + (g / (m + g)) * y0;
        let structural_bias = (attractor - balanced_mean).abs();
        for inferences in [1_usize, 4, 16, 64, 256] {
            let n = inferences as f64;
            rows.push(AuthoritySweepRow {
                gradient: g,
                inferences,
                balanced_mean,
                authority_cut: y0,
                attractor,
                structural_bias,
                single_cut_mse: delta * delta + sample_var / n,
                balanced_cut_mse: sample_var / (m * n),
            });
        }
    }
    rows
}

#[cfg(test)]
mod tests {
    use super::*;

    fn q(n: i128, d: i128) -> Rational {
        match Rational::new(n, d) {
            Ok(v) => v,
            Err(_) => Rational::ZERO,
        }
    }

    #[test]
    fn steep_gradient_traps_and_shallow_recovers() {
        let cuts = vec![q(14, 1), q(9, 1), q(9, 1), q(8, 1)]; // mean = 10, y0 = 14
        let shallow = evaluate(&AuthorityInput {
            cuts: cuts.clone(),
            gradient: Rational::ZERO,
            alpha: q(1, 2),
            initial: q(0, 1),
            steps: 4,
            definitional_bias: q(4, 1),
            sample_var: q(16, 1),
            inferences: 64,
        });
        let steep = evaluate(&AuthorityInput {
            cuts,
            gradient: q(36, 1), // g/(m+g) = 36/40 = 9/10
            alpha: q(1, 2),
            initial: q(0, 1),
            steps: 4,
            definitional_bias: q(4, 1),
            sample_var: q(16, 1),
            inferences: 64,
        });
        assert!(shallow.is_ok() && steep.is_ok());
        if let (Ok(sh), Ok(st)) = (shallow, steep) {
            assert_eq!(sh.balanced_mean, q(10, 1));
            assert_eq!(sh.target, q(10, 1));
            assert_eq!(sh.bias_from_balanced, Rational::ZERO);
            assert_eq!(st.target, q(68, 5)); // 10 + 9/10 * 4 = 13.6
            assert!(st.balanced_beats_single);
            assert!(st.single_cut_mse >= q(16, 1));
            assert_eq!(st.balanced_cut_mse, q(1, 16));
        }
    }
}
