//! Module 8: The layered stack — uncensored truth layer + high-D applier layer.
//!
//! Mirrors `Unification.Anthro.PoliticalEconomy.LayeredStack` (reusing `Price.law_of_total_variance`
//! and `Badge.cue_misdirected_cost`). Medical eGFR parameterisation is tagged `ClaimStatus::Conjecture`.

use crate::{ClaimStatus, Error, Rational, Result};
use serde::{Deserialize, Serialize};

/// Input for exact Module 8 evaluation.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct StackInput {
    /// Expected within-cell variance (`truthMSEUncensored >= 0`).
    pub within_var: Rational,
    /// Between-cell variance of conditional means (`truthBetweenVar >= 0`).
    pub between_var: Rational,
    /// Out-of-cell encounter probability `q in [0, 1]`.
    pub overlap_q: Rational,
    /// Error rate of unconnected low-D verdict rule `e in [0, 1]`.
    pub low_d_error: Rational,
    /// Error rate of high-D applier layer `eApp in [0, e]`.
    pub high_d_error: Rational,
    /// False-positive verdict cost `cFP >= 0`.
    pub cost_fp: Rational,
    /// False-negative verdict cost `cFN >= 0`.
    pub cost_fn: Rational,
    /// Weight `lambda >= 0` on truth-layer MSE in the combined objective.
    pub truth_weight: Rational,
}

/// Exact rational output comparing censored, unconnected, and layered-stack architectures.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct StackOutput {
    /// Censored truth-layer MSE (`within_var + between_var`).
    pub mse_censored: Rational,
    /// Uncensored truth-layer MSE (`within_var`).
    pub mse_uncensored: Rational,
    /// Unconnected low-D verdict false-positive cost `(1 - q) * e * cFP`.
    pub fp_unconnected: Rational,
    /// High-D applier verdict false-positive cost `(1 - q) * eApp * cFP`.
    pub fp_stacked: Rational,
    /// Exact false-positive saving `(1 - q) * (e - eApp) * cFP`.
    pub fp_saving: Rational,
    /// Total verdict cost of unconnected low-D verdicts.
    pub verdict_unconnected: Rational,
    /// Total verdict cost of high-D applier.
    pub verdict_stacked: Rational,
    /// Combined loss of censored truth + applier.
    pub combined_censored: Rational,
    /// Combined loss of unconnected truth-as-verdicts.
    pub combined_unconnected: Rational,
    /// Combined loss of the layered stack.
    pub combined_stacked: Rational,
    /// Whether the layered stack weakly dominates both alternatives.
    pub stack_weakly_dominates: bool,
    /// Whether the layered stack strictly dominates both alternatives.
    pub stack_strictly_dominates: bool,
}

/// Evaluate exact truth MSE, Badge verdict costs, and layered-stack dominance.
pub fn evaluate(input: StackInput) -> Result<StackOutput> {
    if input.within_var < Rational::ZERO
        || input.between_var < Rational::ZERO
        || !input.overlap_q.is_unit()
        || !input.low_d_error.is_unit()
        || !input.high_d_error.is_unit()
        || input.high_d_error > input.low_d_error
        || input.cost_fp < Rational::ZERO
        || input.cost_fn < Rational::ZERO
        || input.truth_weight < Rational::ZERO
    {
        return Err(Error::InvalidDomain("invalid layered stack parameters"));
    }

    let mse_uncensored = input.within_var;
    let mse_censored = input.within_var.checked_add(input.between_var)?;
    let one_minus_q = Rational::ONE.checked_sub(input.overlap_q)?;

    let fp_unconnected = one_minus_q
        .checked_mul(input.low_d_error)?
        .checked_mul(input.cost_fp)?;
    let fp_stacked = one_minus_q
        .checked_mul(input.high_d_error)?
        .checked_mul(input.cost_fp)?;
    let fp_saving = fp_unconnected.checked_sub(fp_stacked)?;

    let fn_unconnected = input
        .overlap_q
        .checked_mul(input.low_d_error)?
        .checked_mul(input.cost_fn)?;
    let fn_stacked = input
        .overlap_q
        .checked_mul(input.high_d_error)?
        .checked_mul(input.cost_fn)?;

    let verdict_unconnected = fp_unconnected.checked_add(fn_unconnected)?;
    let verdict_stacked = fp_stacked.checked_add(fn_stacked)?;

    let combined_censored = input
        .truth_weight
        .checked_mul(mse_censored)?
        .checked_add(verdict_stacked)?;
    let combined_unconnected = input
        .truth_weight
        .checked_mul(mse_uncensored)?
        .checked_add(verdict_unconnected)?;
    let combined_stacked = input
        .truth_weight
        .checked_mul(mse_uncensored)?
        .checked_add(verdict_stacked)?;

    let stack_weakly_dominates =
        combined_stacked <= combined_censored && combined_stacked <= combined_unconnected;
    let stack_strictly_dominates =
        combined_stacked < combined_censored && combined_stacked < combined_unconnected;

    Ok(StackOutput {
        mse_censored,
        mse_uncensored,
        fp_unconnected,
        fp_stacked,
        fp_saving,
        verdict_unconnected,
        verdict_stacked,
        combined_censored,
        combined_unconnected,
        combined_stacked,
        stack_weakly_dominates,
        stack_strictly_dominates,
    })
}

/// CONJECTURE-labelled medical eGFR parameterisation matching `LayeredStack.egfrConjecture`.
pub fn egfr_conjecture() -> Result<(ClaimStatus, StackInput)> {
    Ok((
        ClaimStatus::Conjecture,
        StackInput {
            within_var: Rational::integer(180),
            between_var: Rational::integer(20),
            overlap_q: Rational::new(1, 5)?,
            low_d_error: Rational::new(1, 4)?,
            high_d_error: Rational::new(1, 20)?,
            cost_fp: Rational::integer(100),
            cost_fn: Rational::integer(150),
            truth_weight: Rational::ONE,
        },
    ))
}

/// One row of the layered-stack sweep across between-cell variance and applier error `eApp`.
#[derive(Debug, Clone, Copy, Serialize)]
pub struct StackSweepRow {
    /// Between-cell variance `Var_G(E[z|g])`.
    pub between_var: f64,
    /// High-D applier error `e_app`.
    pub applier_error: f64,
    /// Censored truth MSE (`within_var + between_var`).
    pub mse_censored: f64,
    /// Uncensored truth MSE (`within_var`).
    pub mse_uncensored: f64,
    /// False-positive verdict cost `(1 - q) * e * cFP` of unconnected low-D rule.
    pub fp_unconnected: f64,
    /// False-positive verdict cost `(1 - q) * e_app * cFP` of layered stack.
    pub fp_stacked: f64,
    /// Combined loss of censored system.
    pub combined_censored: f64,
    /// Combined loss of unconnected low-D verdict system.
    pub combined_unconnected: f64,
    /// Combined loss of the layered stack.
    pub combined_stacked: f64,
}

/// Sweep between-cell variance `{0, 10, 20, 40, 80}` and high-D applier error `0.00..=0.25`.
pub fn sweep() -> Vec<StackSweepRow> {
    let within_var = 180.0_f64;
    let q = 0.2_f64;
    let e_low = 0.25_f64;
    let c_fp = 100.0_f64;
    let c_fn = 150.0_f64;
    let lam = 1.0_f64;

    let fp_unconn = (1.0 - q) * e_low * c_fp;
    let v_unconn = fp_unconn + q * e_low * c_fn;

    let mut rows = Vec::new();
    for between_var in [0.0, 10.0, 20.0, 40.0, 80.0] {
        let mse_cens = within_var + between_var;
        for e_idx in 0..=5 {
            let e_app = f64::from(e_idx) * 0.05;
            let fp_st = (1.0 - q) * e_app * c_fp;
            let v_st = fp_st + q * e_app * c_fn;
            rows.push(StackSweepRow {
                between_var,
                applier_error: e_app,
                mse_censored: mse_cens,
                mse_uncensored: within_var,
                fp_unconnected: fp_unconn,
                fp_stacked: fp_st,
                combined_censored: lam * mse_cens + v_st,
                combined_unconnected: lam * within_var + v_unconn,
                combined_stacked: lam * within_var + v_st,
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
    fn egfr_conjecture_stack_strictly_dominates_both() {
        let case = egfr_conjecture();
        assert!(case.is_ok());
        if let Ok((status, input)) = case {
            assert_eq!(status, ClaimStatus::Conjecture);
            let out = evaluate(input);
            assert!(out.is_ok());
            if let Ok(r) = out {
                assert_eq!(r.mse_uncensored, q(180, 1));
                assert_eq!(r.mse_censored, q(200, 1));
                assert_eq!(r.fp_unconnected, q(20, 1));
                assert_eq!(r.fp_stacked, q(4, 1));
                assert_eq!(r.fp_saving, q(16, 1));
                assert!(r.stack_weakly_dominates);
                assert!(r.stack_strictly_dominates);
            }
        }
    }
}
