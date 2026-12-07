//! Module 2 (`RulingsAndDrift`): deriving circumstance-dependent rulings from fixed
//! pedagogical projections, frozen-code drift decay, informal workarounds, and active
//! interpretive override (*ijtihād* counterfactual).

use crate::{Error, Rational, Result};
use serde::{Deserialize, Serialize};

/// Exact input parameters for `RulingsAndDrift` golden-vector evaluation.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RulingsDriftInput {
    /// Aligned baseline fit `W0 > 0`.
    pub w0: Rational,
    /// Fixed weights on the `k` pedagogical projections.
    pub weights: Vec<Rational>,
    /// Projection targets under circumstance `c1`.
    pub targets_c1: Vec<Rational>,
    /// Projection targets under circumstance `c2`.
    pub targets_c2: Vec<Rational>,
    /// Circumstance drift rate `v > 0`.
    pub drift_rate: Rational,
    /// Age of frozen ruling set `tau >= 0`.
    pub age: Rational,
    /// Convex cost of informal workarounds `c_work > 0`.
    pub workaround_cost: Rational,
    /// Active interpretive override rate `p > 0`.
    pub override_rate: Rational,
    /// Ongoing scholarly deliberation cost `c_ijt >= 0`.
    pub override_cost: Rational,
}

/// Exact output matching `Unification.Anthro.Religion.RulingsAndDrift`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct RulingsDriftOutput {
    /// Total projection weight `kappa = sum_j w_j`.
    pub total_weight: Rational,
    /// Optimal derived ruling under `c1`.
    pub derived_ruling_c1: Rational,
    /// Optimal derived ruling under `c2`.
    pub derived_ruling_c2: Rational,
    /// Whether the derived ruling changed across circumstances with fixed weights.
    pub ruling_shifted: bool,
    /// Multi-projection fit at `derived_ruling_c1` under `c1`.
    pub fit_c1_optimal: Rational,
    /// Fit of the old ruling `derived_ruling_c1` evaluated in new circumstance `c2`.
    pub fit_c2_at_r1: Rational,
    /// Optimal fit in `c2` at `derived_ruling_c2`.
    pub fit_c2_optimal: Rational,
    /// Frozen-code drift shortfall `kappa * (v * tau)^2`.
    pub frozen_shortfall: Rational,
    /// Fit under strict enforcement of frozen ruling set `W0 - frozen_shortfall`.
    pub frozen_fit: Rational,
    /// Equilibrium share of cases routed through informal workarounds.
    pub workaround_share: Rational,
    /// Fit under optimal informal workarounds (grease regime).
    pub workaround_fit: Rational,
    /// Steady-state lag `v / p` under active formal interpretive override.
    pub open_override_lag: Rational,
    /// Fit under active formal interpretive override.
    pub open_override_fit: Rational,
    /// Whether active override strictly beats the frozen ruling set.
    pub override_beats_frozen: bool,
    /// Whether active override strictly beats informal workarounds.
    pub override_beats_workaround: bool,
}

/// Evaluate exact rational formulas from `Unification.Anthro.Religion.RulingsAndDrift`.
pub fn evaluate(input: &RulingsDriftInput) -> Result<RulingsDriftOutput> {
    if input.weights.is_empty()
        || input.weights.len() != input.targets_c1.len()
        || input.weights.len() != input.targets_c2.len()
    {
        return Err(Error::InvalidDomain(
            "weights, targets_c1, and targets_c2 must have equal non-zero length",
        ));
    }

    let mut total_weight = Rational::ZERO;
    let mut dot1 = Rational::ZERO;
    let mut dot2 = Rational::ZERO;
    for ((&w, &t1), &t2) in input
        .weights
        .iter()
        .zip(&input.targets_c1)
        .zip(&input.targets_c2)
    {
        total_weight = total_weight.checked_add(w)?;
        dot1 = dot1.checked_add(w.checked_mul(t1)?)?;
        dot2 = dot2.checked_add(w.checked_mul(t2)?)?;
    }

    let derived_ruling_c1 = dot1.checked_div(total_weight)?;
    let derived_ruling_c2 = dot2.checked_div(total_weight)?;
    let ruling_shifted = derived_ruling_c1 != derived_ruling_c2;

    let quad_loss = |targets: &[Rational], r: Rational| -> Result<Rational> {
        let mut acc = Rational::ZERO;
        for (&w, &t) in input.weights.iter().zip(targets) {
            let diff = r.checked_sub(t)?;
            acc = acc.checked_add(w.checked_mul(diff.checked_mul(diff)?)?)?;
        }
        Ok(acc)
    };

    let fit_c1_optimal = input
        .w0
        .checked_sub(quad_loss(&input.targets_c1, derived_ruling_c1)?)?;
    let fit_c2_at_r1 = input
        .w0
        .checked_sub(quad_loss(&input.targets_c2, derived_ruling_c1)?)?;
    let fit_c2_optimal = input
        .w0
        .checked_sub(quad_loss(&input.targets_c2, derived_ruling_c2)?)?;

    let drift = input.drift_rate.checked_mul(input.age)?;
    let frozen_shortfall = total_weight.checked_mul(drift.checked_mul(drift)?)?;
    let frozen_fit = input.w0.checked_sub(frozen_shortfall)?;

    let work_den = frozen_shortfall.checked_add(input.workaround_cost)?;
    let workaround_share = frozen_shortfall.checked_div(work_den)?;
    let work_loss = frozen_shortfall
        .checked_mul(input.workaround_cost)?
        .checked_div(work_den)?;
    let workaround_fit = input.w0.checked_sub(work_loss)?;

    let open_override_lag = input.drift_rate.checked_div(input.override_rate)?;
    let lag_sq = open_override_lag.checked_mul(open_override_lag)?;
    let open_override_fit = input
        .w0
        .checked_sub(total_weight.checked_mul(lag_sq)?)?
        .checked_sub(input.override_cost)?;

    let override_beats_frozen = frozen_fit < open_override_fit;
    let override_beats_workaround = workaround_fit < open_override_fit;

    Ok(RulingsDriftOutput {
        total_weight,
        derived_ruling_c1,
        derived_ruling_c2,
        ruling_shifted,
        fit_c1_optimal,
        fit_c2_at_r1,
        fit_c2_optimal,
        frozen_shortfall,
        frozen_fit,
        workaround_share,
        workaround_fit,
        open_override_lag,
        open_override_fit,
        override_beats_frozen,
        override_beats_workaround,
    })
}

/// One row of the `rulings_drift` age sweep.
#[derive(Debug, Clone, Copy)]
pub struct SweepRow {
    /// Circumstance drift rate `v`.
    pub drift_rate: f64,
    /// Rule-set age `tau`.
    pub age: f64,
    /// Dimensionless drift `delta = v * tau`.
    pub drift: f64,
    /// Strict frozen ruling fit `W0 - kappa * delta^2`.
    pub frozen_fit: f64,
    /// Informal workaround share `kappa * delta^2 / (kappa * delta^2 + c_work)`.
    pub workaround_share: f64,
    /// Informal workaround fit.
    pub workaround_fit: f64,
    /// Active formal override fit.
    pub open_override_fit: f64,
}

/// Sweep rule-set age `0.0..=6.0` across drift rates `v in {0.25, 0.5, 1.0}`.
pub fn sweep() -> Vec<SweepRow> {
    let mut rows = Vec::new();
    let w0 = 20.0_f64;
    let kappa = 8.0_f64;
    let c_work = 12.0_f64;
    let p = 1.0_f64;
    let c_ijt = 1.0_f64;
    for drift_rate in [0.25, 0.5, 1.0] {
        let open_override_fit = w0 - kappa * (drift_rate / p).powi(2) - c_ijt;
        for step in 0..=24_u32 {
            let age = f64::from(step) * 0.25;
            let drift = drift_rate * age;
            let gap = kappa * drift * drift;
            let frozen_fit = w0 - gap;
            let workaround_share = gap / (gap + c_work);
            let workaround_fit = w0 - (gap * c_work) / (gap + c_work);
            rows.push(SweepRow {
                drift_rate,
                age,
                drift,
                frozen_fit,
                workaround_share,
                workaround_fit,
                open_override_fit,
            });
        }
    }
    rows
}
