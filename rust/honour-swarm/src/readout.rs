//! Exact Rust mirror of `Unification.Anthro.Swarm.Readout`.

use crate::rational::Rat;
use serde::{Deserialize, Serialize};

/// Input for a dimension-limited readout golden evaluation.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ReadoutInput {
    /// Intrinsic individual dimensionality `D` (`D > 0`).
    pub d_world: usize,
    /// Agent readout feature budget `d`.
    pub d_agent: usize,
    /// Total outcome standard deviation `σy`.
    pub sigma_y: Rat,
    /// Group/outcome correlation `ρ` with `ρ² ≤ 1`.
    pub rho: Rat,
    /// Finite population outcomes `y_i` (optional check of ANOVA decomposition).
    pub pop_outcomes: Vec<Rat>,
    /// Finite population weights `μ_i` summing to `1`.
    pub pop_weights: Vec<Rat>,
    /// Abstract group label for each individual.
    pub pop_groups: Vec<usize>,
}

/// Output for a dimension-limited readout evaluation matching Lean exactly.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ReadoutOutput {
    /// Between-group variance `ρ² σy²`.
    pub between_variance: Rat,
    /// Within-group spread squared `(1 - ρ²) σy²`.
    pub within_spread_sq: Rat,
    /// Optimal MSE with group label included (`d ≥ 1`).
    pub mse_with_group: Rat,
    /// Optimal MSE when the group label is forbidden (`none ∉ S`).
    pub mse_no_group: Rat,
    /// Sharp lower bound on individual-level MSE for any `d`-feature reader.
    pub readout_error_floor: Rat,
    /// Penalty of banning noticing (`mse_no_group - readout_error_floor`).
    pub ban_noticing_penalty: Rat,
    /// Whether `1 < (D + 1) * ρ²` (1-feature reader uniquely selects the group label).
    pub group_beats_single_feature: bool,
    /// Finite-population total variance `totalVar`.
    pub pop_total_var: Rat,
    /// Finite-population between-group variance `betweenVar`.
    pub pop_between_var: Rat,
    /// Finite-population within-group variance `withinVar`.
    pub pop_within_var: Rat,
}

/// Between-group variance `ρ² σy²` (`Readout.betweenVariance`).
pub fn between_variance(sigma_y: Rat, rho: Rat) -> Rat {
    rho.sq() * sigma_y.sq()
}

/// Within-group spread squared `(1 - ρ²) σy²` (`Readout.withinSpreadSq`).
pub fn within_spread_sq(sigma_y: Rat, rho: Rat) -> Rat {
    (Rat::ONE - rho.sq()) * sigma_y.sq()
}

/// Optimal MSE of a `d`-feature reader including the abstract group label (`Readout.mseWithGroup`).
pub fn mse_with_group(
    d_world: usize,
    d_agent: usize,
    sigma_y: Rat,
    rho: Rat,
) -> Result<Rat, String> {
    if d_world == 0 {
        return Err("d_world must be positive".to_owned());
    }
    let used_ind = d_agent.saturating_sub(1).min(d_world);
    let frac = Rat::new((d_world - used_ind) as i128, d_world as i128)?;
    Ok(within_spread_sq(sigma_y, rho) * frac)
}

/// Optimal MSE of a `d`-feature group-blind (censored) reader (`Readout.mseNoGroup`).
pub fn mse_no_group(d_world: usize, d_agent: usize, sigma_y: Rat, rho: Rat) -> Result<Rat, String> {
    if d_world == 0 {
        return Err("d_world must be positive".to_owned());
    }
    let used_ind = d_agent.min(d_world);
    let frac = Rat::new((d_world - used_ind) as i128, d_world as i128)?;
    Ok(between_variance(sigma_y, rho) + within_spread_sq(sigma_y, rho) * frac)
}

/// Sharp lower bound on individual-level MSE for any `d`-feature reader (`Readout.readoutErrorFloor`).
pub fn readout_error_floor(
    d_world: usize,
    d_agent: usize,
    sigma_y: Rat,
    rho: Rat,
) -> Result<Rat, String> {
    if d_agent == 0 {
        return Ok(sigma_y.sq());
    }
    let wg = mse_with_group(d_world, d_agent, sigma_y, rho)?;
    let ng = mse_no_group(d_world, d_agent, sigma_y, rho)?;
    Ok(wg.min(ng))
}

/// Whether `1 < (D + 1) * ρ²` (group label strictly beats any single individual feature).
pub fn group_beats_single_feature(d_world: usize, rho: Rat) -> bool {
    Rat::ONE < Rat::from_usize(d_world + 1) * rho.sq()
}

/// Exact finite-population ANOVA decomposition (`totalVar`, `betweenVar`, `withinVar`).
pub fn finite_variance_decomposition(
    outcomes: &[Rat],
    weights: &[Rat],
    groups: &[usize],
) -> Result<(Rat, Rat, Rat), String> {
    if outcomes.len() != weights.len() || outcomes.len() != groups.len() {
        return Err("population vectors must have equal length".to_owned());
    }
    let mut w_sum = Rat::ZERO;
    for &w in weights {
        if w < Rat::ZERO {
            return Err("population weights must be nonnegative".to_owned());
        }
        w_sum = w_sum + w;
    }
    if w_sum != Rat::ONE {
        return Err("population weights must sum to 1".to_owned());
    }

    let mut pop_mean = Rat::ZERO;
    for (&w, &y) in weights.iter().zip(outcomes.iter()) {
        pop_mean = pop_mean + w * y;
    }

    let mut total_var = Rat::ZERO;
    let mut between_var = Rat::ZERO;
    let mut within_var = Rat::ZERO;

    for i in 0..outcomes.len() {
        let g = groups[i];
        let mut g_weight = Rat::ZERO;
        let mut g_weighted_y = Rat::ZERO;
        for j in 0..outcomes.len() {
            if groups[j] == g {
                g_weight = g_weight + weights[j];
                g_weighted_y = g_weighted_y + weights[j] * outcomes[j];
            }
        }
        let g_mean = if g_weight == Rat::ZERO {
            Rat::ZERO
        } else {
            g_weighted_y.checked_div(g_weight)?
        };
        total_var = total_var + weights[i] * (outcomes[i] - pop_mean).sq();
        between_var = between_var + weights[i] * (g_mean - pop_mean).sq();
        within_var = within_var + weights[i] * (outcomes[i] - g_mean).sq();
    }

    Ok((total_var, between_var, within_var))
}

/// Evaluate a full readout request against the Lean definitions.
pub fn evaluate(input: &ReadoutInput) -> Result<ReadoutOutput, String> {
    let sigma_y = input.sigma_y.normalized()?;
    let rho = input.rho.normalized()?;
    if rho.sq() > Rat::ONE {
        return Err("rho^2 must be at most 1".to_owned());
    }
    let outcomes: Vec<Rat> = input
        .pop_outcomes
        .iter()
        .map(|r| r.normalized())
        .collect::<Result<_, _>>()?;
    let weights: Vec<Rat> = input
        .pop_weights
        .iter()
        .map(|r| r.normalized())
        .collect::<Result<_, _>>()?;

    let bv = between_variance(sigma_y, rho);
    let ws = within_spread_sq(sigma_y, rho);
    let wg = mse_with_group(input.d_world, input.d_agent, sigma_y, rho)?;
    let ng = mse_no_group(input.d_world, input.d_agent, sigma_y, rho)?;
    let floor = readout_error_floor(input.d_world, input.d_agent, sigma_y, rho)?;
    let penalty = ng - floor;
    let (pop_total_var, pop_between_var, pop_within_var) =
        finite_variance_decomposition(&outcomes, &weights, &input.pop_groups)?;

    Ok(ReadoutOutput {
        between_variance: bv,
        within_spread_sq: ws,
        mse_with_group: wg,
        mse_no_group: ng,
        readout_error_floor: floor,
        ban_noticing_penalty: penalty,
        group_beats_single_feature: group_beats_single_feature(input.d_world, rho),
        pop_total_var,
        pop_between_var,
        pop_within_var,
    })
}
