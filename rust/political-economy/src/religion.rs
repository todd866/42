//! Module 5: Costly signalling as political religion — strictness screening, interior
//! code-strength optimum, escalating race overshoot, and irreversible complicity lock-in.
//!
//! Mirrors `Unification.Anthro.PoliticalEconomy.PoliticalReligion`.

use crate::{Error, Rational, Result};
use serde::{Deserialize, Serialize};

/// Input for exact Module 5 evaluation.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ReligionInput {
    /// Club public-good benefit `B > 0`.
    pub club_benefit: Rational,
    /// Committed-type marginal strictness cost `cHigh > 0`.
    pub cost_high: Rational,
    /// Free-rider marginal strictness cost `cLow > cHigh`.
    pub cost_low: Rational,
    /// Proposed strictness / code strength `s >= 0`.
    pub strictness: Rational,
    /// Gross badge-saving ceiling `M > c_carry`.
    pub badge_ceiling: Rational,
    /// Marginal carrying cost `c_carry > 0`.
    pub carrying_cost: Rational,
    /// Baseline stay payoff `uStay`.
    pub u_stay: Rational,
    /// Baseline defect payoff `uDefect`.
    pub u_defect: Rational,
    /// Irreversible complicity exit penalty `exitPenalty >= 0`.
    pub exit_penalty: Rational,
    /// Complicity retractability `rho in [0, 1]`.
    pub retractability: Rational,
}

/// Exact output for Module 5 (`f64` for square-root interior optimum `s*`, exact `Rational` elsewhere).
#[derive(Debug, Clone, Copy, PartialEq, Serialize, Deserialize)]
pub struct ReligionOutput {
    /// Lower screening threshold `B / cLow`.
    pub screen_min: Rational,
    /// Upper screening threshold `B / cHigh`.
    pub screen_max: Rational,
    /// Whether `strictness` strictly screens free-riders out while keeping committed types in.
    pub screens_free_riders: bool,
    /// Exact code welfare `M * s / (1 + s) - c * s`.
    pub code_welfare: Rational,
    /// Interior optimal code strength `sqrt(M / c) - 1`.
    pub optimal_code_strength: f64,
    /// Welfare at the interior optimum `M * s* / (1 + s*) - c * s*`.
    pub optimal_code_welfare: f64,
    /// Whether `strictness` has overshot the interior optimum.
    pub overshoots_optimum: bool,
    /// Post-complicity defection payoff `uDefect - (1 - rho) * exitPenalty`.
    pub post_complicity_defect: Rational,
    /// Whether complicity locks the individual in (`post_complicity_defect < u_stay`).
    pub complicity_binds: bool,
}

/// Evaluate exact screening, code welfare, interior optimum, and complicity lock-in.
pub fn evaluate(input: ReligionInput) -> Result<ReligionOutput> {
    if input.club_benefit <= Rational::ZERO
        || input.cost_high <= Rational::ZERO
        || input.cost_low <= Rational::ZERO
        || input.strictness < Rational::ZERO
        || input.carrying_cost <= Rational::ZERO
        || input.badge_ceiling <= input.carrying_cost
        || input.exit_penalty < Rational::ZERO
        || !input.retractability.is_unit()
    {
        return Err(Error::InvalidDomain(
            "invalid political religion parameters",
        ));
    }

    let screen_min = input.club_benefit.checked_div(input.cost_low)?;
    let screen_max = input.club_benefit.checked_div(input.cost_high)?;
    let screens_free_riders = screen_min < input.strictness && input.strictness < screen_max;

    let one_plus_s = Rational::ONE.checked_add(input.strictness)?;
    let gross = input
        .badge_ceiling
        .checked_mul(input.strictness)?
        .checked_div(one_plus_s)?;
    let carry = input.carrying_cost.checked_mul(input.strictness)?;
    let code_welfare = gross.checked_sub(carry)?;

    let m_f = input.badge_ceiling.to_f64();
    let c_f = input.carrying_cost.to_f64();
    let s_star = (m_f / c_f).sqrt() - 1.0;
    let optimal_code_welfare = m_f * s_star / (1.0 + s_star) - c_f * s_star;
    let overshoots_optimum = input.strictness.to_f64() > s_star;

    let retained_penalty = Rational::ONE
        .checked_sub(input.retractability)?
        .checked_mul(input.exit_penalty)?;
    let post_complicity_defect = input.u_defect.checked_sub(retained_penalty)?;
    let complicity_binds = post_complicity_defect < input.u_stay;

    Ok(ReligionOutput {
        screen_min,
        screen_max,
        screens_free_riders,
        code_welfare,
        optimal_code_strength: s_star,
        optimal_code_welfare,
        overshoots_optimum,
        post_complicity_defect,
        complicity_binds,
    })
}

/// One row of the escalating signalling race sweep.
#[derive(Debug, Clone, Copy, Serialize)]
pub struct ReligionSweepRow {
    /// Escalation round `n`.
    pub round: usize,
    /// Required code strength `s_n = s_0 + n * delta`.
    pub code_strength: f64,
    /// Unique interior optimum `s* = sqrt(M / c) - 1`.
    pub optimal_strength: f64,
    /// Net code welfare `M * s / (1 + s) - c * s`.
    pub code_welfare: f64,
    /// Welfare shortfall `W(s*) - W(s_n)`.
    pub welfare_shortfall: f64,
    /// Whether free-riders are screened out (`B/cL < s < B/cH`).
    pub screens_free_riders: bool,
    /// Whether the race has overshot the interior optimum (`s_n > s*`).
    pub overshot: bool,
}

/// Sweep an escalating signalling race `s_n = 0.25 * n` (`n = 0..=24`) with `M = 9, c = 1` (`s* = 2`).
pub fn sweep() -> Vec<ReligionSweepRow> {
    let m = 9.0_f64;
    let c = 1.0_f64;
    let s_star = (m / c).sqrt() - 1.0; // exact 2.0
    let w_star = m * s_star / (1.0 + s_star) - c * s_star; // exact 4.0
    let b = 6.0;
    let c_high = 2.0;
    let c_low = 6.0;

    (0..=36)
        .map(|round| {
            let s = (round as f64) * 0.25;
            let w = m * s / (1.0 + s) - c * s;
            ReligionSweepRow {
                round,
                code_strength: s,
                optimal_strength: s_star,
                code_welfare: w,
                welfare_shortfall: w_star - w,
                screens_free_riders: s > b / c_low && s < b / c_high,
                overshot: s > s_star,
            }
        })
        .collect()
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
    fn interior_optimum_race_overshoot_and_complicity() {
        // M = 9, c = 1 => exact interior optimum s* = 2, W(s*) = 4.
        let at_opt = ReligionInput {
            club_benefit: q(6, 1),
            cost_high: q(2, 1),
            cost_low: q(6, 1),
            strictness: q(2, 1),
            badge_ceiling: q(9, 1),
            carrying_cost: q(1, 1),
            u_stay: q(2, 1),
            u_defect: q(5, 1),
            exit_penalty: q(6, 1),
            retractability: Rational::ZERO,
        };
        let over = ReligionInput {
            strictness: q(9, 1), // > M/c - 1 = 8 => negative welfare
            ..at_opt
        };
        let r_opt = evaluate(at_opt);
        let r_over = evaluate(over);
        assert!(r_opt.is_ok() && r_over.is_ok());
        if let (Ok(ro), Ok(rv)) = (r_opt, r_over) {
            assert!(ro.screens_free_riders);
            assert_eq!(ro.code_welfare, q(4, 1));
            assert!((ro.optimal_code_strength - 2.0).abs() < 1e-12);
            assert!(ro.complicity_binds);
            assert!(rv.overshoots_optimum);
            assert!(rv.code_welfare < Rational::ZERO);
        }
    }
}
