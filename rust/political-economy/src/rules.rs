//! Module 6: Rules and the good — low-D cuts, strict-rule and single-axis agency collapse,
//! and the moving interior good region.
//!
//! Mirrors `Unification.Anthro.PoliticalEconomy.RulesAndGood`.

use crate::{Error, Rational, Result};
use serde::{Deserialize, Serialize};

/// Input for exact Module 6 evaluation.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RulesInput {
    /// Coupled multilevel budget `B > 0`.
    pub budget: Rational,
    /// Condition-alignment sensitivity `k >= 0`.
    pub sensitivity: Rational,
    /// Environmental condition parameter `theta in (0, 1)`.
    pub condition: Rational,
    /// Candidate agency allocation `a in [0, B]`.
    pub agency: Rational,
}

/// Exact rational output for Module 6.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct RulesOutput {
    /// Multilevel welfare `a * (B - a) - k * (a - theta * B)^2`.
    pub welfare: Rational,
    /// Unique interior optimum `B * (1 + 2 * k * theta) / (2 * (1 + k))`.
    pub optimum_agency: Rational,
    /// Optimal welfare `B^2 * (1 + 4 * k * theta * (1 - theta)) / (4 * (1 + k))`.
    pub optimum_welfare: Rational,
    /// Welfare at total rule without override (`a = 0`).
    pub total_rule_welfare: Rational,
    /// Welfare at unconstrained single-tier agency (`a = B`).
    pub unconstrained_agency_welfare: Rational,
    /// Shortfall `optimum_welfare - welfare = (1 + k) * (a - optimum_agency)^2`.
    pub shortfall: Rational,
    /// Whether `agency` lies in the positive-welfare good region (`welfare > 0`).
    pub in_good_region: bool,
}

/// Exact multilevel welfare `a * (B - a) - k * (a - theta * B)^2`.
pub fn multilevel_welfare(
    budget: Rational,
    sensitivity: Rational,
    condition: Rational,
    agency: Rational,
) -> Result<Rational> {
    let prod = agency.checked_mul(budget.checked_sub(agency)?)?;
    let diff = agency.checked_sub(condition.checked_mul(budget)?)?;
    let pen = sensitivity.checked_mul(diff.checked_mul(diff)?)?;
    prod.checked_sub(pen)
}

/// Evaluate exact multilevel welfare, interior optimum, and both boundary collapses.
pub fn evaluate(input: RulesInput) -> Result<RulesOutput> {
    if input.budget <= Rational::ZERO
        || input.sensitivity < Rational::ZERO
        || input.condition <= Rational::ZERO
        || input.condition >= Rational::ONE
    {
        return Err(Error::InvalidDomain(
            "require B > 0, k >= 0, and 0 < theta < 1",
        ));
    }
    let two = Rational::integer(2);
    let one_plus_k = Rational::ONE.checked_add(input.sensitivity)?;
    let num = input.budget.checked_mul(
        Rational::ONE.checked_add(
            two.checked_mul(input.sensitivity)?
                .checked_mul(input.condition)?,
        )?,
    )?;
    let den = two.checked_mul(one_plus_k)?;
    let optimum_agency = num.checked_div(den)?;

    let welfare = multilevel_welfare(
        input.budget,
        input.sensitivity,
        input.condition,
        input.agency,
    )?;
    let optimum_welfare = multilevel_welfare(
        input.budget,
        input.sensitivity,
        input.condition,
        optimum_agency,
    )?;
    let total_rule_welfare = multilevel_welfare(
        input.budget,
        input.sensitivity,
        input.condition,
        Rational::ZERO,
    )?;
    let unconstrained_agency_welfare = multilevel_welfare(
        input.budget,
        input.sensitivity,
        input.condition,
        input.budget,
    )?;
    let shortfall = optimum_welfare.checked_sub(welfare)?;

    Ok(RulesOutput {
        welfare,
        optimum_agency,
        optimum_welfare,
        total_rule_welfare,
        unconstrained_agency_welfare,
        shortfall,
        in_good_region: welfare > Rational::ZERO,
    })
}

/// One row of the rules-and-the-good sweep across conditions `theta` and agency `a`.
#[derive(Debug, Clone, Copy, Serialize)]
pub struct RulesSweepRow {
    /// Environmental condition `theta`.
    pub condition: f64,
    /// Agency allocation `a` on `[0, B]` (`B = 10`).
    pub agency: f64,
    /// Unique interior optimum `a*(theta)`.
    pub optimum_agency: f64,
    /// Multilevel welfare `W(B, k, theta, a)`.
    pub welfare: f64,
    /// Optimal welfare `W(B, k, theta, a*)`.
    pub optimum_welfare: f64,
    /// Whether `(theta, a)` lies inside the positive-welfare good region.
    pub in_good_region: bool,
}

/// Sweep conditions `theta in {0.2, 0.35, 0.5, 0.65, 0.8}` and agency `a in 0..=10`.
pub fn sweep() -> Vec<RulesSweepRow> {
    let b = 10.0_f64;
    let k = 2.0_f64;
    let mut rows = Vec::new();
    for theta in [0.2, 0.35, 0.5, 0.65, 0.8] {
        let a_star = b * (1.0 + 2.0 * k * theta) / (2.0 * (1.0 + k));
        let w_star = a_star * (b - a_star) - k * (a_star - theta * b).powi(2);
        for a_idx in 0..=20 {
            let a = f64::from(a_idx) * 0.5;
            let w = a * (b - a) - k * (a - theta * b).powi(2);
            rows.push(RulesSweepRow {
                condition: theta,
                agency: a,
                optimum_agency: a_star,
                welfare: w,
                optimum_welfare: w_star,
                in_good_region: w > 0.0,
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
    fn mirror_extremes_collapse_and_interior_moves_with_conditions() {
        let r_mid = evaluate(RulesInput {
            budget: q(10, 1),
            sensitivity: q(2, 1),
            condition: q(1, 2),
            agency: q(5, 1),
        });
        let r_hi = evaluate(RulesInput {
            budget: q(10, 1),
            sensitivity: q(2, 1),
            condition: q(4, 5),
            agency: q(5, 1),
        });
        assert!(r_mid.is_ok() && r_hi.is_ok());
        if let (Ok(m), Ok(h)) = (r_mid, r_hi) {
            assert_eq!(m.total_rule_welfare, m.unconstrained_agency_welfare);
            assert!(m.total_rule_welfare < Rational::ZERO);
            assert!(m.in_good_region);
            assert_eq!(m.optimum_agency, q(5, 1));
            assert_eq!(m.shortfall, Rational::ZERO);
            assert!(h.optimum_agency > m.optimum_agency);
            assert!(h.optimum_agency < q(10, 1));
        }
    }
}
