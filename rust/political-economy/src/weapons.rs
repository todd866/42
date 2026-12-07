//! Module 3: Weapons versus badges — irreversibility window and high-D dominance readout.
//!
//! Mirrors `Unification.Anthro.PoliticalEconomy.WeaponsBadges`.

use crate::{Error, Rational, Result};
use serde::{Deserialize, Serialize};

/// Input for exact evaluation of retractability separation and somatic-vs-coalition dominance.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct WeaponsInput {
    /// Low-type wage.
    pub wage_low: Rational,
    /// High-type wage.
    pub wage_high: Rational,
    /// Nominal signal creation cost for high type (`cHigh`).
    pub cost_high: Rational,
    /// Nominal signal creation cost for low type (`cLow`).
    pub cost_low: Rational,
    /// Retraction recovery fraction `rho in [0, 1]` (`0` = irreversible bone growth, `1` = retractable).
    pub retractability: Rational,
    /// Weight on individual somatic formidability.
    pub w_somatic: Rational,
    /// Weight on coalition support.
    pub w_coalition: Rational,
    /// Weight on prestige/reputation.
    pub w_prestige: Rational,
    /// Individual 1 somatic cue, coalition, prestige.
    pub ind1: [Rational; 3],
    /// Individual 2 somatic cue, coalition, prestige.
    pub ind2: [Rational; 3],
}

/// Exact output for Module 3.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct WeaponsOutput {
    /// Net high-type cost `(1 - rho) * cHigh`.
    pub net_cost_high: Rational,
    /// Net low-type cost `(1 - rho) * cLow`.
    pub net_cost_low: Rational,
    /// Separating window width `(1 - rho) * (cLow - cHigh)`.
    pub window_width: Rational,
    /// Wage gap `wage_high - wage_low`.
    pub wage_gap: Rational,
    /// Whether strict Spence–Grafen separation holds at this `rho`.
    pub strict_separating: bool,
    /// Individual 1 total dominance.
    pub dominance1: Rational,
    /// Individual 2 total dominance.
    pub dominance2: Rational,
    /// Whether coalition + prestige reverses the 1D somatic ordering.
    pub somatic_ranking_reversed: bool,
}

/// Evaluate exact irreversibility separation and high-D dominance comparison.
pub fn evaluate(input: WeaponsInput) -> Result<WeaponsOutput> {
    if !input.retractability.is_unit() {
        return Err(Error::InvalidDomain(
            "retractability rho must lie in [0, 1]",
        ));
    }
    if input.wage_high <= input.wage_low {
        return Err(Error::InvalidDomain("wage_high must exceed wage_low"));
    }
    if input.cost_high < Rational::ZERO || input.cost_low < Rational::ZERO {
        return Err(Error::InvalidDomain("signal costs must be nonnegative"));
    }

    let keep = Rational::ONE.checked_sub(input.retractability)?;
    let net_cost_high = keep.checked_mul(input.cost_high)?;
    let net_cost_low = keep.checked_mul(input.cost_low)?;
    let window_width = net_cost_low.checked_sub(net_cost_high)?;
    let wage_gap = input.wage_high.checked_sub(input.wage_low)?;
    let strict_separating = net_cost_high < wage_gap && wage_gap < net_cost_low;

    let dom = |x: [Rational; 3]| -> Result<Rational> {
        let t0 = input.w_somatic.checked_mul(x[0])?;
        let t1 = input.w_coalition.checked_mul(x[1])?;
        let t2 = input.w_prestige.checked_mul(x[2])?;
        t0.checked_add(t1)?.checked_add(t2)
    };
    let dominance1 = dom(input.ind1)?;
    let dominance2 = dom(input.ind2)?;
    let somatic_ranking_reversed = (input.ind1[0] > input.ind2[0] && dominance1 < dominance2)
        || (input.ind2[0] > input.ind1[0] && dominance2 < dominance1);

    Ok(WeaponsOutput {
        net_cost_high,
        net_cost_low,
        window_width,
        wage_gap,
        strict_separating,
        dominance1,
        dominance2,
        somatic_ranking_reversed,
    })
}

/// One row of the weapons-vs-badges sweep across retractability `rho` and coalition size.
#[derive(Debug, Clone, Copy, Serialize)]
pub struct WeaponsSweepRow {
    /// Retraction recovery fraction `rho`.
    pub retractability: f64,
    /// Separating window width `(1 - rho) * (cLow - cHigh)`.
    pub window_width: f64,
    /// Whether separation holds at `wage_gap = 6`.
    pub separates: bool,
    /// Coalition size `n_coalition` coordinated by badge.
    pub coalition_size: usize,
    /// Focal somatic formidability vs rival somatic formidability gap `s_rival - s_focal`.
    pub somatic_deficit: f64,
    /// Realized dominance margin `D_coalition - D_lone_strong`.
    pub dominance_margin: f64,
    /// Whether the badge-coordinated coalition overrides the somatic weapon advantage.
    pub coalition_wins: bool,
}

/// Sweep retractability `rho in [0, 1]` and coalition size `1..=8`.
pub fn sweep() -> Vec<WeaponsSweepRow> {
    let c_high = 4.0;
    let c_low = 10.0;
    let wage_gap = 6.0;
    let w_somatic = 1.0;
    let w_coalition = 1.5;
    let somatic_deficit = 4.0;

    let mut rows = Vec::new();
    for r_idx in 0..=10 {
        let rho = f64::from(r_idx) / 10.0;
        let net_h = (1.0 - rho) * c_high;
        let net_l = (1.0 - rho) * c_low;
        let width = net_l - net_h;
        let separates = net_h < wage_gap && wage_gap < net_l;
        for coalition_size in 1..=6 {
            let margin =
                w_coalition * ((coalition_size as f64) - 1.0) - w_somatic * somatic_deficit;
            rows.push(WeaponsSweepRow {
                retractability: rho,
                window_width: width,
                separates,
                coalition_size,
                somatic_deficit,
                dominance_margin: margin,
                coalition_wins: margin > 0.0,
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
    fn irreversibility_widens_window_and_coalition_reverses_somatic_order() {
        let base = WeaponsInput {
            wage_low: q(0, 1),
            wage_high: q(6, 1),
            cost_high: q(4, 1),
            cost_low: q(10, 1),
            retractability: Rational::ZERO,
            w_somatic: q(1, 1),
            w_coalition: q(2, 1),
            w_prestige: q(1, 1),
            ind1: [q(9, 1), q(0, 1), q(0, 1)],
            ind2: [q(5, 1), q(3, 1), q(1, 1)],
        };
        let out0 = evaluate(base);
        let out1 = evaluate(WeaponsInput {
            retractability: Rational::ONE,
            ..base
        });
        assert!(out0.is_ok() && out1.is_ok());
        if let (Ok(r0), Ok(r1)) = (out0, out1) {
            assert!(r0.strict_separating);
            assert!(!r1.strict_separating);
            assert_eq!(r0.window_width, q(6, 1));
            assert_eq!(r1.window_width, Rational::ZERO);
            assert!(r0.somatic_ranking_reversed);
            assert_eq!(r0.dominance1, q(9, 1));
            assert_eq!(r0.dominance2, q(12, 1));
        }
    }
}
