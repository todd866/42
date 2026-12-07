//! Module 11: Voluntary signal versus enforced rule — readout-priced feature-forgoing,
//! Spence–Grafen separation vs pooling mandate, and asymmetric exposure incidence
//! ("luxury beliefs" CONJECTURE, Henderson 2019/2024).
//!
//! Mirrors `Unification.Anthro.PoliticalEconomy.VoluntarySignal`.
//! Groups enter strictly as numeric exposure and variance parameters.

use crate::{Error, Rational, Result};
use serde::{Deserialize, Serialize};

/// Input for exact Module 11 evaluation.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SignalInput {
    /// Insulated (signalling) type's exposure `lambda_H > 0`.
    pub exposure_low: Rational,
    /// Exposed (non-signalling) type's exposure `lambda_L > lambda_H`.
    pub exposure_high: Rational,
    /// Statistical value of the forgone informative feature `DeltaI > 0` (`truthBetweenVar`).
    pub info_value: Rational,
    /// Status / trust reward earned by sending a separating signal `S > 0`.
    pub status_reward: Rational,
}

/// Exact output for Module 11.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct SignalOutput {
    /// Forgone-feature cost for the insulated type `lambda_H * DeltaI`.
    pub cost_low: Rational,
    /// Forgone-feature cost for the exposed type `lambda_L * DeltaI`.
    pub cost_high: Rational,
    /// Voluntary separating payoff for the insulated type `S - lambda_H * DeltaI`.
    pub voluntary_payoff_low: Rational,
    /// Voluntary signalling payoff if the exposed type tried to mimic `S - lambda_L * DeltaI`.
    pub voluntary_mimic_high: Rational,
    /// Whether voluntary feature-forgoing is a strict separating equilibrium (`cost_low < S < cost_high`).
    pub voluntary_separates: bool,
    /// Universal mandate payoff for the insulated type `-lambda_H * DeltaI` (separation destroyed).
    pub mandate_payoff_low: Rational,
    /// Universal mandate payoff for the exposed type `-lambda_L * DeltaI`.
    pub mandate_payoff_high: Rational,
    /// Whether the universal mandate preserves separation (always `false` — pooling).
    pub mandate_separates: bool,
    /// Excess mandate cost borne by the exposed type over the insulated type `(lambda_L - lambda_H) * DeltaI`.
    pub exposure_cost_gap: Rational,
    /// Luxury-belief welfare gap `voluntary_payoff_low - mandate_payoff_high`.
    pub luxury_belief_gap: Rational,
}

/// Evaluate exact voluntary separation, pooling mandate losses, and luxury-belief incidence.
pub fn evaluate(i: SignalInput) -> Result<SignalOutput> {
    if i.exposure_low <= Rational::ZERO
        || i.exposure_high <= i.exposure_low
        || i.info_value <= Rational::ZERO
        || i.status_reward <= Rational::ZERO
    {
        return Err(Error::InvalidDomain(
            "invalid voluntary-signal vs mandate parameters",
        ));
    }

    let cost_low = i.exposure_low.checked_mul(i.info_value)?;
    let cost_high = i.exposure_high.checked_mul(i.info_value)?;
    let voluntary_payoff_low = i.status_reward.checked_sub(cost_low)?;
    let voluntary_mimic_high = i.status_reward.checked_sub(cost_high)?;
    let voluntary_separates = cost_low < i.status_reward && i.status_reward < cost_high;

    let mandate_payoff_low = Rational::ZERO.checked_sub(cost_low)?;
    let mandate_payoff_high = Rational::ZERO.checked_sub(cost_high)?;
    let mandate_separates = false;

    let exposure_cost_gap = cost_high.checked_sub(cost_low)?;
    let luxury_belief_gap = voluntary_payoff_low.checked_sub(mandate_payoff_high)?;

    Ok(SignalOutput {
        cost_low,
        cost_high,
        voluntary_payoff_low,
        voluntary_mimic_high,
        voluntary_separates,
        mandate_payoff_low,
        mandate_payoff_high,
        mandate_separates,
        exposure_cost_gap,
        luxury_belief_gap,
    })
}

/// One row of the Module 11 exposure-incidence sweep.
#[derive(Debug, Clone, Copy, Serialize)]
pub struct SignalSweepRow {
    /// Individual exposure weight `lambda`.
    pub exposure: f64,
    /// Value of the forgone informative feature `DeltaI`.
    pub info_value: f64,
    /// Status reward `S`.
    pub status_reward: f64,
    /// Voluntary payoff `max(0, S - lambda * DeltaI)` under opt-out choice.
    pub voluntary_welfare: f64,
    /// Universal mandate payoff `-lambda * DeltaI` (separation destroyed).
    pub mandate_welfare: f64,
    /// Forced welfare loss from mandating the signal `voluntary_welfare - mandate_welfare`.
    pub forced_loss: f64,
    /// Whether this individual voluntarily signals (`lambda * DeltaI < S`).
    pub voluntarily_signals: bool,
}

/// Sweep individual exposure `lambda in [0.1, 3.0]` across feature information values
/// `DeltaI in {2.0, 5.0, 8.0}` at fixed status reward `S = 4.0`.
pub fn sweep() -> Vec<SignalSweepRow> {
    let status_reward = 4.0_f64;
    let mut rows = Vec::new();
    for info_value in [2.0_f64, 5.0, 8.0] {
        for idx in 1..=15_u32 {
            let exposure = f64::from(idx) * 0.2;
            let cost = exposure * info_value;
            let voluntarily_signals = cost < status_reward;
            let voluntary_welfare = if voluntarily_signals {
                status_reward - cost
            } else {
                0.0
            };
            let mandate_welfare = -cost;
            rows.push(SignalSweepRow {
                exposure,
                info_value,
                status_reward,
                voluntary_welfare,
                mandate_welfare,
                forced_loss: voluntary_welfare - mandate_welfare,
                voluntarily_signals,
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
    fn voluntary_separates_while_mandate_pools_and_transfers_cost() {
        let input = SignalInput {
            exposure_low: q(1, 5),
            exposure_high: q(2, 1),
            info_value: q(5, 1),
            status_reward: q(4, 1),
        };
        let out = evaluate(input);
        assert!(out.is_ok());
        if let Ok(o) = out {
            assert!(o.voluntary_separates);
            assert!(!o.mandate_separates);
            assert_eq!(o.voluntary_payoff_low, q(3, 1));
            assert_eq!(o.mandate_payoff_low, q(-1, 1));
            assert_eq!(o.mandate_payoff_high, q(-10, 1));
            assert_eq!(o.exposure_cost_gap, q(9, 1));
            assert_eq!(o.luxury_belief_gap, q(13, 1));
        }
    }
}
