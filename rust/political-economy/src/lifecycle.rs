//! Module 14: Rule lifecycle, corruption as informal override, and politics as continuous
//! override — fixed rules good at introduction, drift-driven welfare gap, grease regime
//! (Leff 1964; Huntington 1968; Ledeneva 1998; Scott 1985), crossover to breaking/resetting
//! the code, continuous political bargaining (Crick 1962), and engagement with Graeber
//! (2011, 2015).
//!
//! Mirrors `Unification.Anthro.PoliticalEconomy.RuleLifecycle`.

use crate::{Error, Rational, Result};
use serde::{Deserialize, Serialize};

/// Lifecycle stage of a fixed rule under environmental drift.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum LifecycleRegime {
    /// Young rule: keeping strict enforcement still beats breaking the rule.
    YoungRule,
    /// Middle corrupt empire: strict enforcement is worse than breaking, yet informal
    /// override (grease) keeps welfare above the break/reset threshold.
    GreaseEmpire,
    /// Degenerate rule: even optimal informal override falls below breaking/resetting.
    BreakCrossover,
}

/// Input for exact rational Module 14 evaluation (matches Lean golden vectors).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LifecycleInput {
    /// Aligned baseline coordination surplus `W0 > 0`.
    pub baseline_welfare: Rational,
    /// Misalignment sensitivity `kappa > 0`.
    pub sensitivity: Rational,
    /// World rate of change `v > 0`.
    pub drift_rate: Rational,
    /// Rule-set age `tau >= 0`.
    pub rule_age: Rational,
    /// Convex informal-override friction/extraction cost `cInf > 0`.
    pub informal_cost: Rational,
    /// Disruption cost of breaking / resetting the code `cBreak > 0`.
    pub break_cost: Rational,
    /// Continuous political adjustment rate `p > 0` (Crick 1962).
    pub politics_rate: Rational,
    /// Ongoing political bargaining cost `cPol >= 0`.
    pub politics_cost: Rational,
}

/// Exact rational output for Module 14.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct LifecycleOutput {
    /// Dimensionless drift `delta = v * tau`.
    pub drift: Rational,
    /// Welfare gap of rigid enforcement `kappa * delta^2`.
    pub welfare_gap: Rational,
    /// Strict-enforcement welfare `W0 - kappa * delta^2`.
    pub strict_welfare: Rational,
    /// Equilibrium corruption share `kappa * delta^2 / (kappa * delta^2 + cInf)`.
    pub corruption_share: Rational,
    /// Grease-regime welfare under optimal informal override `W0 - grease_loss`.
    pub grease_welfare: Rational,
    /// Welfare gain of informal override over strict enforcement `grease_welfare - strict_welfare`.
    pub grease_gain: Rational,
    /// Welfare of breaking / resetting the rule code `W0 - cBreak`.
    pub break_welfare: Rational,
    /// Continuous-politics welfare `W0 - kappa * (v / p)^2 - cPol`.
    pub politics_welfare: Rational,
    /// Equilibrium corruption under continuous politics `corruptionShare(v / p)`.
    pub politics_corruption: Rational,
    /// Lifecycle regime (`young_rule`, `grease_empire`, or `break_crossover`).
    pub regime: LifecycleRegime,
    /// Whether informal override strictly beats strict enforcement (`grease > strict`).
    pub corruption_raises_welfare: bool,
    /// Whether breaking/resetting strictly beats even the greased corrupt empire (`break > grease`).
    pub breaking_beats_grease: bool,
    /// Whether continuous politics dominates both strict enforcement and corruption.
    pub politics_dominates_both: bool,
}

/// Exact equilibrium corruption share `kappa * delta^2 / (kappa * delta^2 + cInf)`.
pub fn corruption_share(
    sensitivity: Rational,
    informal_cost: Rational,
    drift: Rational,
) -> Result<Rational> {
    let gap = sensitivity.checked_mul(drift.checked_mul(drift)?)?;
    gap.checked_div(gap.checked_add(informal_cost)?)
}

/// Evaluate exact rule lifecycle, informal-override corruption, crossover, and politics.
pub fn evaluate(i: LifecycleInput) -> Result<LifecycleOutput> {
    if i.baseline_welfare <= Rational::ZERO
        || i.sensitivity <= Rational::ZERO
        || i.drift_rate <= Rational::ZERO
        || i.rule_age < Rational::ZERO
        || i.informal_cost <= Rational::ZERO
        || i.break_cost <= Rational::ZERO
        || i.politics_rate <= Rational::ZERO
        || i.politics_cost < Rational::ZERO
    {
        return Err(Error::InvalidDomain("invalid rule lifecycle parameters"));
    }

    let drift = i.drift_rate.checked_mul(i.rule_age)?;
    let welfare_gap = i.sensitivity.checked_mul(drift.checked_mul(drift)?)?;
    let strict_welfare = i.baseline_welfare.checked_sub(welfare_gap)?;

    let denom = welfare_gap.checked_add(i.informal_cost)?;
    let corruption = welfare_gap.checked_div(denom)?;
    let grease_loss = welfare_gap
        .checked_mul(i.informal_cost)?
        .checked_div(denom)?;
    let grease_welfare = i.baseline_welfare.checked_sub(grease_loss)?;
    let grease_gain = grease_welfare.checked_sub(strict_welfare)?;

    let break_welfare = i.baseline_welfare.checked_sub(i.break_cost)?;

    let pol_lag = i.drift_rate.checked_div(i.politics_rate)?;
    let pol_gap = i.sensitivity.checked_mul(pol_lag.checked_mul(pol_lag)?)?;
    let politics_welfare = i
        .baseline_welfare
        .checked_sub(pol_gap)?
        .checked_sub(i.politics_cost)?;
    let politics_corruption = corruption_share(i.sensitivity, i.informal_cost, pol_lag)?;

    let regime = if strict_welfare >= break_welfare {
        LifecycleRegime::YoungRule
    } else if grease_welfare >= break_welfare {
        LifecycleRegime::GreaseEmpire
    } else {
        LifecycleRegime::BreakCrossover
    };

    Ok(LifecycleOutput {
        drift,
        welfare_gap,
        strict_welfare,
        corruption_share: corruption,
        grease_welfare,
        grease_gain,
        break_welfare,
        politics_welfare,
        politics_corruption,
        regime,
        corruption_raises_welfare: grease_welfare > strict_welfare,
        breaking_beats_grease: break_welfare > grease_welfare,
        politics_dominates_both: politics_welfare > grease_welfare
            && grease_welfare >= strict_welfare,
    })
}

/// One row of the Module 14 rule-lifecycle age sweep (including a periodic code reset).
#[derive(Debug, Clone, Copy, Serialize)]
pub struct LifecycleSweepRow {
    /// Elapsed calendar time `t`.
    pub time: f64,
    /// Effective rule-set age `tau` (resets to `0` at `t = 24` to illustrate post-reset drop).
    pub rule_age: f64,
    /// Dimensionless drift `delta = v * tau`.
    pub drift: f64,
    /// Welfare gap `kappa * delta^2`.
    pub welfare_gap: f64,
    /// Strict-enforcement welfare `W0 - kappa * delta^2`.
    pub strict_welfare: f64,
    /// Grease-regime welfare under optimal informal override.
    pub grease_welfare: f64,
    /// Break / reset welfare baseline `W0 - cBreak`.
    pub break_welfare: f64,
    /// Continuous-politics welfare `W0 - kappa * (v / p)^2 - cPol`.
    pub politics_welfare: f64,
    /// Equilibrium corruption share `phi*`.
    pub corruption_share: f64,
    /// Regime label (`young_rule`, `grease_empire`, `break_crossover`).
    pub regime: &'static str,
}

/// Sweep calendar time `t in [0, 36]` with world drift rate `v = 0.25`, baseline `W0 = 10`,
/// `kappa = 1.0`, `cInf = 12.0`, `cBreak = 6.0`, `p = 0.5`, `cPol = 1.0`, including a code
/// reset at `t = 24` showing corruption falling back to `0` and climbing again.
pub fn sweep() -> Vec<LifecycleSweepRow> {
    let w0 = 10.0_f64;
    let kappa = 1.0_f64;
    let v = 0.25_f64;
    let c_inf = 12.0_f64;
    let c_break = 6.0_f64;
    let p = 0.5_f64;
    let c_pol = 1.0_f64;

    let break_welfare = w0 - c_break;
    let pol_lag = v / p;
    let politics_welfare = w0 - kappa * pol_lag * pol_lag - c_pol;

    let mut rows = Vec::new();
    for step in 0..=36_u32 {
        let time = f64::from(step);
        // Reset the code at t = 24 (after crossing the corrupt-empire break threshold).
        let rule_age = if step < 24 { time } else { time - 24.0 };
        let drift = v * rule_age;
        let welfare_gap = kappa * drift * drift;
        let strict_welfare = w0 - welfare_gap;
        let corruption_share = welfare_gap / (welfare_gap + c_inf);
        let grease_loss = (welfare_gap * c_inf) / (welfare_gap + c_inf);
        let grease_welfare = w0 - grease_loss;
        let regime = if strict_welfare >= break_welfare {
            "young_rule"
        } else if grease_welfare >= break_welfare {
            "grease_empire"
        } else {
            "break_crossover"
        };
        rows.push(LifecycleSweepRow {
            time,
            rule_age,
            drift,
            welfare_gap,
            strict_welfare,
            grease_welfare,
            break_welfare,
            politics_welfare,
            corruption_share,
            regime,
        });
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
    fn three_stage_rule_lifecycle_grease_crossover_and_politics() {
        let base = |age: Rational| LifecycleInput {
            baseline_welfare: q(10, 1),
            sensitivity: q(1, 1),
            drift_rate: q(1, 2),
            rule_age: age,
            informal_cost: q(12, 1),
            break_cost: q(6, 1),
            politics_rate: q(1, 1),
            politics_cost: q(1, 1),
        };

        // 1. Introduction (age 0): optimal rule, zero corruption.
        let intro = evaluate(base(Rational::ZERO));
        assert!(intro.is_ok());
        if let Ok(o) = intro {
            assert_eq!(o.regime, LifecycleRegime::YoungRule);
            assert_eq!(o.strict_welfare, q(10, 1));
            assert_eq!(o.corruption_share, Rational::ZERO);
            assert!(!o.corruption_raises_welfare);
        }

        // 2. Middle grease empire (age 6 => drift = 3, gap = 9 > cBreak = 6,
        //    greaseLoss = 9*12/21 = 36/7 < 6 => strict < break < grease!).
        let mid = evaluate(base(q(6, 1)));
        assert!(mid.is_ok());
        if let Ok(o) = mid {
            assert_eq!(o.regime, LifecycleRegime::GreaseEmpire);
            assert!(o.corruption_raises_welfare);
            assert!(!o.breaking_beats_grease);
            assert!(o.strict_welfare < o.break_welfare);
            assert!(o.break_welfare < o.grease_welfare);
            assert!(o.politics_dominates_both);
        }

        // 3. Degenerate rule crossover (age 8 => drift = 4, gap = 16 > cInf*cBreak/(cInf-cBreak) = 12):
        //    even optimal corruption falls below breaking/resetting the rule!
        let late = evaluate(base(q(8, 1)));
        assert!(late.is_ok());
        if let Ok(o) = late {
            assert_eq!(o.regime, LifecycleRegime::BreakCrossover);
            assert!(o.breaking_beats_grease);
            assert!(o.grease_welfare < o.break_welfare);
            assert!(o.politics_dominates_both);
        }
    }

    #[test]
    fn dimensionless_age_scaling_and_reset_drop() {
        let fast_young = evaluate(LifecycleInput {
            baseline_welfare: q(10, 1),
            sensitivity: q(1, 1),
            drift_rate: q(1, 1),
            rule_age: q(3, 1),
            informal_cost: q(12, 1),
            break_cost: q(6, 1),
            politics_rate: q(2, 1),
            politics_cost: q(1, 1),
        });
        let slow_old = evaluate(LifecycleInput {
            baseline_welfare: q(10, 1),
            sensitivity: q(1, 1),
            drift_rate: q(1, 2),
            rule_age: q(6, 1),
            informal_cost: q(12, 1),
            break_cost: q(6, 1),
            politics_rate: q(1, 1),
            politics_cost: q(1, 1),
        });
        assert!(fast_young.is_ok() && slow_old.is_ok());
        if let (Ok(a), Ok(b)) = (fast_young, slow_old) {
            assert_eq!(a.drift, b.drift);
            assert_eq!(a.corruption_share, b.corruption_share);
        }

        let rows = sweep();
        assert_eq!(rows.len(), 37);
        assert!(rows[23].corruption_share > 0.65);
        assert_eq!(rows[24].corruption_share, 0.0);
    }
}
