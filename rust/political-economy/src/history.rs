//! Module 10: History as a stack of code layers — reflexive stack depth vs population
//! size, virtual-credit vs bullion regime conditions, and Graeber five-era tests
//! (reporting fits and misfits, all tagged CONJECTURE).
//!
//! Mirrors `Unification.Anthro.PoliticalEconomy.HistoryStack`.

use crate::{Error, Rational, Result};
use serde::{Deserialize, Serialize};

/// Equilibrium monetary regime predicted by the game.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum MonetaryRegime {
    /// Virtual credit / local ledger settlement.
    VirtualCredit,
    /// Bullion / metallic coin settlement.
    Bullion,
}

/// Input for exact Module 10 evaluation.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct HistoryInput {
    /// Local observability of transaction histories `obs in [0, 1]`.
    pub local_obs: Rational,
    /// Legitimacy of local enforcement tiers `L in [0, 1]`.
    pub local_leg: Rational,
    /// Fraction of dealings among strangers `q in [0, 1]`.
    pub stranger_share: Rational,
    /// Mobile predatory / military violence `v in [0, 1]`.
    pub mobile_violence: Rational,
    /// State coin demand for paying mobile armies `a >= 0`.
    pub army_coin_demand: Rational,
    /// Minting / transport / hoarding cost of bullion `cB > 0`.
    pub bullion_cost: Rational,
    /// Transaction stake at risk `S > 0`.
    pub stake: Rational,
    /// Number of stacked performative code layers `k in 0..=4`.
    pub stack_depth: u32,
    /// Institutional clearing coverage provided by stacked state-credit/central-bank layers `[0, 1]`.
    pub inst_coverage: Rational,
    /// Accumulated debt overhang `D >= 0` at a crisis transition.
    pub overhang: Rational,
}

/// Exact output for Module 10.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct HistoryOutput {
    /// Number of self-fulfilling reflexive equilibrium branches `2^k`.
    pub reflexive_branches: u64,
    /// Whether the stack is a non-reflexive camera (`k == 0`).
    pub is_camera: bool,
    /// Base local credit reliability `obs * L * (1 - q) * (1 - v)`.
    pub local_credit_reliability: Rational,
    /// Base virtual-credit expected loss `(1 - pLocal) * S`.
    pub loss_credit: Rational,
    /// Net bullion settlement cost `cB - a`.
    pub loss_bullion: Rational,
    /// Net virtual-credit advantage `loss_bullion - loss_credit`.
    pub credit_advantage: Rational,
    /// Regime predicted by the base agrarian model.
    pub base_regime: MonetaryRegime,
    /// Extended reliability with institutional clearing `pLocal + inst * (1 - pLocal)`.
    pub stacked_credit_reliability: Rational,
    /// Virtual-credit loss with institutional stack layer.
    pub loss_credit_stacked: Rational,
    /// Regime predicted with the institutional stack layer active.
    pub stacked_regime: MonetaryRegime,
    /// Whether cancelling overhang `D` restores credit viability (`lossCredit + D >= lossBullion > lossCredit`).
    pub cancellation_restores_credit: bool,
}

/// Evaluate exact Module 10 reflexive branching, regime losses, and stack-layer adjustment.
pub fn evaluate(i: HistoryInput) -> Result<HistoryOutput> {
    if !i.local_obs.is_unit()
        || !i.local_leg.is_unit()
        || !i.stranger_share.is_unit()
        || !i.mobile_violence.is_unit()
        || i.army_coin_demand < Rational::ZERO
        || i.bullion_cost <= Rational::ZERO
        || i.stake <= Rational::ZERO
        || i.stack_depth > 20
        || !i.inst_coverage.is_unit()
        || i.overhang < Rational::ZERO
    {
        return Err(Error::InvalidDomain("invalid history stack parameters"));
    }

    let reflexive_branches = 1_u64
        .checked_shl(i.stack_depth)
        .ok_or(Error::InvalidDomain("stack depth overflow"))?;
    let is_camera = i.stack_depth == 0;

    let one_minus_q = Rational::ONE.checked_sub(i.stranger_share)?;
    let one_minus_v = Rational::ONE.checked_sub(i.mobile_violence)?;
    let local_credit_reliability = i
        .local_obs
        .checked_mul(i.local_leg)?
        .checked_mul(one_minus_q)?
        .checked_mul(one_minus_v)?;
    let one_minus_p = Rational::ONE.checked_sub(local_credit_reliability)?;
    let loss_credit = one_minus_p.checked_mul(i.stake)?;
    let loss_bullion = i.bullion_cost.checked_sub(i.army_coin_demand)?;
    let credit_advantage = loss_bullion.checked_sub(loss_credit)?;
    let base_regime = if loss_credit < loss_bullion {
        MonetaryRegime::VirtualCredit
    } else {
        MonetaryRegime::Bullion
    };

    let stacked_credit_reliability =
        local_credit_reliability.checked_add(i.inst_coverage.checked_mul(one_minus_p)?)?;
    let loss_credit_stacked = Rational::ONE
        .checked_sub(stacked_credit_reliability)?
        .checked_mul(i.stake)?;
    let stacked_regime = if loss_credit_stacked < loss_bullion {
        MonetaryRegime::VirtualCredit
    } else {
        MonetaryRegime::Bullion
    };

    let with_overhang = loss_credit.checked_add(i.overhang)?;
    let cancellation_restores_credit = loss_bullion <= with_overhang && loss_credit < loss_bullion;

    Ok(HistoryOutput {
        reflexive_branches,
        is_camera,
        local_credit_reliability,
        loss_credit,
        loss_bullion,
        credit_advantage,
        base_regime,
        stacked_credit_reliability,
        loss_credit_stacked,
        stacked_regime,
        cancellation_restores_credit,
    })
}

/// One row of the Module 10 credit-vs-bullion regime and stack-depth sweep.
#[derive(Debug, Clone, Copy, Serialize)]
pub struct HistorySweepRow {
    /// Stranger share `q` in `[0, 1]`.
    pub stranger_share: f64,
    /// Mobile violence `v` in `{0.1, 0.4, 0.7}`.
    pub mobile_violence: f64,
    /// Local credit reliability `pLocal`.
    pub local_reliability: f64,
    /// Virtual-credit loss `(1 - pLocal) * S`.
    pub loss_credit: f64,
    /// Net bullion cost `cB - a`.
    pub loss_bullion: f64,
    /// Net credit advantage `loss_bullion - loss_credit`.
    pub credit_advantage: f64,
    /// Predicted regime (`"virtual_credit"` or `"bullion"`).
    pub regime: &'static str,
    /// Stack depth `k` mapped cyclically across `0..=4` for reflexive-branch comparison.
    pub stack_depth: u32,
    /// Reflexive equilibrium branches `2^k`.
    pub reflexive_branches: u64,
}

/// Sweep stranger share `q` across mobile-violence levels `v in {0.1, 0.4, 0.7}` with
/// `obs = 0.85, L = 0.85, cB = 6.0, a = 1.0, S = 10.0`.
pub fn sweep() -> Vec<HistorySweepRow> {
    let obs = 0.85_f64;
    let leg = 0.85_f64;
    let c_bull = 6.0_f64;
    let army = 1.0_f64;
    let stake = 10.0_f64;
    let loss_bullion = c_bull - army;

    let mut rows = Vec::new();
    for (v_idx, &v) in [0.1_f64, 0.4, 0.7].iter().enumerate() {
        for q_idx in 0..=10_u32 {
            let q = f64::from(q_idx) * 0.1;
            let p_local = obs * leg * (1.0 - q) * (1.0 - v);
            let loss_credit = (1.0 - p_local) * stake;
            let adv = loss_bullion - loss_credit;
            let depth = ((v_idx as u32) + q_idx) % 5;
            rows.push(HistorySweepRow {
                stranger_share: q,
                mobile_violence: v,
                local_reliability: p_local,
                loss_credit,
                loss_bullion,
                credit_advantage: adv,
                regime: if loss_credit < loss_bullion {
                    "virtual_credit"
                } else {
                    "bullion"
                },
                stack_depth: depth,
                reflexive_branches: 1_u64 << depth,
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
    fn graeber_five_eras_fits_and_post1971_misfit() {
        // Era 1: Agrarian empires -> VirtualCredit (fit)
        let e1 = evaluate(HistoryInput {
            local_obs: q(9, 10),
            local_leg: q(9, 10),
            stranger_share: q(1, 10),
            mobile_violence: q(1, 10),
            army_coin_demand: q(1, 2),
            bullion_cost: q(6, 1),
            stake: q(10, 1),
            stack_depth: 0,
            inst_coverage: Rational::ZERO,
            overhang: q(2, 1),
        });
        assert!(e1.is_ok());
        if let Ok(o) = e1 {
            assert!(o.is_camera);
            assert_eq!(o.reflexive_branches, 1);
            assert_eq!(o.base_regime, MonetaryRegime::VirtualCredit);
        }

        // Era 5: Post-1971 -> base model predicts Bullion (explicit misfit), stack flips to VirtualCredit
        let e5 = evaluate(HistoryInput {
            local_obs: q(3, 10),
            local_leg: q(3, 5),
            stranger_share: q(9, 10),
            mobile_violence: q(1, 5),
            army_coin_demand: q(1, 1),
            bullion_cost: q(6, 1),
            stake: q(10, 1),
            stack_depth: 4,
            inst_coverage: q(9, 10),
            overhang: Rational::ZERO,
        });
        assert!(e5.is_ok());
        if let Ok(o) = e5 {
            assert!(!o.is_camera);
            assert_eq!(o.reflexive_branches, 16);
            assert_eq!(o.base_regime, MonetaryRegime::Bullion);
            assert_eq!(o.stacked_regime, MonetaryRegime::VirtualCredit);
        }
    }
}
