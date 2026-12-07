//! Module 4: Scapegoat under debt stress — Thomas theorem decoupling and target selection.
//!
//! Mirrors `Unification.Anthro.PoliticalEconomy.Scapegoat`.
//! Worked historical cases (England 1290, Weimar) are explicitly tagged `ClaimStatus::Conjecture`.

use crate::{ClaimStatus, Error, Rational, Result};
use serde::{Deserialize, Serialize};

/// Structural profile of a candidate target cell (no identity-group primitives).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct TargetProfile {
    /// Badge visibility `vis in [0, 1]`.
    pub visibility: Rational,
    /// Protection / retaliation cost `prot in [0, 1]`.
    pub protection: Rational,
    /// Believers' attribution belief `bAttr in [0, 1]`.
    pub believed_attribution: Rational,
    /// Actual share of the state debt ledger `actualLedgerShare in [0, 1]`.
    pub actual_ledger_share: Rational,
}

/// Debt-stress environment for individual scapegoating decisions.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct DebtEnv {
    /// State-level debt stress `sigma >= 0`.
    pub debt_stress: Rational,
    /// Mobilization sensitivity `alpha > 0`.
    pub mobilization: Rational,
    /// Protection cost multiplier `kappa >= 0`.
    pub protection_cost: Rational,
    /// Baseline action cost `cAct >= 0`.
    pub action_cost: Rational,
    /// Target harm when triggered `h > 0`.
    pub target_harm: Rational,
}

/// Input comparing a candidate visible target against an actual creditor ledger.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ScapegoatInput {
    /// Debt environment.
    pub env: DebtEnv,
    /// Actual creditor ledger profile.
    pub actual_creditor: TargetProfile,
    /// Visible local target profile.
    pub visible_target: TargetProfile,
}

/// Exact output for Module 4.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct ScapegoatOutput {
    /// Attacker payoff for targeting the actual creditor ledger.
    pub creditor_payoff: Rational,
    /// Attacker payoff for targeting the visible cell.
    pub visible_payoff: Rational,
    /// Debt-stress threshold for the visible cell (`None` if denominator is zero).
    pub visible_threshold: Option<Rational>,
    /// Whether scapegoating of the visible cell triggers (`visible_payoff > 0`).
    pub visible_triggered: bool,
    /// Realized harm on the visible cell.
    pub visible_harm: Rational,
    /// Actual debt relief achieved by targeting the visible cell.
    pub visible_debt_relief: Rational,
    /// Whether violence selects the visible embodiment over the actual ledger.
    pub selects_visible_over_ledger: bool,
}

/// Compute exact attacker payoff `alpha * sigma * vis * bAttr - kappa * prot - cAct`.
pub fn scapegoat_payoff(env: DebtEnv, t: TargetProfile) -> Result<Rational> {
    let gain = env
        .mobilization
        .checked_mul(env.debt_stress)?
        .checked_mul(t.visibility)?
        .checked_mul(t.believed_attribution)?;
    let prot = env.protection_cost.checked_mul(t.protection)?;
    gain.checked_sub(prot)?.checked_sub(env.action_cost)
}

/// Evaluate scapegoating payoffs, threshold, Thomas-theorem harm, and ledger relief.
pub fn evaluate(input: ScapegoatInput) -> Result<ScapegoatOutput> {
    let e = input.env;
    if e.debt_stress < Rational::ZERO
        || e.mobilization <= Rational::ZERO
        || e.protection_cost < Rational::ZERO
        || e.action_cost < Rational::ZERO
        || e.target_harm <= Rational::ZERO
    {
        return Err(Error::InvalidDomain("invalid debt environment parameters"));
    }
    for t in [input.actual_creditor, input.visible_target] {
        if !t.visibility.is_unit()
            || !t.protection.is_unit()
            || !t.believed_attribution.is_unit()
            || !t.actual_ledger_share.is_unit()
        {
            return Err(Error::InvalidDomain(
                "target profile probabilities must lie in [0, 1]",
            ));
        }
    }

    let creditor_payoff = scapegoat_payoff(e, input.actual_creditor)?;
    let visible_payoff = scapegoat_payoff(e, input.visible_target)?;
    let den = e
        .mobilization
        .checked_mul(input.visible_target.visibility)?
        .checked_mul(input.visible_target.believed_attribution)?;
    let visible_threshold = if den > Rational::ZERO {
        let num = e
            .protection_cost
            .checked_mul(input.visible_target.protection)?
            .checked_add(e.action_cost)?;
        Some(num.checked_div(den)?)
    } else {
        None
    };

    let visible_triggered = visible_payoff > Rational::ZERO;
    let visible_harm = if visible_triggered {
        e.target_harm
    } else {
        Rational::ZERO
    };
    let visible_debt_relief = if visible_triggered {
        input
            .visible_target
            .actual_ledger_share
            .checked_mul(e.debt_stress)?
    } else {
        Rational::ZERO
    };

    Ok(ScapegoatOutput {
        creditor_payoff,
        visible_payoff,
        visible_threshold,
        visible_triggered,
        visible_harm,
        visible_debt_relief,
        selects_visible_over_ledger: visible_payoff > creditor_payoff,
    })
}

/// Worked historical parameterisation (always `ClaimStatus::Conjecture`).
#[derive(Debug, Clone, Copy, Serialize)]
pub struct WorkedCase {
    /// Short identifier.
    pub label: &'static str,
    /// Epistemic status (`Conjecture`).
    pub status: ClaimStatus,
    /// Model input.
    pub input: ScapegoatInput,
}

/// CONJECTURE: England 1290 expulsion parameterisation (matches `Scapegoat.england1290Conjecture`).
pub fn england_1290_conjecture() -> Result<WorkedCase> {
    Ok(WorkedCase {
        label: "England 1290 (CONJECTURE)",
        status: ClaimStatus::Conjecture,
        input: ScapegoatInput {
            env: DebtEnv {
                debt_stress: Rational::integer(4),
                mobilization: Rational::ONE,
                protection_cost: Rational::integer(2),
                action_cost: Rational::new(1, 2)?,
                target_harm: Rational::integer(10),
            },
            actual_creditor: TargetProfile {
                visibility: Rational::new(1, 10)?,
                protection: Rational::new(9, 10)?,
                believed_attribution: Rational::new(1, 5)?,
                actual_ledger_share: Rational::new(9, 10)?,
            },
            visible_target: TargetProfile {
                visibility: Rational::new(9, 10)?,
                protection: Rational::new(1, 10)?,
                believed_attribution: Rational::new(4, 5)?,
                actual_ledger_share: Rational::new(1, 10)?,
            },
        },
    })
}

/// CONJECTURE: Weimar Dawes/Young parameterisation (matches `Scapegoat.weimarConjecture`).
pub fn weimar_conjecture() -> Result<WorkedCase> {
    Ok(WorkedCase {
        label: "Weimar Dawes/Young (CONJECTURE)",
        status: ClaimStatus::Conjecture,
        input: ScapegoatInput {
            env: DebtEnv {
                debt_stress: Rational::integer(5),
                mobilization: Rational::ONE,
                protection_cost: Rational::integer(2),
                action_cost: Rational::new(1, 2)?,
                target_harm: Rational::integer(10),
            },
            actual_creditor: TargetProfile {
                visibility: Rational::new(1, 20)?,
                protection: Rational::ONE,
                believed_attribution: Rational::new(1, 10)?,
                actual_ledger_share: Rational::ONE,
            },
            visible_target: TargetProfile {
                visibility: Rational::new(4, 5)?,
                protection: Rational::new(1, 5)?,
                believed_attribution: Rational::new(4, 5)?,
                actual_ledger_share: Rational::ZERO,
            },
        },
    })
}

/// One row of the scapegoat sweep across debt stress `sigma` and badge visibility `vis`.
#[derive(Debug, Clone, Copy, Serialize)]
pub struct ScapegoatSweepRow {
    /// Debt stress `sigma`.
    pub debt_stress: f64,
    /// Badge visibility `vis` of the misattributed cell (`actual_ledger_share = 0`).
    pub badge_visibility: f64,
    /// Attacker payoff on the visible cell.
    pub visible_payoff: f64,
    /// Attacker payoff on the opaque actual creditor ledger (`actual_ledger_share = 1`).
    pub ledger_payoff: f64,
    /// Debt-stress threshold for the visible cell.
    pub stress_threshold: f64,
    /// Whether scapegoating triggers on the visible cell.
    pub triggered: bool,
    /// Realized harm on the visible cell.
    pub realized_harm: f64,
    /// Actual ledger debt relief (0 under misattribution).
    pub actual_debt_relief: f64,
}

/// Sweep debt stress `0..=6` and badge visibility `0.2..=1.0`.
pub fn sweep() -> Vec<ScapegoatSweepRow> {
    let alpha = 1.0;
    let kappa = 2.0;
    let c_act = 0.5;
    let prot_vis = 0.2;
    let b_attr = 0.8;
    let harm = 10.0;

    let vis_ledger = 0.05;
    let prot_ledger = 1.0;
    let b_ledger = 0.1;

    let mut rows = Vec::new();
    for v_step in [0.2, 0.4, 0.6, 0.8, 1.0] {
        let thresh = (kappa * prot_vis + c_act) / (alpha * v_step * b_attr);
        for s_idx in 0..=12 {
            let sigma = f64::from(s_idx) * 0.5;
            let p_vis = alpha * sigma * v_step * b_attr - kappa * prot_vis - c_act;
            let p_led = alpha * sigma * vis_ledger * b_ledger - kappa * prot_ledger - c_act;
            let triggered = p_vis > 0.0;
            rows.push(ScapegoatSweepRow {
                debt_stress: sigma,
                badge_visibility: v_step,
                visible_payoff: p_vis,
                ledger_payoff: p_led,
                stress_threshold: thresh,
                triggered,
                realized_harm: if triggered { harm } else { 0.0 },
                actual_debt_relief: 0.0,
            });
        }
    }
    rows
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn worked_conjectures_match_lean_theorems() {
        let eng = england_1290_conjecture();
        let wei = weimar_conjecture();
        assert!(eng.is_ok() && wei.is_ok());
        if let (Ok(e), Ok(w)) = (eng, wei) {
            assert_eq!(e.status, ClaimStatus::Conjecture);
            assert_eq!(w.status, ClaimStatus::Conjecture);
            let er = evaluate(e.input);
            let wr = evaluate(w.input);
            assert!(er.is_ok() && wr.is_ok());
            if let (Ok(eo), Ok(wo)) = (er, wr) {
                assert!(eo.visible_triggered && eo.selects_visible_over_ledger);
                assert!(wo.visible_triggered && wo.selects_visible_over_ledger);
                assert_eq!(wo.visible_debt_relief, Rational::ZERO);
                assert!(wo.visible_harm > Rational::ZERO);
            }
        }
    }
}
