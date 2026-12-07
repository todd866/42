//! Module 9: Debt as a code layer — stranger credit equilibrium, scalar distortion,
//! interior enforcement optimum, periodic jubilee cadence, and necessary-evil caste
//! scapegoating.
//!
//! Mirrors `Unification.Anthro.PoliticalEconomy.DebtCodeLayer`.
//! Debt cuts a many-dimensional obligation to one transferable scalar number.

use crate::{Error, Rational, Result};
use serde::{Deserialize, Serialize};

/// Input for exact Module 9 evaluation.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct DebtInput {
    /// Loan principal `P > 0`.
    pub principal: Rational,
    /// Contractual repayment `R > 0`.
    pub repayment: Rational,
    /// Gross borrower project value `V`.
    pub project_value: Rational,
    /// Scalar enforcement reliability `e in [0, 1]`.
    pub enforce_rel: Rational,
    /// Default penalty `F >= 0`.
    pub default_penalty: Rational,
    /// Contract / enforcement overhead `cE >= 0`.
    pub contract_cost: Rational,
    /// Stranger encounter fraction `q in [0, 1]`.
    pub stranger_share: Rational,
    /// Local relational trade surplus `uLocal`.
    pub local_surplus: Rational,
    /// Gross stranger trade surplus `uStranger`.
    pub stranger_surplus: Rational,
    /// Enforcement strength `s >= 0`.
    pub enforcement_strength: Rational,
    /// Stranger verification ceiling `M > c_distort`.
    pub trade_ceiling: Rational,
    /// Marginal relational distortion cost `c_distort > 0`.
    pub distortion_cost: Rational,
    /// Per-period baseline credit gain `g`.
    pub period_gain: Rational,
    /// Distortion severity `kappa > 0`.
    pub distortion_severity: Rational,
    /// Per-period arrearage drift `delta > 0`.
    pub overhang_drift: Rational,
    /// Clean-slate reset disruption cost `cReset > 0`.
    pub reset_cost: Rational,
    /// Jubilee cycle cadence `T > 0`.
    pub jubilee_cadence: Rational,
    /// Long-run horizon `H > 0` for comparison against never resetting.
    pub horizon: Rational,
    /// Necessary-evil caste stigma `stigma > 0`.
    pub caste_stigma: Rational,
    /// Necessary-evil caste office/monopoly rent `rent >= 0`.
    pub caste_rent: Rational,
    /// Mainstream baseline civic payoff `u0`.
    pub mainstream_payoff: Rational,
    /// Debt stress `sigma >= 0` in the linked `Scapegoat` environment.
    pub debt_stress: Rational,
    /// Caste badge visibility `vis_caste in [0, 1]`.
    pub caste_visibility: Rational,
    /// Caste protection `prot_caste in [0, 1]`.
    pub caste_protection: Rational,
    /// Caste believer attribution `bAttr_caste in [0, 1]`.
    pub caste_attribution: Rational,
    /// Sovereign visibility `vis_sov in [0, 1]`.
    pub sovereign_visibility: Rational,
    /// Sovereign protection `prot_sov in [0, 1]`.
    pub sovereign_protection: Rational,
    /// Sovereign believer attribution `bAttr_sov in [0, 1]`.
    pub sovereign_attribution: Rational,
    /// Scapegoat protection cost multiplier `kappa_prot >= 0`.
    pub scapegoat_prot_cost: Rational,
    /// Scapegoat action cost `cAct >= 0`.
    pub scapegoat_action_cost: Rational,
}

/// Exact output for Module 9 (`f64` for square-root optima, exact `Rational` elsewhere).
#[derive(Debug, Clone, Copy, PartialEq, Serialize, Deserialize)]
pub struct DebtOutput {
    /// Lender net payoff `R - P - cE`.
    pub lender_payoff: Rational,
    /// Borrower repayment payoff `V - R`.
    pub borrower_repay_payoff: Rational,
    /// Borrower default payoff `V - e * (R + F)`.
    pub borrower_default_payoff: Rational,
    /// Minimum enforcement reliability `R / (R + F)`.
    pub repayment_threshold: Rational,
    /// Whether stranger lending and repayment form a strict equilibrium.
    pub stranger_credit_equilibrium: bool,
    /// Surplus under relational obligations only `(1 - q) * uLocal`.
    pub relational_surplus: Rational,
    /// Surplus under quantified debt `(1 - q) * uLocal + q * (uStranger - cE)`.
    pub quantified_surplus: Rational,
    /// Exact surplus gain `q * (uStranger - cE)`.
    pub stranger_gain: Rational,
    /// Exact debt enforcement welfare `M * s / (1 + s) - c * s`.
    pub enforcement_welfare: Rational,
    /// Unique interior optimal enforcement strength `sqrt(M / c) - 1`.
    pub optimal_debt_enforcement: f64,
    /// Average per-period welfare under periodic jubilee cadence `T`.
    pub jubilee_avg_welfare: Rational,
    /// Average per-period welfare over horizon `H` with no reset.
    pub no_reset_avg_welfare: Rational,
    /// Unique continuous optimal jubilee cadence `sqrt(2 * cReset / (kappa * delta))`.
    pub optimal_jubilee_cadence: f64,
    /// Whether periodic jubilee strictly beats never resetting over horizon `H`.
    pub jubilee_beats_no_reset: bool,
    /// Caste holder net payoff `u0 + rent - stigma`.
    pub caste_holder_payoff: Rational,
    /// Uncompensated mainstream performer payoff `u0 - stigma`.
    pub uncompensated_payoff: Rational,
    /// Whether the necessary-evil caste equilibrium holds (`stigma > 0` and `rent > stigma`).
    pub caste_equilibrium: bool,
    /// Linked Module 4 scapegoat payoff against the marked caste (with mobilization `alpha = 1`).
    pub caste_scapegoat_payoff: Rational,
    /// Linked Module 4 scapegoat payoff against the opaque sovereign beneficiary.
    pub sovereign_scapegoat_payoff: Rational,
    /// Whether `Scapegoat` strictly selects the visible caste over the opaque sovereign.
    pub caste_selected_over_sovereign: bool,
}

/// Evaluate all exact Module 9 quantities.
pub fn evaluate(i: DebtInput) -> Result<DebtOutput> {
    if i.principal <= Rational::ZERO
        || i.repayment <= Rational::ZERO
        || !i.enforce_rel.is_unit()
        || i.default_penalty < Rational::ZERO
        || i.contract_cost < Rational::ZERO
        || !i.stranger_share.is_unit()
        || i.enforcement_strength < Rational::ZERO
        || i.distortion_cost <= Rational::ZERO
        || i.trade_ceiling <= i.distortion_cost
        || i.distortion_severity <= Rational::ZERO
        || i.overhang_drift <= Rational::ZERO
        || i.reset_cost <= Rational::ZERO
        || i.jubilee_cadence <= Rational::ZERO
        || i.horizon <= Rational::ZERO
        || i.caste_stigma <= Rational::ZERO
        || i.caste_rent < Rational::ZERO
        || i.debt_stress < Rational::ZERO
        || !i.caste_visibility.is_unit()
        || !i.caste_protection.is_unit()
        || !i.caste_attribution.is_unit()
        || !i.sovereign_visibility.is_unit()
        || !i.sovereign_protection.is_unit()
        || !i.sovereign_attribution.is_unit()
        || i.scapegoat_prot_cost < Rational::ZERO
        || i.scapegoat_action_cost < Rational::ZERO
    {
        return Err(Error::InvalidDomain("invalid debt code layer parameters"));
    }

    let lender_payoff = i
        .repayment
        .checked_sub(i.principal)?
        .checked_sub(i.contract_cost)?;
    let borrower_repay_payoff = i.project_value.checked_sub(i.repayment)?;
    let rf = i.repayment.checked_add(i.default_penalty)?;
    let borrower_default_payoff = i.project_value.checked_sub(i.enforce_rel.checked_mul(rf)?)?;
    let repayment_threshold = i.repayment.checked_div(rf)?;
    let stranger_credit_equilibrium =
        lender_payoff > Rational::ZERO && borrower_default_payoff < borrower_repay_payoff;

    let one_minus_q = Rational::ONE.checked_sub(i.stranger_share)?;
    let relational_surplus = one_minus_q.checked_mul(i.local_surplus)?;
    let net_stranger = i.stranger_surplus.checked_sub(i.contract_cost)?;
    let stranger_gain = i.stranger_share.checked_mul(net_stranger)?;
    let quantified_surplus = relational_surplus.checked_add(stranger_gain)?;

    let one_plus_s = Rational::ONE.checked_add(i.enforcement_strength)?;
    let enf_gross = i
        .trade_ceiling
        .checked_mul(i.enforcement_strength)?
        .checked_div(one_plus_s)?;
    let enf_cost = i.distortion_cost.checked_mul(i.enforcement_strength)?;
    let enforcement_welfare = enf_gross.checked_sub(enf_cost)?;
    let optimal_debt_enforcement =
        (i.trade_ceiling.to_f64() / i.distortion_cost.to_f64()).sqrt() - 1.0;

    let two = Rational::integer(2);
    let half_kd = i
        .distortion_severity
        .checked_mul(i.overhang_drift)?
        .checked_div(two)?;
    let t_minus_1 = i.jubilee_cadence.checked_sub(Rational::ONE)?;
    let jubilee_avg_welfare = i
        .period_gain
        .checked_sub(half_kd.checked_mul(t_minus_1)?)?
        .checked_sub(i.reset_cost.checked_div(i.jubilee_cadence)?)?;
    let h_minus_1 = i.horizon.checked_sub(Rational::ONE)?;
    let no_reset_avg_welfare = i.period_gain.checked_sub(half_kd.checked_mul(h_minus_1)?)?;
    let optimal_jubilee_cadence = (2.0 * i.reset_cost.to_f64()
        / (i.distortion_severity.to_f64() * i.overhang_drift.to_f64()))
    .sqrt();
    let jubilee_beats_no_reset = no_reset_avg_welfare < jubilee_avg_welfare;

    let caste_holder_payoff = i
        .mainstream_payoff
        .checked_add(i.caste_rent)?
        .checked_sub(i.caste_stigma)?;
    let uncompensated_payoff = i.mainstream_payoff.checked_sub(i.caste_stigma)?;
    let caste_equilibrium = i.caste_stigma > Rational::ZERO && i.caste_rent > i.caste_stigma;

    let caste_scapegoat_payoff = i
        .debt_stress
        .checked_mul(i.caste_visibility)?
        .checked_mul(i.caste_attribution)?
        .checked_sub(i.scapegoat_prot_cost.checked_mul(i.caste_protection)?)?
        .checked_sub(i.scapegoat_action_cost)?;
    let sovereign_scapegoat_payoff = i
        .debt_stress
        .checked_mul(i.sovereign_visibility)?
        .checked_mul(i.sovereign_attribution)?
        .checked_sub(i.scapegoat_prot_cost.checked_mul(i.sovereign_protection)?)?
        .checked_sub(i.scapegoat_action_cost)?;
    let caste_selected_over_sovereign = sovereign_scapegoat_payoff < caste_scapegoat_payoff;

    Ok(DebtOutput {
        lender_payoff,
        borrower_repay_payoff,
        borrower_default_payoff,
        repayment_threshold,
        stranger_credit_equilibrium,
        relational_surplus,
        quantified_surplus,
        stranger_gain,
        enforcement_welfare,
        optimal_debt_enforcement,
        jubilee_avg_welfare,
        no_reset_avg_welfare,
        optimal_jubilee_cadence,
        jubilee_beats_no_reset,
        caste_holder_payoff,
        uncompensated_payoff,
        caste_equilibrium,
        caste_scapegoat_payoff,
        sovereign_scapegoat_payoff,
        caste_selected_over_sovereign,
    })
}

/// One row of the Module 9 debt enforcement and jubilee cadence sweep.
#[derive(Debug, Clone, Copy, Serialize)]
pub struct DebtSweepRow {
    /// Jubilee reset cadence `T` (periods).
    pub cadence: f64,
    /// Optimal continuous jubilee cadence `T*`.
    pub optimal_cadence: f64,
    /// Periodic jubilee average per-period welfare.
    pub jubilee_avg_welfare: f64,
    /// Unreset average per-period welfare over horizon `H = 40`.
    pub no_reset_avg_welfare: f64,
    /// Debt enforcement strength `s` along the paired enforcement sweep.
    pub enforcement_strength: f64,
    /// Optimal enforcement strength `s*`.
    pub optimal_enforcement: f64,
    /// Debt enforcement net welfare `M*s/(1+s) - c*s`.
    pub enforcement_welfare: f64,
    /// Whether periodic jubilee beats never resetting at `H = 40`.
    pub jubilee_beats_no_reset: bool,
}

/// Sweep jubilee cadence `T = 1..=30` (with `g = 8, kappa = 1, delta = 0.5, cReset = 18, H = 40`)
/// paired with debt enforcement strength `s = 0.0..=7.25` (`M = 9, c = 1`).
pub fn sweep() -> Vec<DebtSweepRow> {
    let g = 8.0_f64;
    let kappa = 1.0_f64;
    let delta = 0.5_f64;
    let c_reset = 18.0_f64;
    let horizon = 40.0_f64;
    let t_star = (2.0 * c_reset / (kappa * delta)).sqrt();
    let no_reset = g - 0.5 * kappa * delta * (horizon - 1.0);

    let m = 9.0_f64;
    let c = 1.0_f64;
    let s_star = (m / c).sqrt() - 1.0;

    let mut rows = Vec::with_capacity(30);
    for idx in 1..=30_u32 {
        let cadence = f64::from(idx);
        let jubilee_avg = g - 0.5 * kappa * delta * (cadence - 1.0) - c_reset / cadence;
        let enf_s = f64::from(idx - 1) * 0.25;
        let enf_w = m * enf_s / (1.0 + enf_s) - c * enf_s;
        rows.push(DebtSweepRow {
            cadence,
            optimal_cadence: t_star,
            jubilee_avg_welfare: jubilee_avg,
            no_reset_avg_welfare: no_reset,
            enforcement_strength: enf_s,
            optimal_enforcement: s_star,
            enforcement_welfare: enf_w,
            jubilee_beats_no_reset: no_reset < jubilee_avg,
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
    fn jubilee_optimum_and_necessary_evil_caste_selection() {
        let input = DebtInput {
            principal: q(10, 1),
            repayment: q(12, 1),
            project_value: q(20, 1),
            enforce_rel: q(4, 5),
            default_penalty: q(8, 1),
            contract_cost: q(1, 1),
            stranger_share: q(1, 2),
            local_surplus: q(6, 1),
            stranger_surplus: q(10, 1),
            enforcement_strength: q(2, 1),
            trade_ceiling: q(9, 1),
            distortion_cost: q(1, 1),
            period_gain: q(8, 1),
            distortion_severity: q(1, 1),
            overhang_drift: q(1, 2),
            reset_cost: q(18, 1),
            jubilee_cadence: q(6, 1),
            horizon: q(40, 1),
            caste_stigma: q(3, 1),
            caste_rent: q(5, 1),
            mainstream_payoff: q(4, 1),
            debt_stress: q(4, 1),
            caste_visibility: q(4, 5),
            caste_protection: q(1, 5),
            caste_attribution: q(3, 4),
            sovereign_visibility: q(1, 10),
            sovereign_protection: q(9, 10),
            sovereign_attribution: q(1, 4),
            scapegoat_prot_cost: q(2, 1),
            scapegoat_action_cost: q(1, 2),
        };
        let out = evaluate(input);
        assert!(out.is_ok());
        if let Ok(o) = out {
            assert!(o.stranger_credit_equilibrium);
            assert_eq!(o.stranger_gain, q(9, 2));
            assert_eq!(o.enforcement_welfare, q(4, 1));
            assert!((o.optimal_debt_enforcement - 2.0).abs() < 1e-12);
            assert!((o.optimal_jubilee_cadence - 8.48528137423857).abs() < 1e-12);
            assert!(o.jubilee_beats_no_reset);
            assert!(o.caste_equilibrium);
            assert!(o.caste_selected_over_sovereign);
            assert_eq!(o.caste_scapegoat_payoff, q(3, 2));
            assert_eq!(o.sovereign_scapegoat_payoff, q(-11, 5));
        }
    }
}
