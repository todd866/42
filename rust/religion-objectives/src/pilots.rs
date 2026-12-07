//! Module 3 (`ClassicalPilots`): uncontested classical *maqāṣid* / *rukhṣah* pilots
//! (Ramadan fasting exemption, shortened travel prayer) and parallel cross-tradition
//! compressions (Matthew 22:37–40, Augustine *In epistulam Ioannis* 7.8, Talmudic
//! *Eduyot* 1:5 minority preservation, and *Sanhedrin* 21b *taʿamei ha-mitzvot*).

use crate::{Rational, Result};
use serde::{Deserialize, Serialize};

/// Exact input parameters for the Ramadan fasting *rukhṣah* pilot.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RamadanInput {
    /// Fixed weight on *dīn* (ritual observance).
    pub w_din: Rational,
    /// Fixed weight on *nafs* (preservation of life / avoidance of hardship).
    pub w_nafs: Rational,
    /// Timely Ramadan observance bonus over later *qaḍāʾ* makeup.
    pub timely_bonus: Rational,
    /// Hardship/harm of fasting for a healthy resident.
    pub harm_healthy: Rational,
    /// Hardship/harm of fasting when sick.
    pub harm_sick: Rational,
    /// Hardship/harm of fasting when travelling.
    pub harm_travel: Rational,
    /// Baseline harm when deferring and making up later.
    pub harm_defer: Rational,
}

/// Exact output for the Ramadan fasting *rukhṣah* pilot.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct RamadanOutput {
    /// Deferral score advantage for a healthy resident.
    pub adv_healthy: Rational,
    /// Deferral score advantage when sick.
    pub adv_sick: Rational,
    /// Deferral score advantage when travelling.
    pub adv_travel: Rational,
    /// Derived optimal ruling for a healthy resident.
    pub ruling_healthy: String,
    /// Derived optimal ruling when sick.
    pub ruling_sick: String,
    /// Derived optimal ruling when travelling.
    pub ruling_travel: String,
    /// Whether the derivation reproduces all three uncontested classical rulings.
    pub reproduces_classical: bool,
}

/// Evaluate the Ramadan fasting *rukhṣah* pilot with fixed projection weights.
pub fn evaluate_ramadan(input: &RamadanInput) -> Result<RamadanOutput> {
    let timely_margin = input.w_din.checked_mul(input.timely_bonus)?;
    let adv_healthy = input
        .w_nafs
        .checked_mul(input.harm_healthy.checked_sub(input.harm_defer)?)?
        .checked_sub(timely_margin)?;
    let adv_sick = input
        .w_nafs
        .checked_mul(input.harm_sick.checked_sub(input.harm_defer)?)?
        .checked_sub(timely_margin)?;
    let adv_travel = input
        .w_nafs
        .checked_mul(input.harm_travel.checked_sub(input.harm_defer)?)?
        .checked_sub(timely_margin)?;

    let pick = |adv: Rational| -> String {
        if Rational::ZERO < adv {
            "defer_makeup".to_owned()
        } else {
            "fast_now".to_owned()
        }
    };
    let ruling_healthy = pick(adv_healthy);
    let ruling_sick = pick(adv_sick);
    let ruling_travel = pick(adv_travel);
    let reproduces_classical = ruling_healthy == "fast_now"
        && ruling_sick == "defer_makeup"
        && ruling_travel == "defer_makeup";

    Ok(RamadanOutput {
        adv_healthy,
        adv_sick,
        adv_travel,
        ruling_healthy,
        ruling_sick,
        ruling_travel,
        reproduces_classical,
    })
}

/// Exact input parameters for the shortened travel prayer (*qaṣr al-ṣalāh*) pilot.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PrayerInput {
    /// Fixed weight on *dīn*.
    pub w_din: Rational,
    /// Fixed weight on *nafs*.
    pub w_nafs: Rational,
    /// Observance bonus of full four *rakʿāt* over two *rakʿāt*.
    pub fullness_bonus: Rational,
    /// Strain of full prayer when resident.
    pub strain_resident: Rational,
    /// Strain of full prayer when travelling.
    pub strain_travel: Rational,
    /// Strain of shortened two-*rakʿah* prayer.
    pub strain_short: Rational,
}

/// Exact output for the shortened travel prayer (*qaṣr*) pilot.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PrayerOutput {
    /// Shortening advantage when resident.
    pub adv_resident: Rational,
    /// Shortening advantage when travelling.
    pub adv_travel: Rational,
    /// Derived optimal ruling when resident.
    pub ruling_resident: String,
    /// Derived optimal ruling when travelling.
    pub ruling_travel: String,
    /// Whether the derivation reproduces classical resident (4) vs. travel (2) rulings.
    pub reproduces_classical: bool,
}

/// Evaluate the shortened travel prayer (*qaṣr al-ṣalāh*) pilot.
pub fn evaluate_prayer(input: &PrayerInput) -> Result<PrayerOutput> {
    let full_margin = input.w_din.checked_mul(input.fullness_bonus)?;
    let adv_resident = input
        .w_nafs
        .checked_mul(input.strain_resident.checked_sub(input.strain_short)?)?
        .checked_sub(full_margin)?;
    let adv_travel = input
        .w_nafs
        .checked_mul(input.strain_travel.checked_sub(input.strain_short)?)?
        .checked_sub(full_margin)?;

    let pick = |adv: Rational| -> String {
        if Rational::ZERO < adv {
            "shortened_two_rakat".to_owned()
        } else {
            "full_four_rakat".to_owned()
        }
    };
    let ruling_resident = pick(adv_resident);
    let ruling_travel = pick(adv_travel);
    let reproduces_classical =
        ruling_resident == "full_four_rakat" && ruling_travel == "shortened_two_rakat";

    Ok(PrayerOutput {
        adv_resident,
        adv_travel,
        ruling_resident,
        ruling_travel,
        reproduces_classical,
    })
}

/// Exact input parameters for cross-tradition compressions (Augustine 7.8, Talmudic
/// *Eduyot* 1:5 minority preservation, and *Sanhedrin* 21b *taʿamei ha-mitzvot*).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CompressionsInput {
    /// Fixed root weight on `dilectio` (`w_love > 0`).
    pub w_love: Rational,
    /// Benefit of restraint (*taceas/parcas*) in a fragile state.
    pub b_restrain_fragile: Rational,
    /// Benefit of intervention (*clames/emendes*) in a fragile state.
    pub b_intervene_fragile: Rational,
    /// Benefit of restraint in a danger state.
    pub b_restrain_danger: Rational,
    /// Benefit of intervention in a danger state.
    pub b_intervene_danger: Rational,
    /// Score of historical majority ruling under shifted circumstance `c1`.
    pub score_maj: Rational,
    /// Score of preserved minority ruling under shifted circumstance `c1`.
    pub score_min: Rational,
    /// Recall/activation cost of reviving a preserved minority ruling.
    pub recall_cost: Rational,
    /// Compliance cost of keeping a commandment boundary.
    pub compliance_cost: Rational,
    /// Agent-assessed risk on the exposed rationale projection (*taʿam*).
    pub exposed_risk: Rational,
    /// Unprojected protective residual toward the undefined good.
    pub unexposed_risk: Rational,
}

/// Exact output for cross-tradition compressions.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CompressionsOutput {
    /// Derived Augustine act in fragile state.
    pub augustine_fragile: String,
    /// Derived Augustine act in danger state.
    pub augustine_danger: String,
    /// Whether the single root derives opposite acts across the two circumstances.
    pub augustine_reverses: bool,
    /// Score of an archive that discarded the minority opinion.
    pub archive_without_minority: Rational,
    /// Score of an *Eduyot* 1:5 archive preserving the minority opinion.
    pub archive_with_minority: Rational,
    /// Net adaptation gain from minority preservation.
    pub minority_adaptation_gain: Rational,
    /// Payoff of observing the commandment boundary (`-compliance_cost`).
    pub boundary_payoff: Rational,
    /// Perceived gain of unilateral override from the exposed rationale alone.
    pub perceived_override_gain: Rational,
    /// True payoff of unilateral override `-(exposed_risk + unexposed_risk)`.
    pub true_override_payoff: Rational,
    /// True net gain of unilateral override relative to keeping the boundary.
    pub true_override_gain: Rational,
    /// Exact hidden error `perceived_override_gain - true_override_gain == unexposed_risk`.
    pub solomon_hidden_gap: Rational,
    /// Whether the exposed rationale falsely predicts positive gain while true outcome is negative.
    pub solomon_trap_active: bool,
}

/// Evaluate cross-tradition compressions (Augustine 7.8, *Eduyot* 1:5, *Sanhedrin* 21b).
pub fn evaluate_compressions(input: &CompressionsInput) -> Result<CompressionsOutput> {
    let rf = input.w_love.checked_mul(input.b_restrain_fragile)?;
    let if_ = input.w_love.checked_mul(input.b_intervene_fragile)?;
    let rd = input.w_love.checked_mul(input.b_restrain_danger)?;
    let id = input.w_love.checked_mul(input.b_intervene_danger)?;

    let augustine_fragile = if if_ < rf {
        "restrain".to_owned()
    } else {
        "intervene".to_owned()
    };
    let augustine_danger = if rd < id {
        "intervene".to_owned()
    } else {
        "restrain".to_owned()
    };
    let augustine_reverses =
        augustine_fragile == "restrain" && augustine_danger == "intervene";

    let archive_without_minority = input.score_maj;
    let recalled_min = input.score_min.checked_sub(input.recall_cost)?;
    let archive_with_minority = if archive_without_minority < recalled_min {
        recalled_min
    } else {
        archive_without_minority
    };
    let minority_adaptation_gain =
        archive_with_minority.checked_sub(archive_without_minority)?;

    let boundary_payoff = input.compliance_cost.checked_neg()?;
    let perceived_override_gain = input.compliance_cost.checked_sub(input.exposed_risk)?;
    let total_risk = input.exposed_risk.checked_add(input.unexposed_risk)?;
    let true_override_payoff = total_risk.checked_neg()?;
    let true_override_gain = true_override_payoff.checked_sub(boundary_payoff)?;
    let solomon_hidden_gap = perceived_override_gain.checked_sub(true_override_gain)?;
    let solomon_trap_active =
        Rational::ZERO < perceived_override_gain && true_override_gain < Rational::ZERO;

    Ok(CompressionsOutput {
        augustine_fragile,
        augustine_danger,
        augustine_reverses,
        archive_without_minority,
        archive_with_minority,
        minority_adaptation_gain,
        boundary_payoff,
        perceived_override_gain,
        true_override_payoff,
        true_override_gain,
        solomon_hidden_gap,
        solomon_trap_active,
    })
}

/// One row of the Ramadan / *qaṣr* hardship-threshold sweep.
#[derive(Debug, Clone, Copy)]
pub struct RukhsahSweepRow {
    /// Fixed weight ratio `w_nafs / w_din`.
    pub nafs_to_din_ratio: f64,
    /// Excess hardship/strain above baseline `burden - base`.
    pub excess_burden: f64,
    /// Deferral/shortening advantage `w_nafs * excess_burden - w_din * bonus`.
    pub advantage: f64,
    /// Whether the *rukhṣah* exemption is triggered.
    pub rukhsah_triggered: bool,
}

/// Sweep *nafs*-to-*dīn* weight ratios and excess hardship across the *rukhṣah* boundary.
pub fn sweep_rukhsah() -> Vec<RukhsahSweepRow> {
    let mut rows = Vec::new();
    let w_din = 2.0_f64;
    let bonus = 2.0_f64;
    for w_nafs in [1.0, 2.0, 3.0, 5.0] {
        let ratio = w_nafs / w_din;
        for step in 0..=12_u32 {
            let excess_burden = f64::from(step) * 0.5;
            let advantage = w_nafs * excess_burden - w_din * bonus;
            rows.push(RukhsahSweepRow {
                nafs_to_din_ratio: ratio,
                excess_burden,
                advantage,
                rukhsah_triggered: advantage > 0.0,
            });
        }
    }
    rows
}

/// One row of the Talmudic *taʿamei ha-mitzvot* exposed-definition risk sweep.
#[derive(Debug, Clone, Copy)]
pub struct TaameiSweepRow {
    /// Compliance cost of keeping the boundary.
    pub compliance_cost: f64,
    /// Unprojected protective residual `unexposed_risk`.
    pub unexposed_risk: f64,
    /// Perceived gain at `exposed_risk = 0`.
    pub perceived_gain: f64,
    /// True gain `compliance_cost - unexposed_risk`.
    pub true_gain: f64,
    /// Whether Solomon's exposed-definition trap is active.
    pub trap_active: bool,
}

/// Sweep compliance cost vs. unprojected residual risk for *Sanhedrin* 21b.
pub fn sweep_taamei() -> Vec<TaameiSweepRow> {
    let mut rows = Vec::new();
    for compliance_cost in [2.0, 4.0, 6.0] {
        for step in 0..=16_u32 {
            let unexposed_risk = f64::from(step) * 0.5;
            let perceived_gain = compliance_cost;
            let true_gain = compliance_cost - unexposed_risk;
            rows.push(TaameiSweepRow {
                compliance_cost,
                unexposed_risk,
                perceived_gain,
                true_gain,
                trap_active: perceived_gain > 0.0 && true_gain < 0.0,
            });
        }
    }
    rows
}
