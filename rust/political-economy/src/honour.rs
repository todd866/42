//! Module 2: Honour versus rule culture — exact rational threshold and parameter sweeps.
//!
//! Mirrors `Unification.Anthro.PoliticalEconomy.HonourCulture`.
//! Identity groups are never a primitive: cells enter solely through `(legitimacy, reliability, ...)`.

use crate::{Error, Rational, Result};
use serde::{Deserialize, Serialize};

/// Structural parameters faced by an individual.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct HonourParams {
    /// Perceived state legitimacy `L in [0, 1]`.
    pub legitimacy: Rational,
    /// State enforcement reliability `r in [0, 1]`.
    pub reliability: Rational,
    /// Reputational cost of being read as weak `cW >= 0`.
    pub weakness_cost: Rational,
    /// Direct conflict cost of honour retaliation `cH >= 0`.
    pub conflict_cost: Rational,
    /// State sanction penalty `sPen >= 0`.
    pub state_sanction: Rational,
    /// Baseline dispute stakes `D > 0`.
    pub stakes: Rational,
    /// Personal deterrence efficacy `eta in (0, 1]`.
    pub deterrence: Rational,
}

/// Optimal individual strategy.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Strategy {
    /// Deference to state-tier enforcement.
    Rule,
    /// Reputation-for-violence self-help strategy.
    Honour,
}

/// Exact evaluation result for `HonourParams`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct HonourOutput {
    /// Expected loss under rule-following `(1 - L * r) * (D + cW)`.
    pub loss_rule: Rational,
    /// Expected loss under honour `(1 - eta) * (D + cW) + cH + r * sPen`.
    pub loss_honour: Rational,
    /// Net honour advantage `loss_rule - loss_honour`.
    pub honour_advantage: Rational,
    /// Reliability threshold `r*` (present when `L*(D+cW) + sPen > 0`).
    pub reliability_threshold: Option<Rational>,
    /// Legitimacy threshold `L*` (present when `r > 0` and `D + cW > 0`).
    pub legitimacy_threshold: Option<Rational>,
    /// Optimal strategy (`honour` iff `loss_honour < loss_rule`).
    pub best_strategy: Strategy,
}

/// Evaluate exact losses, thresholds, and optimal strategy.
pub fn evaluate(p: HonourParams) -> Result<HonourOutput> {
    if !p.legitimacy.is_unit() || !p.reliability.is_unit() {
        return Err(Error::InvalidDomain(
            "legitimacy and reliability must lie in [0, 1]",
        ));
    }
    if p.weakness_cost < Rational::ZERO
        || p.conflict_cost < Rational::ZERO
        || p.state_sanction < Rational::ZERO
        || p.stakes <= Rational::ZERO
    {
        return Err(Error::InvalidDomain(
            "costs must be nonnegative and stakes positive",
        ));
    }
    if p.deterrence <= Rational::ZERO || p.deterrence > Rational::ONE {
        return Err(Error::InvalidDomain("deterrence eta must lie in (0, 1]"));
    }

    let total_stakes = p.stakes.checked_add(p.weakness_cost)?;
    let lr = p.legitimacy.checked_mul(p.reliability)?;
    let loss_rule = Rational::ONE.checked_sub(lr)?.checked_mul(total_stakes)?;
    let loss_honour = Rational::ONE
        .checked_sub(p.deterrence)?
        .checked_mul(total_stakes)?
        .checked_add(p.conflict_cost)?
        .checked_add(p.reliability.checked_mul(p.state_sanction)?)?;
    let honour_advantage = loss_rule.checked_sub(loss_honour)?;

    let r_num = p
        .deterrence
        .checked_mul(total_stakes)?
        .checked_sub(p.conflict_cost)?;
    let r_den = p
        .legitimacy
        .checked_mul(total_stakes)?
        .checked_add(p.state_sanction)?;
    let reliability_threshold = if r_den > Rational::ZERO {
        Some(r_num.checked_div(r_den)?)
    } else {
        None
    };

    let l_den = p.reliability.checked_mul(total_stakes)?;
    let legitimacy_threshold = if l_den > Rational::ZERO {
        let l_num = r_num.checked_sub(p.reliability.checked_mul(p.state_sanction)?)?;
        Some(l_num.checked_div(l_den)?)
    } else {
        None
    };

    let best_strategy = if loss_honour < loss_rule {
        Strategy::Honour
    } else {
        Strategy::Rule
    };

    Ok(HonourOutput {
        loss_rule,
        loss_honour,
        honour_advantage,
        reliability_threshold,
        legitimacy_threshold,
        best_strategy,
    })
}

/// One row of the honour-vs-rule parameter sweep across `(legitimacy, reliability, weakness_cost)`.
#[derive(Debug, Clone, Copy, Serialize)]
pub struct HonourSweepRow {
    /// Perceived state legitimacy `L`.
    pub legitimacy: f64,
    /// Enforcement reliability `r`.
    pub reliability: f64,
    /// Cost of being read as weak `cW`.
    pub weakness_cost: f64,
    /// Loss under rule-following.
    pub loss_rule: f64,
    /// Loss under honour strategy.
    pub loss_honour: f64,
    /// Net honour advantage (`loss_rule - loss_honour`).
    pub honour_advantage: f64,
    /// Reliability threshold `r*`.
    pub reliability_threshold: f64,
    /// `"honour"` or `"rule"`.
    pub strategy: &'static str,
}

/// Sweep legitimacy `L`, reliability `r`, and weakness cost `cW` for an identical individual.
pub fn sweep() -> Vec<HonourSweepRow> {
    let stakes = 10.0;
    let conflict_cost = 2.0;
    let state_sanction = 4.0;
    let deterrence = 0.85;

    let mut rows = Vec::new();
    for weakness_cost in [2.0, 6.0, 12.0] {
        let total = stakes + weakness_cost;
        for l_idx in 0..=5 {
            let legitimacy = f64::from(l_idx) * 0.2;
            let r_thresh =
                (deterrence * total - conflict_cost) / (legitimacy * total + state_sanction);
            for r_idx in 0..=10 {
                let reliability = f64::from(r_idx) * 0.1;
                let loss_rule = (1.0 - legitimacy * reliability) * total;
                let loss_honour =
                    (1.0 - deterrence) * total + conflict_cost + reliability * state_sanction;
                let adv = loss_rule - loss_honour;
                rows.push(HonourSweepRow {
                    legitimacy,
                    reliability,
                    weakness_cost,
                    loss_rule,
                    loss_honour,
                    honour_advantage: adv,
                    reliability_threshold: r_thresh,
                    strategy: if loss_honour < loss_rule {
                        "honour"
                    } else {
                        "rule"
                    },
                });
            }
        }
    }
    rows
}

/// Parameters for the Part 2 repeated/sequential honour equilibrium with third-party
/// visibility and common-knowledge reputation value.
///
/// Mirrors `Unification.Anthro.PoliticalEconomy.HonourCulture.RepeatedHonourParams`.
/// Note: universal theorems over all histories, strategies, belief hierarchies, and finite
/// rule lists live in Lean; the history sampling below is for concrete illustration only.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RepeatedHonourParams {
    /// Third-party observation probability `v in [0, 1]`.
    pub visibility: Rational,
    /// Common-knowledge honour continuation value `V_rep >= 0`.
    pub rep_value: Rational,
    /// Perceived state legitimacy `L in [0, 1]`.
    pub state_legitimacy: Rational,
    /// State enforcement reliability `r in [0, 1]`.
    pub state_reliability: Rational,
    /// Direct conflict cost of retaliation `cH >= 0`.
    pub conflict_cost: Rational,
    /// State sanction penalty `sPen >= 0`.
    pub state_sanction: Rational,
    /// Immediate dispute stakes `D > 0`.
    pub stakes: Rational,
    /// Personal deterrence efficacy `eta in (0, 1]`.
    pub deterrence: Rational,
}

/// Exact output for the Part 2 repeated honour equilibrium check.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct RepeatedHonourOutput {
    /// Continuation payoff margin `payoff(retaliate) - payoff(yield)` on an honourable history.
    pub honourable_margin: Rational,
    /// Continuation payoff margin `payoff(retaliate) - payoff(yield)` on a dishonoured history.
    pub dishonoured_margin: Rational,
    /// Minimum third-party visibility `v_min` required for an honour equilibrium (when `V_rep > 0`).
    pub visibility_threshold: Option<Rational>,
    /// Whether a subgame-perfect honour equilibrium exists (when immediate self-help is net-costly
    /// or weakly beats yielding on honourable histories).
    pub honour_equilibrium_exists: bool,
}

/// Evaluate exact Part 2 repeated honour equilibrium conditions.
pub fn evaluate_repeated(p: RepeatedHonourParams) -> Result<RepeatedHonourOutput> {
    if !p.visibility.is_unit()
        || !p.state_legitimacy.is_unit()
        || !p.state_reliability.is_unit()
        || p.rep_value < Rational::ZERO
        || p.conflict_cost < Rational::ZERO
        || p.state_sanction < Rational::ZERO
        || p.stakes <= Rational::ZERO
        || p.deterrence <= Rational::ZERO
        || p.deterrence > Rational::ONE
    {
        return Err(Error::InvalidDomain("invalid repeated honour parameters"));
    }

    let state_enforce = p
        .state_reliability
        .checked_mul(
            p.state_legitimacy
                .checked_mul(p.stakes)?
                .checked_add(p.state_sanction)?,
        )?
        .checked_add(p.conflict_cost)?;
    let imm_det = p.deterrence.checked_mul(p.stakes)?;
    let vis_rep = p.visibility.checked_mul(p.rep_value)?;

    let honourable_margin = imm_det.checked_add(vis_rep)?.checked_sub(state_enforce)?;
    let dishonoured_margin = imm_det.checked_sub(state_enforce)?;
    let visibility_threshold = if p.rep_value > Rational::ZERO {
        let req = state_enforce.checked_sub(imm_det)?;
        Some(req.checked_div(p.rep_value)?)
    } else {
        None
    };
    let honour_equilibrium_exists = honourable_margin >= Rational::ZERO;

    Ok(RepeatedHonourOutput {
        honourable_margin,
        dishonoured_margin,
        visibility_threshold,
        honour_equilibrium_exists,
    })
}

/// One event in an illustrative sampled interaction history (for demonstration only;
/// universal claims over all histories live in Lean).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct SampledEvent {
    /// Provocation / affront index `sigma`.
    pub situation: usize,
    /// Whether the focal individual retaliated (`true`) or yielded (`false`).
    pub retaliated: bool,
    /// Whether third parties observed the event.
    pub observed: bool,
}

/// Illustrative sample summary comparing the predicate-based honour disposition against
/// a finite lookup rule table of bounded size `k` over sampled histories.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct HistorySampleSummary {
    /// Total sampled events in the history.
    pub events: usize,
    /// Whether canonical third-party common-knowledge honour (`NoObservedYield`) still holds.
    pub is_honourable: bool,
    /// Number of unanticipated situations where a `k`-entry finite rule table fails.
    pub finite_rule_mismatches: usize,
}

/// Sample a deterministic history of `n` events (illustrative only; the universal proofs
/// over all histories and finite rule lists live in `HonourCulture.lean`).
pub fn sample_history_illustration(
    events: &[SampledEvent],
    rule_table_cap: usize,
) -> HistorySampleSummary {
    let is_honourable = events.iter().all(|e| !e.observed || e.retaliated);
    // Escalation disposition on unbroken chains: retaliate iff situation >= history length.
    // A finite lookup table storing only the first `rule_table_cap` history lengths fails on
    // every novel length >= rule_table_cap when queried at sigma = length (default = yield).
    let mut mismatches = 0_usize;
    for len in 0..events.len() {
        let true_retaliates = true; // sigma = len >= len on unbroken chain
        let finite_table_retaliates = len < rule_table_cap;
        if true_retaliates != finite_table_retaliates {
            mismatches += 1;
        }
    }
    HistorySampleSummary {
        events: events.len(),
        is_honourable,
        finite_rule_mismatches: mismatches,
    }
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
    fn same_individual_flips_across_legitimacy_threshold() {
        let low = HonourParams {
            legitimacy: q(1, 5),
            reliability: q(1, 2),
            weakness_cost: q(6, 1),
            conflict_cost: q(2, 1),
            state_sanction: q(4, 1),
            stakes: q(10, 1),
            deterrence: q(4, 5),
        };
        let high = HonourParams {
            legitimacy: q(9, 10),
            reliability: q(9, 10),
            ..low
        };
        let out_low = evaluate(low);
        let out_high = evaluate(high);
        assert!(out_low.is_ok() && out_high.is_ok());
        if let (Ok(lo), Ok(hi)) = (out_low, out_high) {
            assert_eq!(lo.best_strategy, Strategy::Honour);
            assert_eq!(hi.best_strategy, Strategy::Rule);
            assert!(lo.honour_advantage > Rational::ZERO);
            assert!(hi.honour_advantage < Rational::ZERO);
        }
    }

    #[test]
    fn repeated_honour_requires_visibility_and_history_sample_breaks_on_observed_yield() {
        let invisible = RepeatedHonourParams {
            visibility: Rational::ZERO,
            rep_value: q(10, 1),
            state_legitimacy: q(4, 5),
            state_reliability: q(4, 5),
            conflict_cost: q(2, 1),
            state_sanction: q(4, 1),
            stakes: q(10, 1),
            deterrence: q(7, 10),
        };
        let visible = RepeatedHonourParams {
            visibility: q(4, 5),
            ..invisible
        };
        let o_inv = evaluate_repeated(invisible);
        let o_vis = evaluate_repeated(visible);
        assert!(o_inv.is_ok() && o_vis.is_ok());
        if let (Ok(inv), Ok(vis)) = (o_inv, o_vis) {
            assert!(!inv.honour_equilibrium_exists);
            assert!(vis.honour_equilibrium_exists);
        }

        let intact = [
            SampledEvent {
                situation: 1,
                retaliated: true,
                observed: true,
            },
            SampledEvent {
                situation: 2,
                retaliated: false,
                observed: false,
            },
            SampledEvent {
                situation: 3,
                retaliated: true,
                observed: true,
            },
        ];
        let s1 = sample_history_illustration(&intact, 1);
        assert!(s1.is_honourable);
        assert_eq!(s1.finite_rule_mismatches, 2);

        let broken = [
            intact[0],
            SampledEvent {
                situation: 4,
                retaliated: false,
                observed: true,
            },
        ];
        let s2 = sample_history_illustration(&broken, 1);
        assert!(!s2.is_honourable);
    }
}
