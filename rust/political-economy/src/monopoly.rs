//! Module 1: Monopoly on violence — exact rational formulas and multilevel simulator.
//!
//! Mirrors `Unification.Anthro.PoliticalEconomy.Monopoly`.

use crate::{Error, Rational, Result, Tier};
use serde::{Deserialize, Serialize};

/// Five-tier vector indexed by `[individual, unit, band, community, state]`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct TierValues {
    /// Individual tier value.
    pub individual: Rational,
    /// Unit tier value.
    pub unit: Rational,
    /// Band tier value.
    pub band: Rational,
    /// Community tier value.
    pub community: Rational,
    /// State tier value.
    pub state: Rational,
}

impl TierValues {
    /// Value at a specific tier.
    pub const fn get(&self, tier: Tier) -> Rational {
        match tier {
            Tier::Individual => self.individual,
            Tier::Unit => self.unit,
            Tier::Band => self.band,
            Tier::Community => self.community,
            Tier::State => self.state,
        }
    }

    /// Lower-tier sum (`individual + unit + band + community`).
    pub fn lower_sum(&self) -> Result<Rational> {
        self.individual
            .checked_add(self.unit)?
            .checked_add(self.band)?
            .checked_add(self.community)
    }

    /// Total across all five tiers (`lower_sum + state`).
    pub fn total(&self) -> Result<Rational> {
        self.lower_sum()?.checked_add(self.state)
    }
}

/// Relocation weights across the four sub-state tiers (must sum to 1).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LowerWeights {
    /// Individual-tier relocation weight.
    pub individual: Rational,
    /// Unit-tier relocation weight.
    pub unit: Rational,
    /// Band-tier relocation weight.
    pub band: Rational,
    /// Community-tier relocation weight.
    pub community: Rational,
}

impl LowerWeights {
    /// Sum of the four lower-tier weights.
    pub fn sum(&self) -> Result<Rational> {
        self.individual
            .checked_add(self.unit)?
            .checked_add(self.band)?
            .checked_add(self.community)
    }

    /// Validate that all weights are nonnegative and sum to 1.
    pub fn validate(&self) -> Result<()> {
        for w in [self.individual, self.unit, self.band, self.community] {
            if w < Rational::ZERO {
                return Err(Error::InvalidDomain(
                    "lower-tier weights must be nonnegative",
                ));
            }
        }
        if self.sum()? != Rational::ONE {
            return Err(Error::InvalidDomain("lower-tier weights must sum to 1"));
        }
        Ok(())
    }
}

/// Input for exact monopoly-removal evaluation on one individual.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct MonopolyInput {
    /// Baseline enforcement allocation across the five tiers.
    pub alloc: TierValues,
    /// Realized violence per unit of enforcement at each tier.
    pub violence_rate: TierValues,
    /// Relocation weights across the four lower tiers (summing to 1).
    pub weights: LowerWeights,
    /// Retaliation/escalation multiplier `κ >= 1`.
    pub escalation: Rational,
}

/// Exact output comparing baseline and state-removed allocations.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct MonopolyOutput {
    /// Baseline lower-tier enforcement.
    pub baseline_lower: Rational,
    /// Baseline total enforcement.
    pub baseline_total: Rational,
    /// Relocated allocation with `state = 0`.
    pub relocated_alloc: TierValues,
    /// Relocated lower-tier enforcement.
    pub relocated_lower: Rational,
    /// Weighted lower-tier violence rate `lowerViolenceRate v w`.
    pub lower_violence_rate: Rational,
    /// Baseline realized violence.
    pub baseline_violence: Rational,
    /// Relocated realized violence.
    pub relocated_violence: Rational,
    /// Exact violence change `relocated_violence - baseline_violence`.
    pub violence_change: Rational,
    /// Whether removing state enforcement strictly increases realized violence.
    pub violence_rises: bool,
    /// Whether removing state enforcement strictly decreases realized violence.
    pub violence_falls: bool,
}

/// Weighted lower-tier violence rate `lowerViolenceRate v w`.
pub fn lower_violence_rate(v: TierValues, w: LowerWeights) -> Result<Rational> {
    let t0 = w.individual.checked_mul(v.individual)?;
    let t1 = w.unit.checked_mul(v.unit)?;
    let t2 = w.band.checked_mul(v.band)?;
    let t3 = w.community.checked_mul(v.community)?;
    t0.checked_add(t1)?.checked_add(t2)?.checked_add(t3)
}

/// Realized violence `∑ t, v(t) * e(t)`.
pub fn realized_violence(v: TierValues, e: TierValues) -> Result<Rational> {
    let t0 = v.individual.checked_mul(e.individual)?;
    let t1 = v.unit.checked_mul(e.unit)?;
    let t2 = v.band.checked_mul(e.band)?;
    let t3 = v.community.checked_mul(e.community)?;
    let t4 = v.state.checked_mul(e.state)?;
    t0.checked_add(t1)?
        .checked_add(t2)?
        .checked_add(t3)?
        .checked_add(t4)
}

/// Relocate state enforcement `e.state` across lower tiers with weights `w` and escalation `κ`.
pub fn relocated_alloc(e: TierValues, w: LowerWeights, escalation: Rational) -> Result<TierValues> {
    let scaled = escalation.checked_mul(e.state)?;
    Ok(TierValues {
        individual: e
            .individual
            .checked_add(scaled.checked_mul(w.individual)?)?,
        unit: e.unit.checked_add(scaled.checked_mul(w.unit)?)?,
        band: e.band.checked_add(scaled.checked_mul(w.band)?)?,
        community: e.community.checked_add(scaled.checked_mul(w.community)?)?,
        state: Rational::ZERO,
    })
}

/// Evaluate exact conservation, relocation, and realized-violence change.
pub fn evaluate(input: MonopolyInput) -> Result<MonopolyOutput> {
    input.weights.validate()?;
    if input.escalation < Rational::ONE {
        return Err(Error::InvalidDomain("escalation kappa must be >= 1"));
    }
    for tier in Tier::ALL {
        if input.alloc.get(tier) < Rational::ZERO {
            return Err(Error::InvalidDomain(
                "enforcement allocation must be nonnegative",
            ));
        }
        if input.violence_rate.get(tier) < Rational::ZERO {
            return Err(Error::InvalidDomain("violence rates must be nonnegative"));
        }
    }

    let baseline_lower = input.alloc.lower_sum()?;
    let baseline_total = input.alloc.total()?;
    let reloc = relocated_alloc(input.alloc, input.weights, input.escalation)?;
    let relocated_lower = reloc.lower_sum()?;
    let lvr = lower_violence_rate(input.violence_rate, input.weights)?;
    let baseline_violence = realized_violence(input.violence_rate, input.alloc)?;
    let relocated_violence = realized_violence(input.violence_rate, reloc)?;
    let violence_change = relocated_violence.checked_sub(baseline_violence)?;

    Ok(MonopolyOutput {
        baseline_lower,
        baseline_total,
        relocated_alloc: reloc,
        relocated_lower,
        lower_violence_rate: lvr,
        baseline_violence,
        relocated_violence,
        violence_change,
        violence_rises: violence_change > Rational::ZERO,
        violence_falls: violence_change < Rational::ZERO,
    })
}

/// One row of the monopoly-on-violence parameter sweep across state share and state violence rate.
#[derive(Debug, Clone, Copy, Serialize)]
pub struct MonopolySweepRow {
    /// Fraction of demand held at the state tier (`0.0 ..= 1.0`).
    pub state_share: f64,
    /// State violence rate per unit enforcement `v_state`.
    pub v_state: f64,
    /// Escalated lower-tier violence rate `kappa * v_lower`.
    pub escalated_v_lower: f64,
    /// Baseline population total lower-tier enforcement.
    pub baseline_lower_enforcement: f64,
    /// Relocated population total lower-tier enforcement (state removed).
    pub relocated_lower_enforcement: f64,
    /// Baseline population realized violence.
    pub baseline_violence: f64,
    /// Relocated population realized violence (state removed).
    pub relocated_violence: f64,
    /// Net violence change upon state withdrawal.
    pub violence_delta: f64,
}

/// Run a deterministic multilevel population sweep (100 individuals across 5 tiers)
/// sweeping state share and state violence rate `v_state`.
pub fn sweep() -> Vec<MonopolySweepRow> {
    let n_individuals = 100.0;
    let demand_per_ind = 10.0;
    let total_demand = n_individuals * demand_per_ind;
    // Lower-tier violence rates: individual=2.0, unit=1.5, band=1.2, community=0.9
    // Weights: 0.25 each -> weighted average = 1.40; escalation kappa = 1.25 -> 1.75
    let v_lower_avg = 0.25 * (2.0 + 1.5 + 1.2 + 0.9);
    let kappa = 1.25;
    let escalated_v_lower = kappa * v_lower_avg;

    let mut rows = Vec::new();
    for v_step in [0.25, 0.75, 1.25, 1.75, 2.25, 2.75] {
        for s_idx in 0..=10 {
            let state_share = f64::from(s_idx) / 10.0;
            let state_enf = total_demand * state_share;
            let base_lower = total_demand * (1.0 - state_share);
            let reloc_lower = base_lower + kappa * state_enf;
            let base_v = base_lower * v_lower_avg + state_enf * v_step;
            let reloc_v = base_lower * v_lower_avg + kappa * state_enf * v_lower_avg;
            rows.push(MonopolySweepRow {
                state_share,
                v_state: v_step,
                escalated_v_lower,
                baseline_lower_enforcement: base_lower,
                relocated_lower_enforcement: reloc_lower,
                baseline_violence: base_v,
                relocated_violence: reloc_v,
                violence_delta: reloc_v - base_v,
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
    fn exact_relocation_and_sign_flips() {
        let alloc = TierValues {
            individual: q(1, 1),
            unit: q(1, 1),
            band: q(1, 1),
            community: q(1, 1),
            state: q(6, 1),
        };
        let weights = LowerWeights {
            individual: q(1, 4),
            unit: q(1, 4),
            band: q(1, 4),
            community: q(1, 4),
        };
        let escalation = q(5, 4); // 1.25

        // Violence-saving state: v_state = 1/2 < 5/4 * (7/5) = 7/4 -> violence rises.
        let v_pacifying = TierValues {
            individual: q(2, 1),
            unit: q(3, 2),
            band: q(6, 5),
            community: q(9, 10),
            state: q(1, 2),
        };
        let out = evaluate(MonopolyInput {
            alloc,
            violence_rate: v_pacifying,
            weights,
            escalation,
        });
        assert!(out.is_ok());
        if let Ok(r) = out {
            assert_eq!(r.lower_violence_rate, q(7, 5));
            assert!(r.violence_rises);
            assert!(!r.violence_falls);
            assert_eq!(r.violence_change, q(15, 2)); // 6 * (7/4 - 1/2) = 15/2
            assert_eq!(r.relocated_lower, q(23, 2)); // 4 + 5/4 * 6 = 23/2
        }

        // Predatory state: v_state = 5/2 > 7/4 -> violence falls.
        let v_predatory = TierValues {
            state: q(5, 2),
            ..v_pacifying
        };
        let out_pred = evaluate(MonopolyInput {
            alloc,
            violence_rate: v_predatory,
            weights,
            escalation,
        });
        assert!(out_pred.is_ok());
        if let Ok(r) = out_pred {
            assert!(r.violence_falls);
            assert!(!r.violence_rises);
            assert_eq!(r.violence_change, q(-9, 2)); // 6 * (7/4 - 5/2) = -9/2
        }

        // Boundary parity: v_state = 7/4 -> violence delta is exactly 0.
        let v_parity = TierValues {
            state: q(7, 4),
            ..v_pacifying
        };
        let out_par = evaluate(MonopolyInput {
            alloc,
            violence_rate: v_parity,
            weights,
            escalation,
        });
        assert!(out_par.is_ok());
        if let Ok(r) = out_par {
            assert_eq!(r.violence_change, Rational::ZERO);
            assert!(!r.violence_rises);
            assert!(!r.violence_falls);
        }
    }
}
