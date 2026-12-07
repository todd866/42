//! Minds and Machines (2026) — Beyond Bayesian (*Bayesian Descriptions Are Not Mechanisms*,
//! `doi:10.1007/s11023-026-09801-z`).
//!
//! Exact rational (`ℚ`) mirrors of `Published.BeyondBayesian` instantiating §4 two-cue
//! reliability-weighted combination and separation under reliability shift, §9 interval
//! equivalence trichotomy, and §9.1 capped-time conjunctive scoring.

use crate::error::Result;
use crate::rational::Rational;

/// Interval trichotomy classification relative to a preregistered equivalence margin (§9).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum IntervalVerdict {
    /// Preregistered lower bound strictly exceeds the margin (`margin < lo`).
    AddedPower,
    /// Preregistered upper bound falls strictly below the margin (`hi < margin`).
    BlockEquiv,
    /// Interval straddles or touches the margin (`lo <= margin <= hi`).
    Inconclusive,
}

impl IntervalVerdict {
    /// Canonical string label matching Lean `Published.BeyondBayesian.classifyIntervalQ`.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::AddedPower => "AddedPower",
            Self::BlockEquiv => "BlockEquiv",
            Self::Inconclusive => "Inconclusive",
        }
    }
}

/// Exact rational Bayesian cue-combination estimate `(τ₁ x₁ + τ₂ x₂) / (τ₁ + τ₂)` (§4).
pub fn bayes_cue_q(tau1: Rational, tau2: Rational, x1: Rational, x2: Rational) -> Result<Rational> {
    let num = tau1.checked_mul(x1)?.checked_add(tau2.checked_mul(x2)?)?;
    let den = tau1.checked_add(tau2)?;
    num.checked_div(den)
}

/// Exact rational static stored-weight heuristic `w₁ x₁ + w₂ x₂` (§4).
pub fn stored_weight_q(w1: Rational, w2: Rational, x1: Rational, x2: Rational) -> Result<Rational> {
    w1.checked_mul(x1)?.checked_add(w2.checked_mul(x2)?)
}

/// Exact rational capped completion time scoring failed trials at `t_max` (§9.1).
#[must_use]
pub fn capped_time_q(success: bool, t: Rational, t_max: Rational) -> Rational {
    if success {
        if t < t_max { t } else { t_max }
    } else {
        t_max
    }
}

/// Classify a closed confidence interval `[lo, hi]` against margin `m` (§9 line 275).
#[must_use]
pub fn classify_interval_q(lo: Rational, hi: Rational, margin: Rational) -> IntervalVerdict {
    if margin < lo {
        IntervalVerdict::AddedPower
    } else if hi < margin {
        IntervalVerdict::BlockEquiv
    } else {
        IntervalVerdict::Inconclusive
    }
}
