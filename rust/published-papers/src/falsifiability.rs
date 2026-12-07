//! BioSystems 1 (2025) — Limits of Falsifiability (`doi:10.1016/j.biosystems.2025.105608`).
//!
//! Exact rational (`ℚ`) mirrors of `Published.Falsifiability` plus floating-point evaluators
//! for Eq. (1) vs Audit F1 entropy fraction, Eq. (2) Landauer energy at `310 K`, Eqs. (3)–(4)
//! chaotic predictability horizon and Heisenberg shift, Eq. (5) specification bits, and §6.1
//! Johnson–Nyquist RMS voltage audit.

use crate::error::{PaperError, Result};
use crate::rational::Rational;

/// Exact rational Eq. (1) state-space fraction `1 / k^n` (§3.1).
pub fn eq1_fraction_q(k: u64, n: u32) -> Result<Rational> {
    if k == 0 {
        return Err(PaperError::ZeroDenominator);
    }
    let base = Rational::from_int(i128::from(k));
    Rational::ONE.checked_div(base.checked_pow(n)?)
}

/// Exact rational Johnson–Nyquist mean-square thermal voltage `4 k_B T R Δf` (§6.1 audit).
pub fn johnson_nyquist_mean_sq_q(
    k_b: Rational,
    temp_k: Rational,
    resistance_ohm: Rational,
    bandwidth_hz: Rational,
) -> Result<Rational> {
    Rational::from_int(4)
        .checked_mul(k_b)?
        .checked_mul(temp_k)?
        .checked_mul(resistance_ohm)?
        .checked_mul(bandwidth_hz)
}

/// Exact rational energy ratio `e1 / e2` (§3.3, §6.2, §7.2).
pub fn energy_ratio_q(e1: Rational, e2: Rational) -> Result<Rational> {
    e1.checked_div(e2)
}

/// Audit F1 microstate entropy fraction retained by a 1-bit statistic on `n` uniform `k`-ary
/// coordinates: `1 / (n log₂ k)` (§3.1, Audit F1).
pub fn f1_entropy_fraction(k: u64, n: u64) -> Result<f64> {
    if k < 2 || n == 0 {
        return Err(PaperError::InvalidDomain("require k >= 2 and n >= 1"));
    }
    Ok(1.0 / ((n as f64) * (k as f64).log2()))
}

/// Landauer erasure energy `k_B T ln 2` in Joules using exact SI `k_B` (§3.3, Eq. 2).
pub fn landauer_energy_j(temp_k: f64) -> Result<f64> {
    if temp_k <= 0.0 {
        return Err(PaperError::InvalidDomain("temperature must be positive"));
    }
    const K_B: f64 = 1.380_649e-23;
    Ok(K_B * temp_k * core::f64::consts::LN_2)
}

/// Chaotic predictability horizon `T_pred = (1 / λ) ln(L / Δx)` (§4.1, Eq. 3).
pub fn predictability_horizon(lambda: f64, scale_l: f64, precision_dx: f64) -> Result<f64> {
    if lambda <= 0.0 || scale_l <= 0.0 || precision_dx <= 0.0 {
        return Err(PaperError::InvalidDomain(
            "lambda, L, and dx must be positive",
        ));
    }
    Ok((scale_l / precision_dx).ln() / lambda)
}

/// Specification information requirement `I_required = (n / ln 2) ln(L / Δx)` bits (§4.2, Eq. 5).
pub fn specification_bits(n: u64, scale_l: f64, precision_dx: f64) -> Result<f64> {
    if scale_l <= 0.0 || precision_dx <= 0.0 {
        return Err(PaperError::InvalidDomain("L and dx must be positive"));
    }
    Ok(((n as f64) / core::f64::consts::LN_2) * (scale_l / precision_dx).ln())
}

/// Johnson–Nyquist RMS thermal voltage `√(4 k_B T R Δf)` in Volts (§6.1 audit).
pub fn johnson_nyquist_vrms(temp_k: f64, resistance_ohm: f64, bandwidth_hz: f64) -> Result<f64> {
    if temp_k <= 0.0 || resistance_ohm < 0.0 || bandwidth_hz < 0.0 {
        return Err(PaperError::InvalidDomain(
            "temperature positive, resistance and bandwidth non-negative",
        ));
    }
    const K_B: f64 = 1.380_649e-23;
    Ok((4.0 * K_B * temp_k * resistance_ohm * bandwidth_hz).sqrt())
}
