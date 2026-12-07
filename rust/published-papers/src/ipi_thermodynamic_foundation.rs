//! Accepted IPI Thermodynamic-Foundation Paper (*IPI Letters* 4(1):1–8, 2026,
//! `doi:10.59973/ipil.308`).
//!
//! Exact rational (`ℚ`) mirrors of `Published.IPIThermodynamicFoundation` plus floating-point
//! evaluators for Gaussian structure-information `I_struct` (nats & bits), Fig. 2 `D = 20`
//! free-diffusion relaxation (`Σ(t) = Σ₀ + 2 D_diff t I`), geometric contraction cost `C_Φ`,
//! and §3.4 exact relative-Fisher maintenance power floor.

use crate::error::{PaperError, Result};
use crate::rational::Rational;

/// Exact rational determinant ratio `(mean xs)^D / ∏ xs = exp(2 I_struct)` (§2.1, Eq. 3).
pub fn det_ratio_q(xs: &[Rational]) -> Result<Rational> {
    if xs.is_empty() {
        return Ok(Rational::ONE);
    }
    let d = u32::try_from(xs.len()).map_err(|_| PaperError::Overflow)?;
    let d_q = Rational::from_int(i128::from(d));
    let mut sum = Rational::ZERO;
    let mut prod = Rational::ONE;
    for &x in xs {
        sum = sum.checked_add(x)?;
        prod = prod.checked_mul(x)?;
    }
    let mean = sum.checked_div(d_q)?;
    mean.checked_pow(d)?.checked_div(prod)
}

/// Exact rational relative-Fisher harmonic gap `∑ (1/λ_i) - D / mean λ` (§3.4, Eq. 10).
pub fn rel_fisher_gap_q(xs: &[Rational]) -> Result<Rational> {
    if xs.is_empty() {
        return Ok(Rational::ZERO);
    }
    let d_q = Rational::from_int(i128::try_from(xs.len()).map_err(|_| PaperError::Overflow)?);
    let mut sum = Rational::ZERO;
    let mut inv_sum = Rational::ZERO;
    for &x in xs {
        sum = sum.checked_add(x)?;
        inv_sum = inv_sum.checked_add(Rational::ONE.checked_div(x)?)?;
    }
    let mean = sum.checked_div(d_q)?;
    inv_sum.checked_sub(d_q.checked_div(mean)?)
}

/// Gaussian structure-information `I_struct = (1/2) ln((mean λ)^D / ∏ λ_i)` in nats (§2.1 Eq. 3).
pub fn struct_info_nats(eigs: &[f64]) -> Result<f64> {
    if eigs.is_empty() {
        return Err(PaperError::InvalidDomain("spectrum must be non-empty"));
    }
    let mut sum = 0.0_f64;
    let mut log_prod = 0.0_f64;
    for &x in eigs {
        if x <= 0.0 {
            return Err(PaperError::InvalidDomain("eigenvalues must be positive"));
        }
        sum += x;
        log_prod += x.ln();
    }
    let d = eigs.len() as f64;
    let mean = sum / d;
    Ok(0.5 * (d * mean.ln() - log_prod))
}

/// Participation ratio `D_eff = (∑ λ_i)^2 / (∑ λ_i^2)` in `f64` (§2.2 Eq. 4).
pub fn deff_f64(eigs: &[f64]) -> Result<f64> {
    if eigs.is_empty() {
        return Err(PaperError::InvalidDomain("spectrum must be non-empty"));
    }
    let mut sum = 0.0_f64;
    let mut sum_sq = 0.0_f64;
    for &x in eigs {
        sum += x;
        sum_sq += x * x;
    }
    if sum_sq == 0.0 {
        return Err(PaperError::ZeroDenominator);
    }
    Ok((sum * sum) / sum_sq)
}

/// Linear projection geometric contraction cost `C_Φ = -∑ ln σ_i` (§3.3, Eq. 8).
pub fn geom_cost_f64(singular_values: &[f64]) -> Result<f64> {
    let mut sum = 0.0_f64;
    for &s in singular_values {
        if s <= 0.0 {
            return Err(PaperError::InvalidDomain(
                "singular values must be positive",
            ));
        }
        sum -= s.ln();
    }
    Ok(sum)
}
