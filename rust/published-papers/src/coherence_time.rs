//! BioSystems 4 (2026) — Coherence Time (`doi:10.1016/j.biosystems.2026.105755`).
//!
//! Exact rational (`ℚ`) functions matching `Published.CoherenceTime` bit-for-bit, plus
//! floating-point evaluators for Table 1 (von Mises inversion `I_1(κ)/I_0(κ) = r` and exact
//! quadrature for `p_1(ε, κ)`), Figure 3 (`D_eff(N, r)`), Figure 4 pharmacological quadrant
//! ratios, and §2.1/§3.1 neural timescale bounds.

use crate::error::{PaperError, Result};
use crate::rational::Rational;

/// Exact rational compound-symmetry effective dimensionality `D_eff(N, r)` (Fig. 3, §4.4.2):
/// `N^2 / [(1 + r^2 (N - 1))^2 + (N - 1)(1 - r^2)^2]`.
pub fn deff_compound_q(n: u64, r: Rational) -> Result<Rational> {
    if n == 0 {
        return Err(PaperError::InvalidDomain("N must be positive"));
    }
    let n_q = Rational::from_int(i128::from(n));
    let n_minus_1 = Rational::from_int(i128::from(n - 1));
    let r2 = r.checked_mul(r)?;
    let one_minus_r2 = Rational::ONE.checked_sub(r2)?;
    let term1 = Rational::ONE.checked_add(r2.checked_mul(n_minus_1)?)?;
    let term1_sq = term1.checked_mul(term1)?;
    let term2 = n_minus_1.checked_mul(one_minus_r2.checked_mul(one_minus_r2)?)?;
    let denom = term1_sq.checked_add(term2)?;
    n_q.checked_mul(n_q)?.checked_div(denom)
}

/// Exact rational saturation asymptote `1 / r^4` for Figure 3A (§4.4.2).
pub fn deff_saturation_q(r: Rational) -> Result<Rational> {
    let r4 = r.checked_pow(4)?;
    Rational::ONE.checked_div(r4)
}

/// Exact rational subjective-time ratio `τ_subj = D_eff / Γ_commit` (Eq. 11, §4.5, Fig. 4).
pub fn tau_subj_q(deff: Rational, gamma: Rational) -> Result<Rational> {
    deff.checked_div(gamma)
}

/// Exact rational integer-exponent coherence time `λ⁻¹ · p_1⁻ᵏ` (Eq. 3, §2.1).
pub fn tau_coh_int_q(lam: Rational, p1: Rational, k: u32) -> Result<Rational> {
    let inv_lam = Rational::ONE.checked_div(lam)?;
    let p1_pow = p1.checked_pow(k)?;
    let inv_p1_pow = Rational::ONE.checked_div(p1_pow)?;
    inv_lam.checked_mul(inv_p1_pow)
}

/// Exact rational power-limited commit interval `τ_power = λ_D · ΔD / P` (§2.1).
pub fn tau_power_q(lambda_d: Rational, delta_d: Rational, power: Rational) -> Result<Rational> {
    lambda_d.checked_mul(delta_d)?.checked_div(power)
}

/// Exact rational matched-filter detection limit `τ_SNR = ρ_min · N_0 / (2 P_s)` (§2.1).
pub fn tau_snr_q(rho_min: Rational, n0: Rational, ps: Rational) -> Result<Rational> {
    let two_ps = Rational::from_int(2).checked_mul(ps)?;
    rho_min.checked_mul(n0)?.checked_div(two_ps)
}

/// Exact rational fractional reduction under `τ ∝ 1/f` for fractional frequency shift `δf/f`
/// (§3.3, §4.3): `(δf/f) / (1 + δf/f)`.
pub fn alpha_entrainment_reduction_q(delta_frac: Rational) -> Result<Rational> {
    let denom = Rational::ONE.checked_add(delta_frac)?;
    delta_frac.checked_div(denom)
}

/// Exact rational participation ratio `(∑ λ_i)^2 / (∑ λ_i^2)` (Eq. 5, §2.1).
pub fn participation_ratio_q(eigs: &[Rational]) -> Result<Rational> {
    let mut sum = Rational::ZERO;
    let mut sum_sq = Rational::ZERO;
    for &x in eigs {
        sum = sum.checked_add(x)?;
        sum_sq = sum_sq.checked_add(x.checked_mul(x)?)?;
    }
    if sum_sq == Rational::ZERO {
        return Ok(Rational::ZERO);
    }
    sum.checked_mul(sum)?.checked_div(sum_sq)
}

/// Modified Bessel function of the first kind `I_0(x)` computed via its convergent power series.
#[must_use]
pub fn bessel_i0(x: f64) -> f64 {
    let half_x2 = 0.25 * x * x;
    let mut term = 1.0_f64;
    let mut sum = 1.0_f64;
    for k in 1_u32..=60 {
        let kf = f64::from(k);
        term *= half_x2 / (kf * kf);
        sum += term;
        if term <= 1e-16 * sum {
            break;
        }
    }
    sum
}

/// Modified Bessel function of the first kind `I_1(x)` computed via its convergent power series.
#[must_use]
pub fn bessel_i1(x: f64) -> f64 {
    let half_x2 = 0.25 * x * x;
    let mut term = 0.5 * x;
    let mut sum = term;
    for k in 1_u32..=60 {
        let kf = f64::from(k);
        term *= half_x2 / (kf * (kf + 1.0));
        sum += term;
        if term.abs() <= 1e-16 * sum.abs() {
            break;
        }
    }
    sum
}

/// Invert `r = I_1(κ) / I_0(κ)` for `r ∈ (0, 1)` by bisection to `1e-14` accuracy (§2.1, §3.1).
pub fn invert_von_mises_kappa(r: f64) -> Result<f64> {
    if !(0.0 < r && r < 1.0) {
        return Err(PaperError::InvalidDomain("coherence r must lie in (0, 1)"));
    }
    let mut lo = 0.0_f64;
    let mut hi = 1.0_f64;
    while bessel_i1(hi) / bessel_i0(hi) < r {
        hi *= 2.0;
        if hi > 1e6 {
            return Err(PaperError::InvalidDomain("r too close to 1 for inversion"));
        }
    }
    for _ in 0..100 {
        let mid = 0.5 * (lo + hi);
        let val = bessel_i1(mid) / bessel_i0(mid);
        if val < r {
            lo = mid;
        } else {
            hi = mid;
        }
        if hi - lo <= 1e-14 * (1.0 + mid) {
            break;
        }
    }
    Ok(0.5 * (lo + hi))
}

/// Single-module von Mises alignment window probability (§2.1, Eq. 2):
/// `p_1(ε, κ) = ∫_{-ε/2}^{ε/2} exp(κ cos θ) / (2π I_0(κ)) dθ`, evaluated by composite Simpson
/// quadrature with `2000` subintervals.
pub fn von_mises_p1(eps: f64, kappa: f64) -> Result<f64> {
    if !(0.0 < eps && eps <= 2.0 * core::f64::consts::PI) || kappa < 0.0 {
        return Err(PaperError::InvalidDomain(
            "eps must lie in (0, 2π] and kappa >= 0",
        ));
    }
    let half = 0.5 * eps;
    let n = 2000_usize;
    let h = half / (n as f64);
    let mut sum = (kappa * 1.0_f64).exp() + (kappa * half.cos()).exp();
    for i in 1..n {
        let theta = (i as f64) * h;
        let coeff = if i % 2 == 1 { 4.0 } else { 2.0 };
        sum += coeff * (kappa * theta.cos()).exp();
    }
    // Symmetric integral over [-eps/2, eps/2] = 2 * integral over [0, eps/2]
    let integral = 2.0 * (h / 3.0) * sum;
    Ok(integral / (2.0 * core::f64::consts::PI * bessel_i0(kappa)))
}

/// Real-exponent coherence time `τ_coh = (1 / λ) · p_1(ε, κ(r))^{-α(M - 1)}` in seconds
/// (§2.1 Eq. 4, §3.1 Table 1).
pub fn tau_coh_table1(m: u64, r: f64, eps: f64, lambda_attempt: f64, alpha: f64) -> Result<f64> {
    if m < 2 || lambda_attempt <= 0.0 || alpha <= 0.0 {
        return Err(PaperError::InvalidDomain(
            "require M >= 2, lambda_attempt > 0, alpha > 0",
        ));
    }
    let kappa = invert_von_mises_kappa(r)?;
    let p1 = von_mises_p1(eps, kappa)?;
    let exp = -alpha * ((m - 1) as f64);
    Ok((1.0 / lambda_attempt) * p1.powf(exp))
}
