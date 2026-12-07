//! BioSystems 2 (2025) — Timing Inaccessibility and the Projection Bound
//! (`doi:10.1016/j.biosystems.2025.105632`).
//!
//! Exact rational (`ℚ`) mirrors of `Published.MaxwellTiming` plus floating-point evaluators
//! for Lemma 2.1 (Temporal Registration Bound, Stirling, `M = 10`), Theorem 3.1 (Master
//! Projection Bound and §6.7 refutation), §4.2 neural path degeneracy, Appendix A.1–A.3
//! sensitivity tables, and Appendix C ISPC non-PSD witness.

use crate::error::{PaperError, Result};
use crate::rational::Rational;

/// Exact factorial `n!` for `n <= 20` (fits cleanly in `u128` / `i128`).
pub fn factorial_i128(n: u32) -> Result<i128> {
    let mut acc: i128 = 1;
    for k in 2..=n {
        acc = acc.checked_mul(i128::from(k)).ok_or(PaperError::Overflow)?;
    }
    Ok(acc)
}

/// Exact rational multinomial count `M! / ∏ m_j!` (Lemma 2.1, Eq. 2.3).
pub fn multinom_count_q(class_sizes: &[u32]) -> Result<Rational> {
    let total: u32 = class_sizes
        .iter()
        .try_fold(0_u32, |acc, &x| acc.checked_add(x))
        .ok_or(PaperError::Overflow)?;
    let num = factorial_i128(total)?;
    let mut den: i128 = 1;
    for &m in class_sizes {
        let fm = factorial_i128(m)?;
        den = den.checked_mul(fm).ok_or(PaperError::Overflow)?;
    }
    Rational::new(num, den)
}

/// Exact rational path-degeneracy exponent factor `ΔD_eff / κ` (§4.1–4.2, Table A.1).
pub fn degeneracy_exponent_factor_q(delta_deff: Rational, kappa: Rational) -> Result<Rational> {
    delta_deff.checked_div(kappa)
}

/// Exact rational refinement ratio `Δt_coarse / Δt_fine` (§4.2, Eq. 4.3).
pub fn refinement_ratio_q(dt_coarse: Rational, dt_fine: Rational) -> Result<Rational> {
    dt_coarse.checked_div(dt_fine)
}

/// Exact rational quadratic form `xᵀ W x` for the 4-channel, 2-sample ISPC non-PSD witness
/// (Appendix C audit refutation: `W_{ij} = |(1 + z_i conj z_j)/2|` has `xᵀ W x = -26/25 < 0`).
pub fn ispc_witness_quad_form_q() -> Result<Rational> {
    let one = Rational::ONE;
    let zero = Rational::ZERO;
    let r4_5 = Rational::new(4, 5)?;
    let r3_5 = Rational::new(3, 5)?;
    let r7_25 = Rational::new(7, 25)?;
    let w = [
        [one, r4_5, r4_5, zero],
        [r4_5, one, r7_25, r3_5],
        [r4_5, r7_25, one, r3_5],
        [zero, r3_5, r3_5, one],
    ];
    let x = [
        Rational::from_int(-1),
        Rational::ONE,
        Rational::ONE,
        Rational::from_int(-1),
    ];
    let mut total = Rational::ZERO;
    for i in 0..4 {
        for j in 0..4 {
            let term = x[i].checked_mul(w[i][j])?.checked_mul(x[j])?;
            total = total.checked_add(term)?;
        }
    }
    Ok(total)
}

/// Exact rational Appendix A.1 protein-folding printed-sum endpoints (`(54, 214)` vs published
/// `42–94`, confirming the double-counting audit discrepancy).
pub fn appendix_a1_endpoints_q() -> Result<(Rational, Rational)> {
    let low = Rational::new(20, 10)?
        .checked_mul(Rational::from_int(6))?
        .checked_add(Rational::from_int(42))?;
    let high = Rational::new(50, 5)?
        .checked_mul(Rational::from_int(12))?
        .checked_add(Rational::from_int(94))?;
    Ok((low, high))
}

/// Exact base-2 logarithm of `M!` (`log₂(M!)`) for the Temporal Registration Bound (Lemma 2.1).
pub fn trb_log2_factorial(m: u32) -> Result<f64> {
    let mut sum = 0.0_f64;
    for k in 2..=m {
        sum += f64::from(k).log2();
    }
    Ok(sum)
}

/// Real Stirling lower bound `M log₂ M - M log₂ e` (§2.1, Main Results Box).
pub fn stirling_log2_lower(m: u32) -> Result<f64> {
    if m == 0 {
        return Err(PaperError::InvalidDomain("M must be at least 1"));
    }
    let mf = f64::from(m);
    Ok(mf * mf.log2() - mf * core::f64::consts::LOG2_E)
}

/// Uniform-order ideal-reset energy `k_B T ln 2 · log₂(M!)` in Joules (Lemma 2.1, Eq. 2.2).
pub fn trb_uniform_reset_energy(m: u32, temp_k: f64) -> Result<f64> {
    if temp_k <= 0.0 {
        return Err(PaperError::InvalidDomain("temperature must be positive"));
    }
    const K_B: f64 = 1.380_649e-23;
    let bits = trb_log2_factorial(m)?;
    Ok(K_B * temp_k * core::f64::consts::LN_2 * bits)
}

/// Shannon entropy `H(p) = -∑ p_i ln p_i` in nats for a finite probability slice (Theorem 3.1).
pub fn shannon_entropy_nats(probs: &[f64]) -> Result<f64> {
    if probs.is_empty() {
        return Err(PaperError::InvalidDomain("empty distribution"));
    }
    let mut sum = 0.0_f64;
    let mut h = 0.0_f64;
    for &p in probs {
        if p < 0.0 {
            return Err(PaperError::InvalidDomain("negative probability"));
        }
        sum += p;
        if p > 0.0 {
            h -= p * p.ln();
        }
    }
    if (sum - 1.0).abs() > 1e-12 {
        return Err(PaperError::InvalidDomain("probabilities must sum to 1"));
    }
    Ok(h)
}

/// KL divergence `KL(p ‖ U) = ln N - H(p)` to the uniform distribution on `N = probs.len()` cells
/// (Theorem 3.1, Eq. 3.2).
pub fn kl_to_uniform_nats(probs: &[f64]) -> Result<f64> {
    let h = shannon_entropy_nats(probs)?;
    Ok((probs.len() as f64).ln() - h)
}

/// Master Projection Bound entropy drop in nats (Theorem 3.1, Eq. 3.2):
/// `ln(N_pre / N_post) - KL(p_pre ‖ U_pre) + KL(p_post ‖ U_post)`.
pub fn projection_bound_nats(p_pre: &[f64], p_post: &[f64]) -> Result<f64> {
    let kl_pre = kl_to_uniform_nats(p_pre)?;
    let kl_post = kl_to_uniform_nats(p_post)?;
    let geom = ((p_pre.len() as f64) / (p_post.len() as f64)).ln();
    Ok(geom - kl_pre + kl_post)
}

/// Base-10 log path degeneracy `log₁₀ Ω = (ΔD_eff / κ) log₁₀(ratio)` (§4.1–4.2, Table A.1).
pub fn log10_path_degeneracy(delta_deff: f64, kappa: f64, ratio: f64) -> Result<f64> {
    if kappa <= 0.0 || ratio <= 0.0 {
        return Err(PaperError::InvalidDomain(
            "kappa and ratio must be positive",
        ));
    }
    Ok((delta_deff / kappa) * ratio.log10())
}
