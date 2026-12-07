//! Module 12: Synchrony as the primitive — coupled oscillators with internal degrees of
//! freedom, payoff projection to costly signalling (Modules 3, 5, 11), effective dimension
//! (participation ratio) under partial synchrony vs full phase-lock, voluntary coupling
//! vs imposed forcing (rebuilding Module 6), and mass-rally escalation.
//!
//! Mirrors `Unification.Anthro.PoliticalEconomy.SynchronyPrimitive`.
//! Natural frequency and internal-mode heterogeneity is natural variation, never noise.

use crate::{Error, Rational, Result};
use serde::{Deserialize, Serialize};
use std::f64::consts::TAU;

/// Input for exact rational Module 12 evaluation (matches Lean golden vectors).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SynchronyInput {
    /// Number of coupled oscillators `N >= 2`.
    pub n_oscillators: u64,
    /// Coupled multilevel budget `B > 0` (linked to Module 6).
    pub budget: Rational,
    /// Condition-alignment sensitivity `k >= 0` (linked to Module 6).
    pub sensitivity: Rational,
    /// Environmental condition parameter `theta in (0, 1)`.
    pub condition: Rational,
    /// Half-saturation coupling scale `K0 > 0`.
    pub half_sat: Rational,
    /// Voluntary mutual coupling strength `K >= 0`.
    pub coupling: Rational,
    /// Imposed external forcing amplitude `F >= 0`.
    pub forcing: Rational,
    /// Marginal entrainment cost of a well-matched (high-commitment) individual `cHigh > 0`.
    pub cost_high: Rational,
    /// Marginal entrainment cost of a mismatched (low-commitment) individual `cLow > cHigh`.
    pub cost_low: Rational,
}

/// Exact rational output for Module 12.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct SynchronyOutput {
    /// Effective coherence `r = (K + F) / (K0 + K + F)`.
    pub coherence: Rational,
    /// Effective dimension (participation ratio) `N / (1 + (N - 1) * r^2)`.
    pub effective_dim: Rational,
    /// Effective dimension at full phase-lock (`r = 1`, always `1`).
    pub full_lock_dim: Rational,
    /// Unique welfare-maximizing partial coherence `r* = (1 + 2 * k * (1 - theta)) / (2 * (1 + k))`.
    pub optimal_coherence: Rational,
    /// Finite interior optimal coupling `K* = K0 * r* / (1 - r*)`.
    pub optimal_coupling: Rational,
    /// Synchrony welfare `B^2 * (r * (1 - r) - k * ((1 - theta) - r)^2)`.
    pub welfare: Rational,
    /// Peak synchrony welfare at `r*`.
    pub optimal_welfare: Rational,
    /// Welfare at imposed full phase-lock `r = 1` (rebuilds Module 6 `a = 0` total rule).
    pub full_lock_welfare: Rational,
    /// Welfare at complete incoherence `r = 0` (rebuilds Module 6 `a = B` unconstrained agency).
    pub uncoupled_welfare: Rational,
    /// Projected signalling payoff for the well-matched type `B * r - cHigh * K`.
    pub projected_payoff_high: Rational,
    /// Projected signalling payoff for the mismatched type `B * r - cLow * K`.
    pub projected_payoff_low: Rational,
    /// Whether the projected payoff screens mismatched types (`payoff_high > 0 > payoff_low`).
    pub screens_mismatched: bool,
    /// Whether `coherence` lies in the positive-welfare good region (`welfare > 0`).
    pub in_good_region: bool,
    /// Whether effective dimension stays strictly above `1`.
    pub retains_high_dimension: bool,
    /// Whether total drive `K + F` has overshot the partial-synchrony optimum `K*`.
    pub overshot_optimum: bool,
}

/// Exact equicorrelation effective dimension `N / (1 + (N - 1) * r^2)`.
pub fn effective_dim(n_oscillators: u64, coherence: Rational) -> Result<Rational> {
    if n_oscillators == 0 {
        return Err(Error::InvalidDomain("require N >= 1 oscillators"));
    }
    let n = Rational::integer(i128::from(n_oscillators));
    let n_minus_1 = Rational::integer(i128::from(n_oscillators - 1));
    let r2 = coherence.checked_mul(coherence)?;
    let den = Rational::ONE.checked_add(n_minus_1.checked_mul(r2)?)?;
    n.checked_div(den)
}

/// Exact synchrony welfare `B^2 * (r * (1 - r) - k * ((1 - theta) - r)^2)`.
pub fn sync_welfare(
    budget: Rational,
    sensitivity: Rational,
    condition: Rational,
    coherence: Rational,
) -> Result<Rational> {
    let b2 = budget.checked_mul(budget)?;
    let one_minus_r = Rational::ONE.checked_sub(coherence)?;
    let prod = coherence.checked_mul(one_minus_r)?;
    let target_r = Rational::ONE.checked_sub(condition)?;
    let diff = target_r.checked_sub(coherence)?;
    let pen = sensitivity.checked_mul(diff.checked_mul(diff)?)?;
    b2.checked_mul(prod.checked_sub(pen)?)
}

/// Evaluate exact synchrony coherence, effective dimension, welfare, and signalling projection.
pub fn evaluate(i: SynchronyInput) -> Result<SynchronyOutput> {
    if i.n_oscillators < 2
        || i.budget <= Rational::ZERO
        || i.sensitivity < Rational::ZERO
        || i.condition <= Rational::ZERO
        || i.condition >= Rational::ONE
        || i.half_sat <= Rational::ZERO
        || i.coupling < Rational::ZERO
        || i.forcing < Rational::ZERO
        || i.cost_high <= Rational::ZERO
        || i.cost_low <= i.cost_high
    {
        return Err(Error::InvalidDomain("invalid synchrony primitive parameters"));
    }

    let drive = i.coupling.checked_add(i.forcing)?;
    let coherence = drive.checked_div(i.half_sat.checked_add(drive)?)?;
    let dim = effective_dim(i.n_oscillators, coherence)?;
    let full_lock_dim = effective_dim(i.n_oscillators, Rational::ONE)?;

    let two = Rational::integer(2);
    let one_minus_theta = Rational::ONE.checked_sub(i.condition)?;
    let opt_num = Rational::ONE.checked_add(
        two.checked_mul(i.sensitivity)?
            .checked_mul(one_minus_theta)?,
    )?;
    let opt_den = two.checked_mul(Rational::ONE.checked_add(i.sensitivity)?)?;
    let optimal_coherence = opt_num.checked_div(opt_den)?;
    let optimal_coupling = i
        .half_sat
        .checked_mul(optimal_coherence)?
        .checked_div(Rational::ONE.checked_sub(optimal_coherence)?)?;

    let welfare = sync_welfare(i.budget, i.sensitivity, i.condition, coherence)?;
    let optimal_welfare = sync_welfare(i.budget, i.sensitivity, i.condition, optimal_coherence)?;
    let full_lock_welfare = sync_welfare(i.budget, i.sensitivity, i.condition, Rational::ONE)?;
    let uncoupled_welfare = sync_welfare(i.budget, i.sensitivity, i.condition, Rational::ZERO)?;

    let benefit = i.budget.checked_mul(coherence)?;
    let projected_payoff_high = benefit.checked_sub(i.cost_high.checked_mul(i.coupling)?)?;
    let projected_payoff_low = benefit.checked_sub(i.cost_low.checked_mul(i.coupling)?)?;

    Ok(SynchronyOutput {
        coherence,
        effective_dim: dim,
        full_lock_dim,
        optimal_coherence,
        optimal_coupling,
        welfare,
        optimal_welfare,
        full_lock_welfare,
        uncoupled_welfare,
        projected_payoff_high,
        projected_payoff_low,
        screens_mismatched: projected_payoff_high > Rational::ZERO
            && projected_payoff_low < Rational::ZERO,
        in_good_region: welfare > Rational::ZERO,
        retains_high_dimension: dim > Rational::ONE,
        overshot_optimum: drive > optimal_coupling,
    })
}

/// Configuration for the deterministic N-oscillator coupled simulation with internal modes.
#[derive(Debug, Clone, Copy)]
pub struct OscillatorSimConfig {
    /// Number of individuals `N`.
    pub n_oscillators: usize,
    /// Number of internal degrees of freedom `d` per individual.
    pub internal_dims: usize,
    /// Mutual voluntary coupling `K`.
    pub coupling: f64,
    /// External forcing amplitude `F`.
    pub forcing: f64,
    /// External forcing target phase `psi`.
    pub target_phase: f64,
    /// Internal-mode relaxation rate `gamma`.
    pub internal_relax: f64,
    /// Half-saturation scale for external forcing enslavement of internal modes.
    pub forcing_lock_scale: f64,
    /// Integration time step `dt`.
    pub dt: f64,
    /// Number of transient burn-in steps.
    pub burn_in_steps: usize,
    /// Number of post-transient measurement steps.
    pub measure_steps: usize,
}

impl Default for OscillatorSimConfig {
    fn default() -> Self {
        Self {
            n_oscillators: 24,
            internal_dims: 3,
            coupling: 1.0,
            forcing: 0.0,
            target_phase: 0.0,
            internal_relax: 2.0,
            forcing_lock_scale: 1.5,
            dt: 0.05,
            burn_in_steps: 400,
            measure_steps: 240,
        }
    }
}

/// Summary metrics from simulating N coupled oscillators with internal state.
#[derive(Debug, Clone, Copy, Serialize)]
pub struct OscillatorSimResult {
    /// Time-averaged Kuramoto order parameter `r in [0, 1]`.
    pub order_parameter: f64,
    /// Participation ratio of the `N x N` pairwise phase cosine-correlation matrix.
    pub phase_pr: f64,
    /// Participation ratio across all `N * (1 + d)` individual phase + internal modes.
    pub full_state_pr: f64,
    /// Effective cooperation `B * r` (at `B = 10`).
    pub cooperation: f64,
    /// Synchrony welfare `B^2 * (r * (1 - r) - k * ((1 - theta) - r)^2)` (`B = 10, k = 2, theta = 0.5`).
    pub welfare: f64,
}

/// Participation ratio `(tr C)^2 / tr(C^2)` of a real symmetric covariance / correlation matrix.
fn participation_ratio_matrix(mat: &[f64], dim: usize) -> f64 {
    let mut trace = 0.0_f64;
    let mut frob_sq = 0.0_f64;
    for i in 0..dim {
        trace += mat[i * dim + i];
        for j in 0..dim {
            let v = mat[i * dim + j];
            frob_sq += v * v;
        }
    }
    if frob_sq <= 1e-18 {
        1.0
    } else {
        (trace * trace) / frob_sq
    }
}

/// Simulate N coupled oscillators with `d` internal degrees of freedom each via RK4.
///
/// Individual natural frequencies `omega_i` and internal frequencies `nu_{i,m}` are
/// deterministic and heterogeneous (natural variation, never noise).
pub fn simulate_oscillators(cfg: OscillatorSimConfig) -> OscillatorSimResult {
    let n = cfg.n_oscillators.max(2);
    let d = cfg.internal_dims.max(1);
    let n_f = n as f64;

    // Deterministic Lorentzian-quantile natural frequencies (Kuramoto 1975/1984 canonical
    // unimodal distribution with half-width gamma = 0.6, critical coupling K_c = 2*gamma = 1.2,
    // yielding a smooth continuous partial-synchrony transition r(K) = sqrt(1 - K_c / K)).
    let gamma = 0.6_f64;
    let mut omega = Vec::with_capacity(n);
    let mut theta = Vec::with_capacity(n);
    for i in 0..n {
        let u = ((i as f64) + 0.5) / n_f - 0.5;
        omega.push(gamma * (std::f64::consts::PI * u).tan());
        // Quasi-random deterministic initial phases around the circle (avoids exact splay symmetry).
        theta.push(TAU * (((i + 1) as f64) * 0.618_033_988_75).fract());
    }

    // Deterministic incommensurate internal frequencies and initial offsets per individual.
    let total_int = n * d;
    let mut nu = Vec::with_capacity(total_int);
    let mut phi = Vec::with_capacity(total_int);
    let mut internal = Vec::with_capacity(total_int);
    for i in 0..n {
        for m in 0..d {
            // Distinct frequencies across individuals and internal axes using golden-ratio spacing.
            let idx = (i * d + m + 1) as f64;
            let freq = 0.7 + 0.37 * (idx * 0.618_033_988_75).fract() * 4.0 + 0.45 * (m as f64);
            let offset = TAU * ((idx * 0.381_966_011_25).fract());
            nu.push(freq);
            phi.push(offset);
            internal.push(offset.cos());
        }
    }

    let alpha = if cfg.forcing <= 0.0 {
        0.0
    } else {
        cfg.forcing / (cfg.forcing_lock_scale + cfg.forcing)
    };

    let kuramoto_rhs = |th: &[f64], out: &mut [f64]| {
        // O(N) via complex order parameter Z = (1/N) sum exp(i th_j):
        // (1/N) sum_j sin(th_j - th_i) = sin(psi_mean - th_i) * R.
        let mut sum_c = 0.0_f64;
        let mut sum_s = 0.0_f64;
        for &a in th {
            sum_c += a.cos();
            sum_s += a.sin();
        }
        let mean_c = sum_c / n_f;
        let mean_s = sum_s / n_f;
        for i in 0..n {
            let ci = th[i].cos();
            let si = th[i].sin();
            let coupling_term = mean_s * ci - mean_c * si;
            out[i] = omega[i]
                + cfg.coupling * coupling_term
                + cfg.forcing * (cfg.target_phase - th[i]).sin();
        }
    };

    let mut k1 = vec![0.0_f64; n];
    let mut k2 = vec![0.0_f64; n];
    let mut k3 = vec![0.0_f64; n];
    let mut k4 = vec![0.0_f64; n];
    let mut tmp = vec![0.0_f64; n];

    let total_steps = cfg.burn_in_steps + cfg.measure_steps;
    let feat_dim = n * (1 + d);
    let mut samples: Vec<Vec<f64>> = Vec::with_capacity(cfg.measure_steps);
    let mut phase_corr = vec![0.0_f64; n * n];
    let mut r_sum = 0.0_f64;
    let mut t = 0.0_f64;

    for step in 0..total_steps {
        // RK4 step for phases theta.
        kuramoto_rhs(&theta, &mut k1);
        for i in 0..n {
            tmp[i] = theta[i] + 0.5 * cfg.dt * k1[i];
        }
        kuramoto_rhs(&tmp, &mut k2);
        for i in 0..n {
            tmp[i] = theta[i] + 0.5 * cfg.dt * k2[i];
        }
        kuramoto_rhs(&tmp, &mut k3);
        for i in 0..n {
            tmp[i] = theta[i] + cfg.dt * k3[i];
        }
        kuramoto_rhs(&tmp, &mut k4);
        for i in 0..n {
            theta[i] += (cfg.dt / 6.0) * (k1[i] + 2.0 * k2[i] + 2.0 * k3[i] + k4[i]);
        }

        // Exact exponential Euler update for each internal degree of freedom.
        let t_next = t + cfg.dt;
        let decay = (-cfg.internal_relax * cfg.dt).exp();
        for (i, &th_i) in theta.iter().enumerate() {
            let col_signal = th_i.cos();
            for m in 0..d {
                let idx = i * d + m;
                let own_drive = (nu[idx] * t_next + phi[idx]).cos();
                let target = (1.0 - alpha) * own_drive + alpha * col_signal;
                internal[idx] = decay * internal[idx] + (1.0 - decay) * target;
            }
        }
        t = t_next;

        if step >= cfg.burn_in_steps {
            let mut sum_c = 0.0_f64;
            let mut sum_s = 0.0_f64;
            for &a in &theta {
                sum_c += a.cos();
                sum_s += a.sin();
            }
            r_sum += (sum_c * sum_c + sum_s * sum_s).sqrt() / n_f;

            for i in 0..n {
                for j in 0..n {
                    phase_corr[i * n + j] += (theta[i] - theta[j]).cos();
                }
            }

            let mut row = Vec::with_capacity(feat_dim);
            for i in 0..n {
                row.push(theta[i].cos());
                for m in 0..d {
                    row.push(internal[i * d + m]);
                }
            }
            samples.push(row);
        }
    }

    let m_f = (cfg.measure_steps.max(1)) as f64;
    let order_parameter = r_sum / m_f;
    for entry in &mut phase_corr {
        *entry /= m_f;
    }
    let phase_pr = participation_ratio_matrix(&phase_corr, n);

    // Compute empirical covariance across the measurement window for full_state_pr.
    let mut means = vec![0.0_f64; feat_dim];
    for s in &samples {
        for k in 0..feat_dim {
            means[k] += s[k];
        }
    }
    for m in &mut means {
        *m /= m_f;
    }
    let mut cov = vec![0.0_f64; feat_dim * feat_dim];
    for s in &samples {
        for a in 0..feat_dim {
            let da = s[a] - means[a];
            for b in 0..feat_dim {
                cov[a * feat_dim + b] += da * (s[b] - means[b]);
            }
        }
    }
    for v in &mut cov {
        *v /= m_f;
    }
    let full_state_pr = participation_ratio_matrix(&cov, feat_dim);

    let budget = 10.0_f64;
    let sens = 2.0_f64;
    let theta_cond = 0.5_f64;
    let cooperation = budget * order_parameter;
    let welfare = budget
        * budget
        * (order_parameter * (1.0 - order_parameter)
            - sens * ((1.0 - theta_cond) - order_parameter).powi(2));

    OscillatorSimResult {
        order_parameter,
        phase_pr,
        full_state_pr,
        cooperation,
        welfare,
    }
}

/// One row of the Module 12 synchrony coupling and forcing sweep.
#[derive(Debug, Clone, Copy, Serialize)]
pub struct SynchronySweepRow {
    /// Regime label (`voluntary_coupling` or `imposed_forcing`).
    pub regime: &'static str,
    /// Mutual voluntary coupling `K`.
    pub coupling: f64,
    /// Imposed external forcing `F`.
    pub forcing: f64,
    /// Simulated Kuramoto order parameter `r`.
    pub order_parameter: f64,
    /// Simulated phase-matrix participation ratio.
    pub phase_pr: f64,
    /// Simulated full-state (phase + internal modes) participation ratio.
    pub full_state_pr: f64,
    /// Analytic equicorrelation participation ratio `N / (1 + (N - 1) * r^2)`.
    pub analytic_pr: f64,
    /// Simulated cooperation score `B * r`.
    pub cooperation: f64,
    /// Simulated synchrony welfare `B^2 * (r * (1 - r) - k * (0.5 - r)^2)`.
    pub welfare: f64,
}

/// Sweep voluntary coupling `K` (`F = 0`) and imposed external forcing `F` (`K = 1.0`)
/// over `N = 24` oscillators with `d = 3` internal degrees of freedom each.
pub fn sweep() -> Vec<SynchronySweepRow> {
    let mut rows = Vec::new();
    let n = 24_usize;
    let n_f = n as f64;

    // 1. Voluntary mutual coupling sweep (F = 0): K from 0.0 to 4.0 in steps of 0.25.
    for idx in 0..=16_u32 {
        let coupling = f64::from(idx) * 0.25;
        let sim = simulate_oscillators(OscillatorSimConfig {
            n_oscillators: n,
            coupling,
            forcing: 0.0,
            ..OscillatorSimConfig::default()
        });
        let analytic_pr = n_f / (1.0 + (n_f - 1.0) * sim.order_parameter * sim.order_parameter);
        rows.push(SynchronySweepRow {
            regime: "voluntary_coupling",
            coupling,
            forcing: 0.0,
            order_parameter: sim.order_parameter,
            phase_pr: sim.phase_pr,
            full_state_pr: sim.full_state_pr,
            analytic_pr,
            cooperation: sim.cooperation,
            welfare: sim.welfare,
        });
    }

    // 2. Imposed external forcing sweep (mass-rally escalation at K = 1.0): F from 0.0 to 8.0.
    for idx in 0..=16_u32 {
        let forcing = f64::from(idx) * 0.5;
        let sim = simulate_oscillators(OscillatorSimConfig {
            n_oscillators: n,
            coupling: 1.0,
            forcing,
            ..OscillatorSimConfig::default()
        });
        let analytic_pr = n_f / (1.0 + (n_f - 1.0) * sim.order_parameter * sim.order_parameter);
        rows.push(SynchronySweepRow {
            regime: "imposed_forcing",
            coupling: 1.0,
            forcing,
            order_parameter: sim.order_parameter,
            phase_pr: sim.phase_pr,
            full_state_pr: sim.full_state_pr,
            analytic_pr,
            cooperation: sim.cooperation,
            welfare: sim.welfare,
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
    fn exact_partial_sync_interior_optimum_and_full_lock_dim_one() {
        let input = SynchronyInput {
            n_oscillators: 10,
            budget: q(10, 1),
            sensitivity: q(2, 1),
            condition: q(1, 2),
            half_sat: q(2, 1),
            coupling: q(2, 1),
            forcing: Rational::ZERO,
            cost_high: q(1, 1),
            cost_low: q(4, 1),
        };
        let out = evaluate(input);
        assert!(out.is_ok());
        if let Ok(o) = out {
            assert_eq!(o.coherence, q(1, 2));
            assert_eq!(o.optimal_coherence, q(1, 2));
            assert_eq!(o.optimal_coupling, q(2, 1));
            assert_eq!(o.full_lock_dim, Rational::ONE);
            // 10 / (1 + 9 * 1/4) = 40/13 > 3.
            assert_eq!(o.effective_dim, q(40, 13));
            assert!(o.retains_high_dimension);
            assert!(o.in_good_region);
            assert!(o.screens_mismatched);
            assert_eq!(o.full_lock_welfare, q(-50, 1));
            assert_eq!(o.uncoupled_welfare, q(-50, 1));
            assert_eq!(o.welfare, q(25, 1));
        }
    }

    #[test]
    fn oscillator_simulation_partial_sync_vs_imposed_lock() {
        let uncoupled = simulate_oscillators(OscillatorSimConfig {
            coupling: 0.0,
            forcing: 0.0,
            ..OscillatorSimConfig::default()
        });
        let partial = simulate_oscillators(OscillatorSimConfig {
            coupling: 1.75,
            forcing: 0.0,
            ..OscillatorSimConfig::default()
        });
        let forced = simulate_oscillators(OscillatorSimConfig {
            coupling: 1.0,
            forcing: 12.0,
            ..OscillatorSimConfig::default()
        });

        // Partial synchrony raises cooperation over uncoupled while keeping PR well above 1.
        assert!(
            partial.order_parameter > uncoupled.order_parameter + 0.15,
            "partial r={} vs uncoupled r={}",
            partial.order_parameter,
            uncoupled.order_parameter
        );
        assert!(
            partial.order_parameter < 0.85,
            "partial r={}",
            partial.order_parameter
        );
        assert!(
            partial.full_state_pr > 5.0,
            "partial full_state_pr={}",
            partial.full_state_pr
        );
        assert!(
            partial.welfare > 0.0,
            "partial welfare={} at r={}",
            partial.welfare,
            partial.order_parameter
        );

        // Imposed strong forcing drives near full phase-lock, drops PR sharply, and turns welfare negative.
        assert!(forced.order_parameter > 0.92, "forced r={}", forced.order_parameter);
        assert!(forced.phase_pr < 1.35, "forced phase_pr={}", forced.phase_pr);
        assert!(forced.full_state_pr < partial.full_state_pr);
        assert!(forced.welfare < 0.0, "forced welfare={}", forced.welfare);
    }
}
