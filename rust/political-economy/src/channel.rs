//! Module 13: Channel saturation and faster-is-slower jamming — upstream entropy rate
//! `H >> C` forced through a shared low-capacity channel (overflow as apparent costly
//! signalling), Helbing–Farkas–Vicsek (2000) faster-is-slower escape-panic jam, and
//! multi-channel / multilevel throughput restoration without reducing upstream complexity.
//!
//! Mirrors `Unification.Anthro.PoliticalEconomy.ChannelSaturation`.

use crate::{Error, Rational, Result};
use serde::{Deserialize, Serialize};

/// Input for exact rational Module 13 evaluation (matches Lean golden vectors).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ChannelInput {
    /// Total upstream entropy rate `H > 0`.
    pub upstream_entropy: Rational,
    /// Single-channel Shannon capacity `C > 0`.
    pub channel_capacity: Rational,
    /// Critical threshold drive `uCrit > 0` where a single channel peaks at `C`.
    pub threshold_drive: Rational,
    /// Applied total upstream drive `U >= 0`.
    pub drive: Rational,
    /// Number of parallel channels `m >= 1` for the multi-channel fix.
    pub num_channels: u64,
}

/// Exact rational output for Module 13.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct ChannelOutput {
    /// Single-channel overflow `max(H - C, 0)`.
    pub single_overflow: Rational,
    /// Apparent signalling cost per channel unit `overflow / C`.
    pub excess_ratio: Rational,
    /// Fraction of upstream complexity dissipated `overflow / H`.
    pub dissipated_fraction: Rational,
    /// Single-channel effective throughput `2 * C * uCrit * U / (uCrit^2 + U^2)`.
    pub single_jam_throughput: Rational,
    /// Single-channel jammed / dissipated drive `U - single_jam_throughput`.
    pub single_jam_dissipated: Rational,
    /// Whether the single channel is in the faster-is-slower regime (`U > uCrit`).
    pub in_faster_is_slower: bool,
    /// Overflow after splitting across `m` parallel channels `max(H - m * C, 0)`.
    pub multi_overflow: Rational,
    /// Total effective throughput across `m` parallel channels at the same drive `U`.
    pub multi_jam_throughput: Rational,
    /// Throughput restored by adding channels `multi_jam_throughput - single_jam_throughput`.
    pub throughput_gain: Rational,
    /// Whether `m` channels strictly relieve the single-channel jam (`multi > single`).
    pub multi_relieves_jam: bool,
}

/// Exact overflow `max(H - C, 0)`.
pub fn overflow_rate(upstream_entropy: Rational, capacity: Rational) -> Result<Rational> {
    let diff = upstream_entropy.checked_sub(capacity)?;
    if diff > Rational::ZERO {
        Ok(diff)
    } else {
        Ok(Rational::ZERO)
    }
}

/// Exact single-channel jam throughput `2 * C * uCrit * u / (uCrit^2 + u^2)`.
pub fn jam_throughput(
    capacity: Rational,
    threshold_drive: Rational,
    drive: Rational,
) -> Result<Rational> {
    let two = Rational::integer(2);
    let num = two
        .checked_mul(capacity)?
        .checked_mul(threshold_drive)?
        .checked_mul(drive)?;
    let den = threshold_drive
        .checked_mul(threshold_drive)?
        .checked_add(drive.checked_mul(drive)?)?;
    num.checked_div(den)
}

/// Exact multi-channel throughput `m * jam_throughput(C, uCrit, U / m)`.
pub fn multi_channel_jam_throughput(
    capacity: Rational,
    threshold_drive: Rational,
    num_channels: u64,
    total_drive: Rational,
) -> Result<Rational> {
    if num_channels == 0 {
        return Err(Error::InvalidDomain("require num_channels >= 1"));
    }
    let m = Rational::integer(i128::from(num_channels));
    let per_channel_drive = total_drive.checked_div(m)?;
    m.checked_mul(jam_throughput(capacity, threshold_drive, per_channel_drive)?)
}

/// Evaluate exact channel overflow, faster-is-slower jam, and multi-channel relief.
pub fn evaluate(i: ChannelInput) -> Result<ChannelOutput> {
    if i.upstream_entropy <= Rational::ZERO
        || i.channel_capacity <= Rational::ZERO
        || i.threshold_drive <= Rational::ZERO
        || i.drive < Rational::ZERO
        || i.num_channels == 0
    {
        return Err(Error::InvalidDomain("invalid channel saturation parameters"));
    }

    let single_overflow = overflow_rate(i.upstream_entropy, i.channel_capacity)?;
    let excess_ratio = single_overflow.checked_div(i.channel_capacity)?;
    let dissipated_fraction = single_overflow.checked_div(i.upstream_entropy)?;

    let single_jam_throughput = jam_throughput(i.channel_capacity, i.threshold_drive, i.drive)?;
    let single_jam_dissipated = i.drive.checked_sub(single_jam_throughput)?;
    let in_faster_is_slower = i.drive > i.threshold_drive;

    let m_rat = Rational::integer(i128::from(i.num_channels));
    let multi_cap = m_rat.checked_mul(i.channel_capacity)?;
    let multi_overflow = overflow_rate(i.upstream_entropy, multi_cap)?;
    let multi_jam_throughput = multi_channel_jam_throughput(
        i.channel_capacity,
        i.threshold_drive,
        i.num_channels,
        i.drive,
    )?;
    let throughput_gain = multi_jam_throughput.checked_sub(single_jam_throughput)?;

    Ok(ChannelOutput {
        single_overflow,
        excess_ratio,
        dissipated_fraction,
        single_jam_throughput,
        single_jam_dissipated,
        in_faster_is_slower,
        multi_overflow,
        multi_jam_throughput,
        throughput_gain,
        multi_relieves_jam: multi_jam_throughput > single_jam_throughput,
    })
}

/// Configuration for the discrete-time exit-jam simulation (Helbing–Farkas–Vicsek 2000
/// faster-is-slower arching / congestion mechanics across `m` parallel exits).
#[derive(Debug, Clone, Copy)]
pub struct ExitJamConfig {
    /// Total upstream population `N` attempting to pass through the channel(s).
    pub n_agents: usize,
    /// Number of parallel exits / channels `m >= 1`.
    pub num_channels: usize,
    /// Single-exit peak service capacity `C` (agents per unit time at critical pressure).
    pub channel_capacity: f64,
    /// Critical pressure / drive `u_crit` per exit above which arching friction jams outflow.
    pub threshold_drive: f64,
    /// Total upstream push drive `U` across the population.
    pub total_drive: f64,
    /// Simulation time step `dt`.
    pub dt: f64,
    /// Maximum simulated time horizon `T_max`.
    pub max_time: f64,
}

impl Default for ExitJamConfig {
    fn default() -> Self {
        Self {
            n_agents: 120,
            num_channels: 1,
            channel_capacity: 4.0,
            threshold_drive: 4.0,
            total_drive: 4.0,
            dt: 0.05,
            max_time: 120.0,
        }
    }
}

/// Summary metrics from the discrete-time exit-jam simulation.
#[derive(Debug, Clone, Copy, Serialize)]
pub struct ExitJamResult {
    /// Realized average exit throughput (agents cleared per unit time).
    pub realized_throughput: f64,
    /// Time elapsed to clear the crowd (capped at `max_time` if jammed).
    pub evacuation_time: f64,
    /// Fraction of agents cleared within `max_time`.
    pub cleared_fraction: f64,
    /// Average queue congestion / arching pressure per exit.
    pub mean_pressure: f64,
    /// Total dissipated push energy `total_drive * evacuation_time - cleared_agents`.
    pub dissipated_energy: f64,
}

/// Simulate `N` heterogeneous agents pushing through `m` parallel exits under
/// arching-friction congestion (faster-is-slower when per-exit drive exceeds `u_crit`).
///
/// Agents carry deterministic heterogeneous urgency weights (natural variation, never
/// noise) and split across the `m` exits. Each exit services queued pressure `p` at
/// instantaneous outflow `2 * C * u_crit * p / (u_crit^2 + p^2)`, capturing free flow
/// below `u_crit` and granular arching slowdown above `u_crit`.
pub fn simulate_exit_jam(cfg: ExitJamConfig) -> ExitJamResult {
    let m = cfg.num_channels.max(1);
    let n = cfg.n_agents.max(1) as f64;
    let c = cfg.channel_capacity.max(1e-6);
    let uc = cfg.threshold_drive.max(1e-6);
    let dt = cfg.dt.max(1e-4);
    let steps = (cfg.max_time / dt).ceil() as usize;

    // Distribute agents across the m exits with slight deterministic variation.
    let mut queues = vec![0.0_f64; m];
    for i in 0..cfg.n_agents {
        queues[i % m] += 1.0;
    }

    let per_exit_drive = cfg.total_drive / (m as f64);
    let mut elapsed = 0.0_f64;
    let mut cleared = 0.0_f64;
    let mut pressure_sum = 0.0_f64;
    let mut active_steps = 0_usize;

    for _ in 0..steps {
        let remaining: f64 = queues.iter().sum();
        if remaining <= 1e-6 {
            break;
        }
        active_steps += 1;
        elapsed += dt;

        let mut step_pressure = 0.0_f64;
        for (idx, q) in queues.iter_mut().enumerate() {
            if *q <= 0.0 {
                continue;
            }
            // Local exit pressure rises with per-exit push drive and local crowd density,
            // modulated by small deterministic exit heterogeneity (+-3%).
            let het = 1.0 + 0.03 * (((idx as f64) * 1.7).sin());
            let pressure = (per_exit_drive * het).min(*q / dt);
            step_pressure += pressure;
            // Faster-is-slower arching outflow law.
            let outflow_rate = (2.0 * c * uc * pressure) / (uc * uc + pressure * pressure);
            let exited = (outflow_rate * dt).min(*q);
            *q -= exited;
            cleared += exited;
        }
        pressure_sum += step_pressure / (m as f64);
    }

    let evacuation_time = elapsed.max(dt);
    let realized_throughput = cleared / evacuation_time;
    let mean_pressure = if active_steps > 0 {
        pressure_sum / (active_steps as f64)
    } else {
        0.0
    };
    let dissipated_energy = (cfg.total_drive * evacuation_time - cleared).max(0.0);

    ExitJamResult {
        realized_throughput,
        evacuation_time,
        cleared_fraction: (cleared / n).min(1.0),
        mean_pressure,
        dissipated_energy,
    }
}

/// One row of the Module 13 channel-saturation and multi-channel sweep.
#[derive(Debug, Clone, Copy, Serialize)]
pub struct ChannelSweepRow {
    /// Number of parallel channels `m in {1, 2, 4}`.
    pub num_channels: u64,
    /// Applied total upstream drive `U`.
    pub drive: f64,
    /// Analytic throughput `m * 2 * C * uCrit * (U/m) / (uCrit^2 + (U/m)^2)`.
    pub analytic_throughput: f64,
    /// Simulated exit-jam realized throughput.
    pub sim_throughput: f64,
    /// Simulated evacuation time for `N = 120` agents.
    pub evacuation_time: f64,
    /// Analytic overflow `max(H - m * C, 0)` at `H = drive`.
    pub overflow: f64,
    /// Apparent signalling cost per channel unit `overflow / (m * C)`.
    pub apparent_cost_ratio: f64,
    /// Whether this channel count is jammed (`U / m > uCrit`).
    pub jammed: bool,
}

/// Sweep upstream drive `U in [1.0, 20.0]` across `m in {1, 2, 4}` parallel channels
/// (`C = 4.0`, `uCrit = 4.0`), reporting both analytic and simulated exit-jam curves.
pub fn sweep() -> Vec<ChannelSweepRow> {
    let c = 4.0_f64;
    let uc = 4.0_f64;
    let mut rows = Vec::new();
    for m in [1_u64, 2, 4] {
        let m_f = m as f64;
        for step in 1..=20_u32 {
            let drive = f64::from(step);
            let u_per = drive / m_f;
            let analytic_throughput = m_f * (2.0 * c * uc * u_per) / (uc * uc + u_per * u_per);
            let sim = simulate_exit_jam(ExitJamConfig {
                n_agents: 120,
                num_channels: m as usize,
                channel_capacity: c,
                threshold_drive: uc,
                total_drive: drive,
                ..ExitJamConfig::default()
            });
            let total_cap = m_f * c;
            let overflow = (drive - total_cap).max(0.0);
            rows.push(ChannelSweepRow {
                num_channels: m,
                drive,
                analytic_throughput,
                sim_throughput: sim.realized_throughput,
                evacuation_time: sim.evacuation_time,
                overflow,
                apparent_cost_ratio: overflow / total_cap,
                jammed: u_per > uc,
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
    fn exact_overflow_jam_and_multichannel_relief() {
        // C = 4, uCrit = 4, H = 16, U = 12 (jammed on 1 channel), m = 4 channels.
        let input = ChannelInput {
            upstream_entropy: q(16, 1),
            channel_capacity: q(4, 1),
            threshold_drive: q(4, 1),
            drive: q(12, 1),
            num_channels: 4,
        };
        let out = evaluate(input);
        assert!(out.is_ok());
        if let Ok(o) = out {
            assert_eq!(o.single_overflow, q(12, 1));
            assert_eq!(o.excess_ratio, q(3, 1)); // H/C - 1 = 16/4 - 1 = 3.
            assert_eq!(o.dissipated_fraction, q(3, 4));
            assert!(o.in_faster_is_slower);
            // Single channel: 2 * 4 * 4 * 12 / (16 + 144) = 384 / 160 = 12 / 5 = 2.4 < 4.
            assert_eq!(o.single_jam_throughput, q(12, 5));
            // 4 channels: per-channel drive = 3, T = 4 * (2*4*4*3 / (16+9)) = 384 / 25 = 15.36.
            assert_eq!(o.multi_overflow, Rational::ZERO);
            assert_eq!(o.multi_jam_throughput, q(384, 25));
            assert!(o.multi_relieves_jam);
        }
    }

    #[test]
    fn simulated_escape_panic_faster_is_slower_and_multi_exit_fix() {
        let optimal_single = simulate_exit_jam(ExitJamConfig {
            num_channels: 1,
            total_drive: 4.0,
            ..ExitJamConfig::default()
        });
        let panicked_single = simulate_exit_jam(ExitJamConfig {
            num_channels: 1,
            total_drive: 16.0,
            ..ExitJamConfig::default()
        });
        let multi_exit_same_drive = simulate_exit_jam(ExitJamConfig {
            num_channels: 4,
            total_drive: 16.0,
            ..ExitJamConfig::default()
        });

        // Faster-is-slower: quadrupling push drive slows single-exit evacuation dramatically.
        assert!(panicked_single.realized_throughput < optimal_single.realized_throughput * 0.6);
        assert!(panicked_single.evacuation_time > optimal_single.evacuation_time * 1.5);

        // Multi-channel fix: 4 exits at the exact same panic drive 16.0 clear the crowd ~8x faster.
        assert!(multi_exit_same_drive.realized_throughput > panicked_single.realized_throughput * 5.0);
        assert!(multi_exit_same_drive.evacuation_time < optimal_single.evacuation_time * 0.4);
    }
}
