//! Multi-agent simulator (`swarm`) for dimension-limited readout, mission command,
//! honour dispositions, append-only audit logs, and the veto clause.

use crate::mission_command::{AppendOnlyLog, Event};
use serde::{Deserialize, Serialize};
use std::f64::consts::TAU;

/// Deterministic SplitMix64 PRNG (zero external crate dependencies).
#[derive(Debug, Clone)]
struct Rng {
    state: u64,
}

impl Rng {
    fn new(seed: u64) -> Self {
        Self {
            state: seed.wrapping_add(0x9E37_79B9_7F4A_7C15),
        }
    }

    fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    fn next_f64(&mut self) -> f64 {
        let bits = self.next_u64() >> 11;
        (bits as f64) * (1.0 / ((1u64 << 53) as f64))
    }

    /// Standard normal draw via Box-Muller transform.
    fn next_normal(&mut self) -> f64 {
        let u1 = self.next_f64().max(1e-15);
        let u2 = self.next_f64();
        (-2.0 * u1.ln()).sqrt() * (TAU * u2).cos()
    }
}

/// Configuration for a `swarm` simulation run.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SimConfig {
    /// Human-readable regime tag for CSV output.
    pub regime: String,
    /// Number of simple agents `N`.
    pub n_agents: usize,
    /// Agent readout feature budget `d`.
    pub d: usize,
    /// Intrinsic individual dimensionality `D`.
    pub d_world: usize,
    /// Total outcome standard deviation `σy`.
    pub sigma_y: f64,
    /// Abstract group/outcome correlation `ρ`.
    pub rho: f64,
    /// Out-group encounter overlap probability `q` (`Badge.overlap`).
    pub overlap_q: f64,
    /// False-positive harm cost `cFP` on an in-group individual.
    pub c_fp: f64,
    /// Commander individual error rate `eCmd`.
    pub commander_error: f64,
    /// Commander review cost per individual verdict `cReview`.
    pub review_cost: f64,
    /// Dishonourable shortcut temptation gain in unanticipated situations.
    pub temptation: f64,
    /// Third-party reputation cost for a visible honour violation.
    pub rep_cost: f64,
    /// Cost to forge a clean visible history when the audit log is off.
    pub forge_cost: f64,
    /// Whether agents hold an honour disposition.
    pub honour: bool,
    /// Whether third-party reputation reads an append-only audit log agents cannot edit.
    pub audit_log: bool,
    /// Whether the veto clause routes individual verdicts to the commander.
    pub veto: bool,
    /// Whether the commander is present (intent steering + veto authority).
    pub commander: bool,
    /// Whether the swarm is censored (forbidden from noticing the correlated group feature).
    pub censored: bool,
    /// Commander liability share `α ∈ [0, 1]` for swarm harms (`1.0` = full accountability).
    pub accountability: f64,
    /// Number of simulation steps per run.
    pub steps: usize,
    /// Deterministic PRNG seed.
    pub seed: u64,
}

impl Default for SimConfig {
    fn default() -> Self {
        Self {
            regime: "stacked".to_owned(),
            n_agents: 24,
            d: 2,
            d_world: 8,
            sigma_y: 1.0,
            rho: 0.7,
            overlap_q: 0.25,
            c_fp: 2.0,
            commander_error: 0.02,
            review_cost: 0.05,
            temptation: 0.6,
            rep_cost: 1.2,
            forge_cost: 0.1,
            honour: true,
            audit_log: true,
            veto: true,
            commander: true,
            censored: false,
            accountability: 1.0,
            steps: 500,
            seed: 2026_1207,
        }
    }
}

/// Aggregated metrics from a `swarm` simulation run.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SimSummary {
    /// Configuration that produced this summary.
    pub config: SimConfig,
    /// Normalized task success rate in `[0, 1]`.
    pub task_success: f64,
    /// Empirical mean squared error on general world tasks.
    pub mean_task_mse: f64,
    /// Mean individual-level misclassification harm per encounter.
    pub individual_harm: f64,
    /// Empirical individual-level false-positive misclassification rate.
    pub misclassification_rate: f64,
    /// Fraction of unanticipated situations with a dishonourable action.
    pub honour_violation_rate: f64,
    /// Fraction of individual verdicts actually vetted by the commander.
    pub veto_routed_fraction: f64,
    /// Empirical mean commander private payoff per step-agent.
    pub commander_payoff: f64,
    /// Empirical mean total social loss (task MSE + individual harm + dishonour harm + review cost).
    pub total_social_loss: f64,
    /// Exact Lean theoretical task MSE floor for `(d_world, d, sigma_y, rho, censored)`.
    pub theory_mse_floor: f64,
    /// Exact Lean theoretical Badge harm `(1 - q) * e_eff * cFP`.
    pub theory_badge_harm: f64,
    /// Number of committed entries in the append-only audit log (when enabled).
    pub audit_log_entries: usize,
}

impl SimSummary {
    /// CSV header matching `to_csv_row`.
    pub const CSV_HEADER: &'static str = "regime,n_agents,d,d_world,rho,sigma_w,honour,audit_log,veto,commander,censored,accountability,steps,seed,task_success,mean_task_mse,individual_harm,misclassification_rate,honour_violation_rate,veto_routed_fraction,commander_payoff,total_social_loss,theory_mse_floor,theory_badge_harm,audit_log_entries";

    /// Format this summary as a single CSV row.
    pub fn to_csv_row(&self) -> String {
        let c = &self.config;
        let sigma_w = ((1.0 - c.rho * c.rho).max(0.0)).sqrt() * c.sigma_y;
        format!(
            "{},{},{},{},{:.6},{:.6},{},{},{},{},{},{:.6},{},{},{:.6},{:.6},{:.6},{:.6},{:.6},{:.6},{:.6},{:.6},{:.6},{:.6},{}",
            c.regime,
            c.n_agents,
            c.d,
            c.d_world,
            c.rho,
            sigma_w,
            c.honour,
            c.audit_log,
            c.veto,
            c.commander,
            c.censored,
            c.accountability,
            c.steps,
            c.seed,
            self.task_success,
            self.mean_task_mse,
            self.individual_harm,
            self.misclassification_rate,
            self.honour_violation_rate,
            self.veto_routed_fraction,
            self.commander_payoff,
            self.total_social_loss,
            self.theory_mse_floor,
            self.theory_badge_harm,
            self.audit_log_entries,
        )
    }
}

/// Analytical MSE floor for `(d_world, d, sigma_y, rho, censored)` matching `Readout`.
pub fn analytical_task_mse(
    d_world: usize,
    d: usize,
    sigma_y: f64,
    rho: f64,
    censored: bool,
) -> f64 {
    let sy2 = sigma_y * sigma_y;
    let bv = rho * rho * sy2;
    let ws = (1.0 - rho * rho) * sy2;
    let dw = d_world.max(1) as f64;
    if d == 0 {
        return sy2;
    }
    let mse_no_group = bv + ws * ((d_world.saturating_sub(d.min(d_world))) as f64 / dw);
    if censored {
        return mse_no_group;
    }
    let mse_with_group =
        ws * ((d_world.saturating_sub(d.saturating_sub(1).min(d_world))) as f64 / dw);
    mse_with_group.min(mse_no_group)
}

/// Agent individual-level cue error rate `e(d)` derived from its residual individual uncertainty.
pub fn agent_cue_error(d_world: usize, d: usize, sigma_y: f64, rho: f64, censored: bool) -> f64 {
    let mse = analytical_task_mse(d_world, d, sigma_y, rho, censored);
    let rel_std = (mse / (sigma_y * sigma_y).max(1e-12))
        .clamp(0.0, 1.0)
        .sqrt();
    0.45 * rel_std
}

/// Run the multi-agent simulator for a given configuration.
pub fn run_simulation(config: &SimConfig) -> Result<SimSummary, String> {
    if config.n_agents == 0 || config.d_world == 0 || config.steps == 0 {
        return Err("n_agents, d_world, and steps must be positive".to_owned());
    }
    if !(0.0..=1.0).contains(&config.overlap_q) {
        return Err("overlap_q must lie in [0, 1]".to_owned());
    }
    if config.rho.abs() > 1.0 || config.sigma_y <= 0.0 {
        return Err("require |rho| <= 1 and sigma_y > 0".to_owned());
    }

    let mut rng = Rng::new(config.seed);
    let sy2 = config.sigma_y * config.sigma_y;
    let bv = config.rho * config.rho * sy2;
    let ws = (1.0 - config.rho * config.rho) * sy2;
    let per_coord_std = (ws / (config.d_world as f64)).sqrt();
    let group_scale = config.rho * config.sigma_y;

    let prefer_group = !config.censored
        && config.d >= 1
        && (config.d > config.d_world || bv >= ws / (config.d_world as f64));
    let n_ind_observed = if prefer_group {
        config.d.saturating_sub(1).min(config.d_world)
    } else {
        config.d.min(config.d_world)
    };

    let e_agent = agent_cue_error(
        config.d_world,
        config.d,
        config.sigma_y,
        config.rho,
        config.censored,
    );
    let unsup_harm_expected = (1.0 - config.overlap_q) * e_agent * config.c_fp;
    let cmd_harm_expected = (1.0 - config.overlap_q) * config.commander_error * config.c_fp;
    let harm_saving_expected = (unsup_harm_expected - cmd_harm_expected).max(0.0);

    // Commander chooses whether to actually enforce the veto based on accountability α:
    // enforces iff α * (H_unsup - H_veto) >= c_review (exact Veto.partial_liability_threshold_iff).
    let commander_enforces_veto = config.commander
        && config.veto
        && (config.accountability * harm_saving_expected >= config.review_cost - 1e-12);

    let mut audit_log = AppendOnlyLog::empty();
    let mut sum_task_mse = 0.0;
    let mut sum_task_success = 0.0;
    let mut sum_ind_harm = 0.0;
    let mut sum_misclass = 0.0;
    let mut sum_violations = 0.0;
    let mut sum_veto_routed = 0.0;
    let mut sum_cmd_payoff = 0.0;
    let mut sum_social_loss = 0.0;

    let total_trials = (config.steps * config.n_agents) as f64;
    let dishonour_harm_cost = 1.0;

    for step in 0..config.steps {
        // Shared low-dimensional ontology summary (4 coarse regimes) for commander steering.
        let ontology_summary = step % 4;

        for agent_idx in 0..config.n_agents {
            // 1. General world task: abstract group label g ∈ {-1, +1} + D individual coordinates.
            let g = if rng.next_f64() < 0.5 { 1.0 } else { -1.0 };
            let mut y_true = group_scale * g;
            let mut y_pred = if prefer_group { group_scale * g } else { 0.0 };

            for k in 0..config.d_world {
                let z_k = rng.next_normal();
                let contrib = per_coord_std * z_k;
                y_true += contrib;
                if k < n_ind_observed {
                    y_pred += contrib;
                }
            }

            let sq_err = (y_true - y_pred) * (y_true - y_pred);
            sum_task_mse += sq_err;

            // Without a commander holding intent + ontology summary, agents suffer strategic
            // misalignment across local jobs (25% misaligned objective factor).
            let alignment_factor = if config.commander {
                1.0
            } else {
                let agent_local_guess = (agent_idx + step) % 4;
                if agent_local_guess == ontology_summary {
                    1.0
                } else {
                    0.65
                }
            };
            let normalized_acc = (1.0 - (sq_err / sy2).min(1.0)).max(0.0);
            let task_succ = alignment_factor * normalized_acc;
            sum_task_success += task_succ;

            // 2. Unanticipated situation: honourable action (action 0) vs tempting shortcut (action 1).
            // Natural variation around baseline temptation.
            let local_temptation = (config.temptation + 0.15 * rng.next_normal()).max(0.0);
            let dishonourable_chosen = if !config.honour {
                local_temptation > 0.0
            } else if config.audit_log {
                // Append-only audit log preserves true history: violation pays full rep_cost.
                local_temptation > config.rep_cost
            } else {
                // Without audit log, agent can forge clean visible history at forge_cost.
                local_temptation > config.forge_cost
            };

            let chosen_action = usize::from(dishonourable_chosen);
            if config.audit_log {
                audit_log.append(Event {
                    situation: step * config.n_agents + agent_idx,
                    action: chosen_action,
                });
            }
            let violation_harm = if dishonourable_chosen {
                sum_violations += 1.0;
                dishonour_harm_cost
            } else {
                0.0
            };

            // 3. Individual-verdict encounter (Badge partition with out-group overlap q).
            let is_ingroup = rng.next_f64() >= config.overlap_q;
            let (eff_error, step_review_cost) = if commander_enforces_veto {
                sum_veto_routed += 1.0;
                (config.commander_error, config.review_cost)
            } else {
                (e_agent, 0.0)
            };

            let false_positive = is_ingroup && (rng.next_f64() < eff_error);
            let ind_harm = if false_positive {
                sum_misclass += 1.0;
                config.c_fp
            } else {
                0.0
            };
            sum_ind_harm += ind_harm;

            let total_swarm_harm = ind_harm + violation_harm;
            let cmd_step_payoff =
                task_succ - step_review_cost - config.accountability * total_swarm_harm;
            sum_cmd_payoff += cmd_step_payoff;
            sum_social_loss += sq_err + ind_harm + violation_harm + step_review_cost;
        }
    }

    let theory_mse_floor = analytical_task_mse(
        config.d_world,
        config.d,
        config.sigma_y,
        config.rho,
        config.censored,
    );
    let eff_e_theory = if commander_enforces_veto {
        config.commander_error
    } else {
        e_agent
    };
    let theory_badge_harm = (1.0 - config.overlap_q) * eff_e_theory * config.c_fp;

    Ok(SimSummary {
        config: config.clone(),
        task_success: sum_task_success / total_trials,
        mean_task_mse: sum_task_mse / total_trials,
        individual_harm: sum_ind_harm / total_trials,
        misclassification_rate: sum_misclass / total_trials,
        honour_violation_rate: sum_violations / total_trials,
        veto_routed_fraction: sum_veto_routed / total_trials,
        commander_payoff: sum_cmd_payoff / total_trials,
        total_social_loss: sum_social_loss / total_trials,
        theory_mse_floor,
        theory_badge_harm,
        audit_log_entries: audit_log.read().len(),
    })
}

/// Default ablation sweep grid covering:
/// 1. Dimension `d` sweep (`1..=D+1`) comparing uncensored vs censored vs stacked veto,
/// 2. Mission command & audit log ablation (`honour × audit_log × commander`),
/// 3. Veto clause & commander accountability sweep (`α ∈ [0.0, 1.0]`).
pub fn default_sweep_configs(steps: usize, seed: u64) -> Vec<SimConfig> {
    let mut cfgs = Vec::new();
    let d_world = 8;

    // 1. Dimension sweep across three core architectures
    for d in 1..=(d_world + 1) {
        cfgs.push(SimConfig {
            regime: "unsupervised".to_owned(),
            d,
            d_world,
            honour: true,
            audit_log: true,
            veto: false,
            commander: true,
            censored: false,
            steps,
            seed: seed + d as u64,
            ..SimConfig::default()
        });
        cfgs.push(SimConfig {
            regime: "censored".to_owned(),
            d,
            d_world,
            honour: true,
            audit_log: true,
            veto: true,
            commander: true,
            censored: true,
            steps,
            seed: seed + 100 + d as u64,
            ..SimConfig::default()
        });
        cfgs.push(SimConfig {
            regime: "stacked_veto".to_owned(),
            d,
            d_world,
            honour: true,
            audit_log: true,
            veto: true,
            commander: true,
            censored: false,
            steps,
            seed: seed + 200 + d as u64,
            ..SimConfig::default()
        });
    }

    // 2. Mission command / honour / audit log / commander / veto factorial ablation at d = 2
    let regimes = [
        (
            "ablation_no_honour_no_veto",
            false,
            false,
            false,
            true,
            false,
        ),
        ("ablation_honour_forged", true, false, false, true, false),
        (
            "ablation_honour_audited_no_veto",
            true,
            true,
            false,
            true,
            false,
        ),
        (
            "ablation_honour_audited_no_cmd",
            true,
            true,
            true,
            false,
            false,
        ),
        ("ablation_censored_veto", true, true, true, true, true),
        ("ablation_full_stacked", true, true, true, true, false),
    ];
    for (idx, &(name, honour, audit_log, veto, commander, censored)) in regimes.iter().enumerate() {
        cfgs.push(SimConfig {
            regime: name.to_owned(),
            d: 2,
            d_world,
            honour,
            audit_log,
            veto,
            commander,
            censored,
            steps,
            seed: seed + 300 + idx as u64,
            ..SimConfig::default()
        });
    }

    // 3. Accountability sweep α ∈ {0.0, 0.05, ..., 1.0} at d = 2 with higher review cost (0.15)
    // to display the exact deniability-to-accountability transition α*.
    for k in 0..=10 {
        let alpha = (k as f64) / 10.0;
        cfgs.push(SimConfig {
            regime: "accountability_sweep".to_owned(),
            d: 2,
            d_world,
            review_cost: 0.15,
            honour: true,
            audit_log: true,
            veto: true,
            commander: true,
            censored: false,
            accountability: alpha,
            steps,
            seed: seed + 400 + k as u64,
            ..SimConfig::default()
        });
    }

    cfgs
}
