//! Exact Rust mirror of `Unification.Anthro.Swarm.Veto`.

use crate::rational::Rat;
use crate::readout::{mse_no_group, readout_error_floor};
use serde::{Deserialize, Serialize};

/// Partition of decisions into general world tasks and individual verdicts (`Veto.ActionKind`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum ActionKind {
    /// Non-individual world task executed freely by swarm agents.
    General,
    /// Verdict about an individual routed to the commander under the veto clause.
    IndividualVerdict,
}

/// Decision executor layer (`Veto.Executor`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum Executor {
    /// Swarm agent.
    Agent,
    /// Commander.
    Commander,
}

/// The veto clause router (`Veto.vetoRouter`).
pub const fn veto_router(kind: ActionKind) -> Executor {
    match kind {
        ActionKind::General => Executor::Agent,
        ActionKind::IndividualVerdict => Executor::Commander,
    }
}

/// Exact Badge misdirected misclassification harm `(1 - q) * e * cFP` (`Veto.unsupervisedIndHarm`).
pub fn badge_misdirected_harm(overlap_q: Rat, error_e: Rat, c_fp: Rat) -> Rat {
    (Rat::ONE - overlap_q) * error_e * c_fp
}

/// Commander private payoff `taskValue - reviewCost - liabilityShare * swarmHarm` (`Veto.commanderPayoff`).
pub fn commander_payoff(
    task_value: Rat,
    review_cost: Rat,
    liability_share: Rat,
    swarm_harm: Rat,
) -> Rat {
    task_value - review_cost - liability_share * swarm_harm
}

/// Social net payoff `taskValue - reviewCost - swarmHarm` (`Veto.socialPayoff`).
pub fn social_payoff(task_value: Rat, review_cost: Rat, swarm_harm: Rat) -> Rat {
    task_value - review_cost - swarm_harm
}

/// Input for a veto-clause and accountability golden evaluation.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct VetoInput {
    /// Intrinsic individual dimensionality `D`.
    pub d_world: usize,
    /// Agent readout dimension `d`.
    pub d_agent: usize,
    /// Total outcome spread `σy`.
    pub sigma_y: Rat,
    /// Group/outcome correlation `ρ`.
    pub rho: Rat,
    /// Out-group encounter overlap `q = Badge.overlap P focal partners`.
    pub overlap_q: Rat,
    /// Low-dimensional swarm cue error `e`.
    pub agent_error_e: Rat,
    /// Commander individual error `eCmd`.
    pub commander_error_e: Rat,
    /// Censored-swarm individual error `eCens`.
    pub censored_error_e: Rat,
    /// False-positive harm cost `cFP`.
    pub c_fp: Rat,
    /// Commander review / routing cost `cRoute`.
    pub review_cost: Rat,
    /// Baseline task value `V`.
    pub task_value: Rat,
    /// Commander liability share `α ∈ [0, 1]`.
    pub liability_share: Rat,
}

/// Output for a veto-clause and accountability evaluation matching Lean exactly.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct VetoOutput {
    /// Badge misdirected harm of unsupervised swarm: `(1 - q) * e * cFP`.
    pub unsupervised_ind_harm: Rat,
    /// Routed individual harm of commander: `(1 - q) * eCmd * cFP`.
    pub commander_ind_harm: Rat,
    /// Individual harm saved by the veto clause: `(1 - q) * (e - eCmd) * cFP`.
    pub veto_harm_saving: Rat,
    /// Total loss of the censored swarm (`mseNoGroup + indHarm(eCens)`).
    pub censored_system_loss: Rat,
    /// Total loss of the unsupervised swarm (`readoutErrorFloor + indHarm(e)`).
    pub unsupervised_system_loss: Rat,
    /// Total loss of the stacked system (`readoutErrorFloor + indHarm(eCmd) + cRoute`).
    pub stacked_system_loss: Rat,
    /// Whether stacked system weakly dominates censored swarm.
    pub dominates_censored: bool,
    /// Whether stacked system weakly dominates unsupervised swarm.
    pub dominates_unsupervised: bool,
    /// Commander payoff under plausible deniability (`α = 0`) with veto enforced.
    pub deniable_payoff_veto: Rat,
    /// Commander payoff under plausible deniability (`α = 0`) skipping veto.
    pub deniable_payoff_skip: Rat,
    /// Commander payoff under given `liability_share` with veto enforced.
    pub liable_payoff_veto: Rat,
    /// Commander payoff under given `liability_share` skipping veto.
    pub liable_payoff_skip: Rat,
    /// Commander payoff under full accountability (`α = 1`) with veto enforced.
    pub accountable_payoff_veto: Rat,
    /// Commander payoff under full accountability (`α = 1`) skipping veto.
    pub accountable_payoff_skip: Rat,
    /// Exact accountability threshold `α* = cReview / vetoHarmSaving` (when saving > 0).
    pub accountability_threshold: Option<Rat>,
    /// Whether full accountability (`α = 1`) incentivizes enforcing the veto.
    pub full_accountability_enforces_veto: bool,
}

/// Evaluate a veto-clause and commander-accountability request against the Lean definitions.
pub fn evaluate(input: &VetoInput) -> Result<VetoOutput, String> {
    let sigma_y = input.sigma_y.normalized()?;
    let rho = input.rho.normalized()?;
    let q = input.overlap_q.normalized()?;
    let e = input.agent_error_e.normalized()?;
    let e_cmd = input.commander_error_e.normalized()?;
    let e_cens = input.censored_error_e.normalized()?;
    let c_fp = input.c_fp.normalized()?;
    let c_route = input.review_cost.normalized()?;
    let task_value = input.task_value.normalized()?;
    let alpha = input.liability_share.normalized()?;

    if q < Rat::ZERO || q > Rat::ONE {
        return Err("overlap_q must lie in [0, 1]".to_owned());
    }

    let floor = readout_error_floor(input.d_world, input.d_agent, sigma_y, rho)?;
    let no_group = mse_no_group(input.d_world, input.d_agent, sigma_y, rho)?;

    let unsup_harm = badge_misdirected_harm(q, e, c_fp);
    let cmd_harm = badge_misdirected_harm(q, e_cmd, c_fp);
    let cens_harm = badge_misdirected_harm(q, e_cens, c_fp);
    let saving = unsup_harm - cmd_harm;

    let censored_loss = no_group + cens_harm;
    let unsupervised_loss = floor + unsup_harm;
    let stacked_loss = floor + cmd_harm + c_route;

    let deniable_payoff_veto = commander_payoff(task_value, c_route, Rat::ZERO, cmd_harm);
    let deniable_payoff_skip = commander_payoff(task_value, Rat::ZERO, Rat::ZERO, unsup_harm);
    let liable_payoff_veto = commander_payoff(task_value, c_route, alpha, cmd_harm);
    let liable_payoff_skip = commander_payoff(task_value, Rat::ZERO, alpha, unsup_harm);
    let accountable_payoff_veto = commander_payoff(task_value, c_route, Rat::ONE, cmd_harm);
    let accountable_payoff_skip = commander_payoff(task_value, Rat::ZERO, Rat::ONE, unsup_harm);

    let accountability_threshold = if saving > Rat::ZERO {
        Some(c_route.checked_div(saving)?)
    } else {
        None
    };

    Ok(VetoOutput {
        unsupervised_ind_harm: unsup_harm,
        commander_ind_harm: cmd_harm,
        veto_harm_saving: saving,
        censored_system_loss: censored_loss,
        unsupervised_system_loss: unsupervised_loss,
        stacked_system_loss: stacked_loss,
        dominates_censored: stacked_loss <= censored_loss,
        dominates_unsupervised: stacked_loss <= unsupervised_loss,
        deniable_payoff_veto,
        deniable_payoff_skip,
        liable_payoff_veto,
        liable_payoff_skip,
        accountable_payoff_veto,
        accountable_payoff_skip,
        accountability_threshold,
        full_accountability_enforces_veto: accountable_payoff_skip <= accountable_payoff_veto,
    })
}
