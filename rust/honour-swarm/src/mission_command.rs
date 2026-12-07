//! Exact Rust mirror of `Unification.Anthro.Swarm.MissionCommand`.

use crate::rational::Rat;
use serde::{Deserialize, Serialize};

/// Event recorded in an append-only audit log: `(situation_id, action_id)`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct Event {
    /// Identifier of the local situation.
    pub situation: usize,
    /// Identifier of the chosen action.
    pub action: usize,
}

/// Append-only audit log matching `MissionCommand.AppendOnlyLog`.
/// Agents may append events but cannot edit or erase prior entries.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct AppendOnlyLog {
    entries: Vec<Event>,
}

impl AppendOnlyLog {
    /// Empty audit log (`AppendOnlyLog.empty`).
    pub fn empty() -> Self {
        Self {
            entries: Vec::new(),
        }
    }

    /// Append a single event (`AppendOnlyLog.append`).
    pub fn append(&mut self, event: Event) {
        self.entries.push(event);
    }

    /// Replay a history from empty (`AppendOnlyLog.replay`).
    pub fn replay(history: &[Event]) -> Self {
        let mut log = Self::empty();
        for &e in history {
            log.append(e);
        }
        log
    }

    /// Read the committed history (`AppendOnlyLog.read`).
    pub fn read(&self) -> &[Event] {
        &self.entries
    }
}

/// Input for a mission-command & audit-log golden evaluation.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct MissionCommandInput {
    /// Task payoff for each action `a ∈ 0..n` in an unanticipated situation.
    pub task_payoffs: Vec<Rat>,
    /// Whether each action preserves the honour predicate on the visible history.
    pub honourable: Vec<bool>,
    /// Third-party reputation penalty `repCost` on a dishonourable visible history.
    pub rep_cost: Rat,
    /// Cost `cForge` of forging a clean visible history when no audit log is present.
    pub forge_cost: Rat,
    /// Number of raw states `|Raw|`.
    pub raw_states: usize,
    /// Number of shared low-dimensional ontology summaries `|Ont|`.
    pub ontology_states: usize,
    /// Prior history events to verify append-only audit log faithfulness.
    pub history: Vec<Event>,
}

/// Output for a mission-command golden evaluation matching Lean exactly.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct MissionCommandOutput {
    /// Number of actions `n`.
    pub n_actions: usize,
    /// Number of honour-admissible actions `|S|`.
    pub honourable_count: usize,
    /// Number of actions ruled out by honour `m = n - |S|`.
    pub ruled_out_count: usize,
    /// Best honourable task payoff `max_{a ∈ S} taskPayoff a`.
    pub best_honourable_payoff: Rat,
    /// Best dishonourable net payoff under faithful observation / append-only audit log.
    pub best_dishonourable_audited_payoff: Rat,
    /// Best dishonourable net payoff under forgery (`taskPayoff a - cForge`).
    pub best_dishonourable_forged_payoff: Rat,
    /// Whether honour strictly confines all best responses under an append-only audit log.
    pub honour_bound_holds_audited: bool,
    /// Whether forgery breaks the honour bound (a dishonourable action strictly beats all honourable ones).
    pub forgery_breaks_bound: bool,
    /// Whether replaying the history through `AppendOnlyLog` recovers the exact history.
    pub audit_log_faithful: bool,
    /// Predictability entropy ceiling `log(|S|)` in nats.
    pub honour_entropy_ceiling_nats: f64,
    /// Commitment predictability gain `log(n / |S|)` in nats (`Signalling.Record`).
    pub commitment_record_nats: f64,
    /// Commander summary entropy ceiling `log(|Ont|)` in nats.
    pub commander_entropy_ceiling_nats: f64,
    /// Full raw-state entropy ceiling `log(|Raw|)` in nats.
    pub raw_entropy_ceiling_nats: f64,
}

/// Evaluate a mission-command request against the Lean definitions.
pub fn evaluate(input: &MissionCommandInput) -> Result<MissionCommandOutput, String> {
    if input.task_payoffs.is_empty() {
        return Err("task_payoffs must be nonempty".to_owned());
    }
    if input.task_payoffs.len() != input.honourable.len() {
        return Err("task_payoffs and honourable must have equal length".to_owned());
    }
    if input.raw_states == 0 || input.ontology_states == 0 {
        return Err("state cardinalities must be positive".to_owned());
    }

    let payoffs: Vec<Rat> = input
        .task_payoffs
        .iter()
        .map(|r| r.normalized())
        .collect::<Result<_, _>>()?;
    let rep_cost = input.rep_cost.normalized()?;
    let forge_cost = input.forge_cost.normalized()?;

    let n = payoffs.len();
    let honourable_indices: Vec<usize> = input
        .honourable
        .iter()
        .enumerate()
        .filter_map(|(i, &ok)| ok.then_some(i))
        .collect();
    let dishonourable_indices: Vec<usize> = input
        .honourable
        .iter()
        .enumerate()
        .filter_map(|(i, &ok)| (!ok).then_some(i))
        .collect();

    if honourable_indices.is_empty() {
        return Err("at least one honourable action is required".to_owned());
    }

    let mut best_hon = payoffs[honourable_indices[0]];
    for &i in &honourable_indices[1..] {
        if payoffs[i] > best_hon {
            best_hon = payoffs[i];
        }
    }

    let (best_dis_audited, best_dis_forged, honour_bound_holds_audited, forgery_breaks_bound) =
        if dishonourable_indices.is_empty() {
            (best_hon, best_hon, true, false)
        } else {
            let mut max_dis_raw = payoffs[dishonourable_indices[0]];
            for &i in &dishonourable_indices[1..] {
                if payoffs[i] > max_dis_raw {
                    max_dis_raw = payoffs[i];
                }
            }
            let audited = max_dis_raw - rep_cost;
            let forged = max_dis_raw - forge_cost;
            (audited, forged, audited < best_hon, best_hon < forged)
        };

    let log = AppendOnlyLog::replay(&input.history);
    let audit_log_faithful = log.read() == input.history.as_slice();

    let honourable_count = honourable_indices.len();
    let ruled_out_count = n - honourable_count;
    let honour_entropy_ceiling_nats = (honourable_count as f64).ln();
    let commitment_record_nats = ((n as f64) / (honourable_count as f64)).ln();
    let commander_entropy_ceiling_nats = (input.ontology_states as f64).ln();
    let raw_entropy_ceiling_nats = (input.raw_states as f64).ln();

    Ok(MissionCommandOutput {
        n_actions: n,
        honourable_count,
        ruled_out_count,
        best_honourable_payoff: best_hon,
        best_dishonourable_audited_payoff: best_dis_audited,
        best_dishonourable_forged_payoff: best_dis_forged,
        honour_bound_holds_audited,
        forgery_breaks_bound,
        audit_log_faithful,
        honour_entropy_ceiling_nats,
        commitment_record_nats,
        commander_entropy_ceiling_nats,
        raw_entropy_ceiling_nats,
    })
}
