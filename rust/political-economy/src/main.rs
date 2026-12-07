//! Command-line interface `pe` for Political Economy sweeps (CSV) and exact evaluation (JSON).

use political_economy::{
    authority, channel, debt, history, honour, lifecycle, monopoly, religion, rules, scapegoat,
    signal, stack, synchrony, weapons,
};
use serde::{Serialize, de::DeserializeOwned};
use std::fs::{self, File};
use std::io::{self, BufWriter, Write};
use std::path::Path;
use std::process::ExitCode;

const USAGE: &str = "\
usage:
  pe sweep <game|all> [--out PATH]
  pe eval <game> < input.json

games: monopoly, honour, honour_repeated, weapons, scapegoat, religion, rules, authority, stack, debt, history, signal, synchrony, channel, lifecycle";

const GAMES: [&str; 14] = [
    "monopoly",
    "honour",
    "weapons",
    "scapegoat",
    "religion",
    "rules",
    "authority",
    "stack",
    "debt",
    "history",
    "signal",
    "synchrony",
    "channel",
    "lifecycle",
];

fn write_csv_monopoly(w: &mut impl Write) -> io::Result<()> {
    writeln!(
        w,
        "state_share,v_state,escalated_v_lower,baseline_lower_enforcement,relocated_lower_enforcement,baseline_violence,relocated_violence,violence_delta"
    )?;
    for r in monopoly::sweep() {
        writeln!(
            w,
            "{:.4},{:.4},{:.4},{:.4},{:.4},{:.4},{:.4},{:.4}",
            r.state_share,
            r.v_state,
            r.escalated_v_lower,
            r.baseline_lower_enforcement,
            r.relocated_lower_enforcement,
            r.baseline_violence,
            r.relocated_violence,
            r.violence_delta
        )?;
    }
    Ok(())
}

fn write_csv_honour(w: &mut impl Write) -> io::Result<()> {
    writeln!(
        w,
        "legitimacy,reliability,weakness_cost,loss_rule,loss_honour,honour_advantage,reliability_threshold,strategy"
    )?;
    for r in honour::sweep() {
        writeln!(
            w,
            "{:.4},{:.4},{:.4},{:.4},{:.4},{:.4},{:.6},{}",
            r.legitimacy,
            r.reliability,
            r.weakness_cost,
            r.loss_rule,
            r.loss_honour,
            r.honour_advantage,
            r.reliability_threshold,
            r.strategy
        )?;
    }
    Ok(())
}

fn write_csv_weapons(w: &mut impl Write) -> io::Result<()> {
    writeln!(
        w,
        "retractability,window_width,separates,coalition_size,somatic_deficit,dominance_margin,coalition_wins"
    )?;
    for r in weapons::sweep() {
        writeln!(
            w,
            "{:.4},{:.4},{},{},{:.4},{:.4},{}",
            r.retractability,
            r.window_width,
            r.separates,
            r.coalition_size,
            r.somatic_deficit,
            r.dominance_margin,
            r.coalition_wins
        )?;
    }
    Ok(())
}

fn write_csv_scapegoat(w: &mut impl Write) -> io::Result<()> {
    writeln!(
        w,
        "debt_stress,badge_visibility,visible_payoff,ledger_payoff,stress_threshold,triggered,realized_harm,actual_debt_relief"
    )?;
    for r in scapegoat::sweep() {
        writeln!(
            w,
            "{:.4},{:.4},{:.4},{:.4},{:.6},{},{:.4},{:.4}",
            r.debt_stress,
            r.badge_visibility,
            r.visible_payoff,
            r.ledger_payoff,
            r.stress_threshold,
            r.triggered,
            r.realized_harm,
            r.actual_debt_relief
        )?;
    }
    Ok(())
}

fn write_csv_religion(w: &mut impl Write) -> io::Result<()> {
    writeln!(
        w,
        "round,code_strength,optimal_strength,code_welfare,welfare_shortfall,screens_free_riders,overshot"
    )?;
    for r in religion::sweep() {
        writeln!(
            w,
            "{},{:.4},{:.4},{:.6},{:.6},{},{}",
            r.round,
            r.code_strength,
            r.optimal_strength,
            r.code_welfare,
            r.welfare_shortfall,
            r.screens_free_riders,
            r.overshot
        )?;
    }
    Ok(())
}

fn write_csv_rules(w: &mut impl Write) -> io::Result<()> {
    writeln!(
        w,
        "condition,agency,optimum_agency,welfare,optimum_welfare,in_good_region"
    )?;
    for r in rules::sweep() {
        writeln!(
            w,
            "{:.4},{:.4},{:.6},{:.6},{:.6},{}",
            r.condition, r.agency, r.optimum_agency, r.welfare, r.optimum_welfare, r.in_good_region
        )?;
    }
    Ok(())
}

fn write_csv_authority(w: &mut impl Write) -> io::Result<()> {
    writeln!(
        w,
        "gradient,inferences,balanced_mean,authority_cut,attractor,structural_bias,single_cut_mse,balanced_cut_mse"
    )?;
    for r in authority::sweep() {
        writeln!(
            w,
            "{:.4},{},{:.4},{:.4},{:.6},{:.6},{:.6},{:.6}",
            r.gradient,
            r.inferences,
            r.balanced_mean,
            r.authority_cut,
            r.attractor,
            r.structural_bias,
            r.single_cut_mse,
            r.balanced_cut_mse
        )?;
    }
    Ok(())
}

fn write_csv_stack(w: &mut impl Write) -> io::Result<()> {
    writeln!(
        w,
        "between_var,applier_error,mse_censored,mse_uncensored,fp_unconnected,fp_stacked,combined_censored,combined_unconnected,combined_stacked"
    )?;
    for r in stack::sweep() {
        writeln!(
            w,
            "{:.4},{:.4},{:.4},{:.4},{:.4},{:.4},{:.4},{:.4},{:.4}",
            r.between_var,
            r.applier_error,
            r.mse_censored,
            r.mse_uncensored,
            r.fp_unconnected,
            r.fp_stacked,
            r.combined_censored,
            r.combined_unconnected,
            r.combined_stacked
        )?;
    }
    Ok(())
}

fn write_csv_debt(w: &mut impl Write) -> io::Result<()> {
    writeln!(
        w,
        "cadence,optimal_cadence,jubilee_avg_welfare,no_reset_avg_welfare,enforcement_strength,optimal_enforcement,enforcement_welfare,jubilee_beats_no_reset"
    )?;
    for r in debt::sweep() {
        writeln!(
            w,
            "{:.4},{:.6},{:.6},{:.6},{:.4},{:.4},{:.6},{}",
            r.cadence,
            r.optimal_cadence,
            r.jubilee_avg_welfare,
            r.no_reset_avg_welfare,
            r.enforcement_strength,
            r.optimal_enforcement,
            r.enforcement_welfare,
            r.jubilee_beats_no_reset
        )?;
    }
    Ok(())
}

fn write_csv_history(w: &mut impl Write) -> io::Result<()> {
    writeln!(
        w,
        "stranger_share,mobile_violence,local_reliability,loss_credit,loss_bullion,credit_advantage,regime,stack_depth,reflexive_branches"
    )?;
    for r in history::sweep() {
        writeln!(
            w,
            "{:.4},{:.4},{:.6},{:.6},{:.4},{:.6},{},{},{}",
            r.stranger_share,
            r.mobile_violence,
            r.local_reliability,
            r.loss_credit,
            r.loss_bullion,
            r.credit_advantage,
            r.regime,
            r.stack_depth,
            r.reflexive_branches
        )?;
    }
    Ok(())
}

fn write_csv_signal(w: &mut impl Write) -> io::Result<()> {
    writeln!(
        w,
        "exposure,info_value,status_reward,voluntary_welfare,mandate_welfare,forced_loss,voluntarily_signals"
    )?;
    for r in signal::sweep() {
        writeln!(
            w,
            "{:.4},{:.4},{:.4},{:.6},{:.6},{:.6},{}",
            r.exposure,
            r.info_value,
            r.status_reward,
            r.voluntary_welfare,
            r.mandate_welfare,
            r.forced_loss,
            r.voluntarily_signals
        )?;
    }
    Ok(())
}

fn write_csv_synchrony(w: &mut impl Write) -> io::Result<()> {
    writeln!(
        w,
        "regime,coupling,forcing,order_parameter,phase_pr,full_state_pr,analytic_pr,cooperation,welfare"
    )?;
    for r in synchrony::sweep() {
        writeln!(
            w,
            "{},{:.4},{:.4},{:.6},{:.6},{:.6},{:.6},{:.6},{:.6}",
            r.regime,
            r.coupling,
            r.forcing,
            r.order_parameter,
            r.phase_pr,
            r.full_state_pr,
            r.analytic_pr,
            r.cooperation,
            r.welfare
        )?;
    }
    Ok(())
}

fn write_csv_channel(w: &mut impl Write) -> io::Result<()> {
    writeln!(
        w,
        "num_channels,drive,analytic_throughput,sim_throughput,evacuation_time,overflow,apparent_cost_ratio,jammed"
    )?;
    for r in channel::sweep() {
        writeln!(
            w,
            "{},{:.4},{:.6},{:.6},{:.4},{:.4},{:.6},{}",
            r.num_channels,
            r.drive,
            r.analytic_throughput,
            r.sim_throughput,
            r.evacuation_time,
            r.overflow,
            r.apparent_cost_ratio,
            r.jammed
        )?;
    }
    Ok(())
}

fn write_csv_lifecycle(w: &mut impl Write) -> io::Result<()> {
    writeln!(
        w,
        "time,rule_age,drift,welfare_gap,strict_welfare,grease_welfare,break_welfare,politics_welfare,corruption_share,regime"
    )?;
    for r in lifecycle::sweep() {
        writeln!(
            w,
            "{:.4},{:.4},{:.4},{:.6},{:.6},{:.6},{:.6},{:.6},{:.6},{}",
            r.time,
            r.rule_age,
            r.drift,
            r.welfare_gap,
            r.strict_welfare,
            r.grease_welfare,
            r.break_welfare,
            r.politics_welfare,
            r.corruption_share,
            r.regime
        )?;
    }
    Ok(())
}

fn write_game_csv(game: &str, w: &mut impl Write) -> Result<(), Box<dyn std::error::Error>> {
    match game {
        "monopoly" => write_csv_monopoly(w)?,
        "honour" => write_csv_honour(w)?,
        "weapons" => write_csv_weapons(w)?,
        "scapegoat" => write_csv_scapegoat(w)?,
        "religion" => write_csv_religion(w)?,
        "rules" => write_csv_rules(w)?,
        "authority" => write_csv_authority(w)?,
        "stack" => write_csv_stack(w)?,
        "debt" => write_csv_debt(w)?,
        "history" => write_csv_history(w)?,
        "signal" => write_csv_signal(w)?,
        "synchrony" => write_csv_synchrony(w)?,
        "channel" => write_csv_channel(w)?,
        "lifecycle" => write_csv_lifecycle(w)?,
        _ => return Err(format!("unknown game '{game}'\n{USAGE}").into()),
    }
    w.flush()?;
    Ok(())
}

fn read_json<T: DeserializeOwned>() -> serde_json::Result<T> {
    serde_json::from_reader(io::stdin().lock())
}

fn write_json(value: &impl Serialize) -> Result<(), Box<dyn std::error::Error>> {
    let mut stdout = BufWriter::new(io::stdout().lock());
    serde_json::to_writer(&mut stdout, value)?;
    writeln!(stdout)?;
    stdout.flush()?;
    Ok(())
}

fn run_eval(game: &str) -> Result<(), Box<dyn std::error::Error>> {
    match game {
        "monopoly" => {
            let input: monopoly::MonopolyInput = read_json()?;
            write_json(&monopoly::evaluate(input)?)
        }
        "honour" => {
            let input: honour::HonourParams = read_json()?;
            write_json(&honour::evaluate(input)?)
        }
        "honour_repeated" => {
            let input: honour::RepeatedHonourParams = read_json()?;
            write_json(&honour::evaluate_repeated(input)?)
        }
        "weapons" => {
            let input: weapons::WeaponsInput = read_json()?;
            write_json(&weapons::evaluate(input)?)
        }
        "scapegoat" => {
            let input: scapegoat::ScapegoatInput = read_json()?;
            write_json(&scapegoat::evaluate(input)?)
        }
        "religion" => {
            let input: religion::ReligionInput = read_json()?;
            write_json(&religion::evaluate(input)?)
        }
        "rules" => {
            let input: rules::RulesInput = read_json()?;
            write_json(&rules::evaluate(input)?)
        }
        "authority" => {
            let input: authority::AuthorityInput = read_json()?;
            write_json(&authority::evaluate(&input)?)
        }
        "stack" => {
            let input: stack::StackInput = read_json()?;
            write_json(&stack::evaluate(input)?)
        }
        "debt" => {
            let input: debt::DebtInput = read_json()?;
            write_json(&debt::evaluate(input)?)
        }
        "history" => {
            let input: history::HistoryInput = read_json()?;
            write_json(&history::evaluate(input)?)
        }
        "signal" => {
            let input: signal::SignalInput = read_json()?;
            write_json(&signal::evaluate(input)?)
        }
        "synchrony" => {
            let input: synchrony::SynchronyInput = read_json()?;
            write_json(&synchrony::evaluate(input)?)
        }
        "channel" => {
            let input: channel::ChannelInput = read_json()?;
            write_json(&channel::evaluate(input)?)
        }
        "lifecycle" => {
            let input: lifecycle::LifecycleInput = read_json()?;
            write_json(&lifecycle::evaluate(input)?)
        }
        _ => Err(format!("unknown game '{game}'\n{USAGE}").into()),
    }
}

fn run_sweep(game: &str, out: Option<&str>) -> Result<(), Box<dyn std::error::Error>> {
    if game == "all" {
        let dir = Path::new(out.unwrap_or("sweeps"));
        fs::create_dir_all(dir)?;
        for g in GAMES {
            let path = dir.join(format!("{g}.csv"));
            let mut file = BufWriter::new(File::create(path)?);
            write_game_csv(g, &mut file)?;
        }
        return Ok(());
    }
    match out {
        Some(path) => {
            let p = Path::new(path);
            if let Some(parent) = p.parent()
                && !parent.as_os_str().is_empty()
            {
                fs::create_dir_all(parent)?;
            }
            let mut file = BufWriter::new(File::create(p)?);
            write_game_csv(game, &mut file)
        }
        None => {
            let mut stdout = BufWriter::new(io::stdout().lock());
            write_game_csv(game, &mut stdout)
        }
    }
}

fn run(args: &[String]) -> Result<(), Box<dyn std::error::Error>> {
    match args.first().map(String::as_str) {
        Some("-h" | "--help") if args.len() == 1 => {
            println!("{USAGE}");
            Ok(())
        }
        Some("eval") if args.len() == 2 => run_eval(&args[1]),
        Some("sweep") => match args.len() {
            2 => run_sweep(&args[1], None),
            4 if args[2] == "--out" => run_sweep(&args[1], Some(&args[3])),
            _ => Err(USAGE.into()),
        },
        // Convenience shorthand: `pe <game> [--out PATH]` runs sweep directly.
        Some(game) if game == "all" || GAMES.contains(&game) => match args.len() {
            1 => run_sweep(game, None),
            3 if args[1] == "--out" => run_sweep(game, Some(&args[2])),
            _ => Err(USAGE.into()),
        },
        _ => Err(USAGE.into()),
    }
}

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match run(&args) {
        Ok(()) => ExitCode::SUCCESS,
        Err(err) => {
            eprintln!("pe: {err}");
            ExitCode::FAILURE
        }
    }
}
