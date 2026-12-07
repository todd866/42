//! CLI binary `swarm`: runs the honour-swarm simulator (CSV output) and Lean golden vector checks.

use honour_swarm::{certified_compression, mission_command, readout, sim, veto};
use std::env;
use std::fs;
use std::io::{self, Read};
use std::process::ExitCode;

fn parse_bool_flag(val: &str) -> Result<bool, String> {
    match val {
        "true" | "1" | "on" | "yes" => Ok(true),
        "false" | "0" | "off" | "no" => Ok(false),
        _ => Err(format!("invalid boolean value: {val}")),
    }
}

fn run_single(args: &[String]) -> Result<(), String> {
    let mut cfg = sim::SimConfig::default();
    let mut i = 0;
    while i < args.len() {
        let flag = args[i].as_str();
        let next = |idx: usize| -> Result<&str, String> {
            args.get(idx + 1)
                .map(String::as_str)
                .ok_or_else(|| format!("missing value for {flag}"))
        };
        match flag {
            "--regime" => cfg.regime = next(i)?.to_owned(),
            "--n-agents" => {
                cfg.n_agents = next(i)?
                    .parse()
                    .map_err(|_| format!("invalid --n-agents: {}", args[i + 1]))?;
            }
            "--d" => {
                cfg.d = next(i)?
                    .parse()
                    .map_err(|_| format!("invalid --d: {}", args[i + 1]))?;
            }
            "--d-world" => {
                cfg.d_world = next(i)?
                    .parse()
                    .map_err(|_| format!("invalid --d-world: {}", args[i + 1]))?;
            }
            "--rho" => {
                cfg.rho = next(i)?
                    .parse()
                    .map_err(|_| format!("invalid --rho: {}", args[i + 1]))?;
            }
            "--sigma-y" => {
                cfg.sigma_y = next(i)?
                    .parse()
                    .map_err(|_| format!("invalid --sigma-y: {}", args[i + 1]))?;
            }
            "--overlap-q" => {
                cfg.overlap_q = next(i)?
                    .parse()
                    .map_err(|_| format!("invalid --overlap-q: {}", args[i + 1]))?;
            }
            "--c-fp" => {
                cfg.c_fp = next(i)?
                    .parse()
                    .map_err(|_| format!("invalid --c-fp: {}", args[i + 1]))?;
            }
            "--review-cost" => {
                cfg.review_cost = next(i)?
                    .parse()
                    .map_err(|_| format!("invalid --review-cost: {}", args[i + 1]))?;
            }
            "--honour" => cfg.honour = parse_bool_flag(next(i)?)?,
            "--audit-log" => cfg.audit_log = parse_bool_flag(next(i)?)?,
            "--veto" => cfg.veto = parse_bool_flag(next(i)?)?,
            "--commander" => cfg.commander = parse_bool_flag(next(i)?)?,
            "--censored" => cfg.censored = parse_bool_flag(next(i)?)?,
            "--accountability" => {
                cfg.accountability = next(i)?
                    .parse()
                    .map_err(|_| format!("invalid --accountability: {}", args[i + 1]))?;
            }
            "--steps" => {
                cfg.steps = next(i)?
                    .parse()
                    .map_err(|_| format!("invalid --steps: {}", args[i + 1]))?;
            }
            "--seed" => {
                cfg.seed = next(i)?
                    .parse()
                    .map_err(|_| format!("invalid --seed: {}", args[i + 1]))?;
            }
            other => return Err(format!("unknown option: {other}")),
        }
        i += 2;
    }

    let summary = sim::run_simulation(&cfg)?;
    println!("{}", sim::SimSummary::CSV_HEADER);
    println!("{}", summary.to_csv_row());
    Ok(())
}

fn run_sweep(args: &[String]) -> Result<(), String> {
    let mut steps = 500usize;
    let mut seed = 2026_1207u64;
    let mut out_path: Option<String> = None;

    let mut i = 0;
    while i < args.len() {
        let flag = args[i].as_str();
        let val = args
            .get(i + 1)
            .ok_or_else(|| format!("missing value for {flag}"))?;
        match flag {
            "--steps" => {
                steps = val.parse().map_err(|_| format!("invalid --steps: {val}"))?;
            }
            "--seed" => {
                seed = val.parse().map_err(|_| format!("invalid --seed: {val}"))?;
            }
            "--out" => out_path = Some(val.clone()),
            other => return Err(format!("unknown option: {other}")),
        }
        i += 2;
    }

    let configs = sim::default_sweep_configs(steps, seed);
    let mut lines = Vec::with_capacity(configs.len() + 1);
    lines.push(sim::SimSummary::CSV_HEADER.to_owned());
    for cfg in &configs {
        let summary = sim::run_simulation(cfg)?;
        lines.push(summary.to_csv_row());
    }
    let csv = format!("{}\n", lines.join("\n"));

    if let Some(path) = out_path {
        fs::write(&path, csv).map_err(|e| format!("failed to write {path}: {e}"))?;
    } else {
        print!("{csv}");
    }
    Ok(())
}

fn run_golden(kind: &str) -> Result<(), String> {
    let mut buf = String::new();
    io::stdin()
        .read_to_string(&mut buf)
        .map_err(|e| format!("failed reading stdin: {e}"))?;

    let json_out = match kind {
        "readout" => {
            let req: readout::ReadoutInput =
                serde_json::from_str(&buf).map_err(|e| format!("invalid readout JSON: {e}"))?;
            let resp = readout::evaluate(&req)?;
            serde_json::to_string(&resp).map_err(|e| format!("JSON encode error: {e}"))?
        }
        "mission-command" => {
            let req: mission_command::MissionCommandInput = serde_json::from_str(&buf)
                .map_err(|e| format!("invalid mission-command JSON: {e}"))?;
            let resp = mission_command::evaluate(&req)?;
            serde_json::to_string(&resp).map_err(|e| format!("JSON encode error: {e}"))?
        }
        "veto" => {
            let req: veto::VetoInput =
                serde_json::from_str(&buf).map_err(|e| format!("invalid veto JSON: {e}"))?;
            let resp = veto::evaluate(&req)?;
            serde_json::to_string(&resp).map_err(|e| format!("JSON encode error: {e}"))?
        }
        "certified-compression" => {
            let req: certified_compression::CertifiedCompressionGoldenInput =
                serde_json::from_str(&buf)
                    .map_err(|e| format!("invalid certified-compression JSON: {e}"))?;
            let resp = certified_compression::evaluate_golden(&req)?;
            serde_json::to_string(&resp).map_err(|e| format!("JSON encode error: {e}"))?
        }
        other => return Err(format!("unknown golden command: {other}")),
    };
    println!("{json_out}");
    Ok(())
}

fn read_json_source(path: Option<&str>) -> Result<String, String> {
    match path {
        Some("-") | None => {
            let mut buf = String::new();
            io::stdin()
                .read_to_string(&mut buf)
                .map_err(|e| format!("failed reading stdin: {e}"))?;
            Ok(buf)
        }
        Some(p) => fs::read_to_string(p).map_err(|e| format!("failed reading {p}: {e}")),
    }
}

fn run_certify(args: &[String]) -> Result<(), String> {
    let mut input_path: Option<String> = None;
    let mut out_path: Option<String> = None;
    let mut key = certified_compression::DEFAULT_DEMO_KEY.to_owned();
    let mut salt = "honour-swarm-default-salt-v1".to_owned();
    let mut prev: Option<String> = None;

    let mut i = 0;
    while i < args.len() {
        let flag = args[i].as_str();
        let val = args
            .get(i + 1)
            .ok_or_else(|| format!("missing value for {flag}"))?;
        match flag {
            "--input" => input_path = Some(val.clone()),
            "--out" => out_path = Some(val.clone()),
            "--key" => key = val.clone(),
            "--salt" => salt = val.clone(),
            "--prev" => prev = Some(val.clone()),
            other => return Err(format!("unknown certify option: {other}")),
        }
        i += 2;
    }

    let raw = read_json_source(input_path.as_deref())?;
    let bundle: certified_compression::CertifyBundle =
        serde_json::from_str(&raw).map_err(|e| format!("invalid certify bundle JSON: {e}"))?;
    let triple = certified_compression::certify(
        &bundle.criteria,
        &bundle.records,
        salt.as_bytes(),
        key.as_bytes(),
        prev.as_deref(),
    )?;
    let encoded =
        serde_json::to_string_pretty(&triple).map_err(|e| format!("JSON encode error: {e}"))?;
    if let Some(p) = out_path {
        fs::write(&p, format!("{encoded}\n")).map_err(|e| format!("failed writing {p}: {e}"))?;
    } else {
        println!("{encoded}");
    }
    Ok(())
}

fn run_verify(args: &[String]) -> Result<(), String> {
    let mut criteria_path: Option<String> = None;
    let mut triple_path: Option<String> = None;
    let mut opening_path: Option<String> = None;
    let mut key = certified_compression::DEFAULT_DEMO_KEY.to_owned();
    let mut salt = "honour-swarm-default-salt-v1".to_owned();
    let mut prev: Option<String> = None;

    let mut i = 0;
    while i < args.len() {
        let flag = args[i].as_str();
        let val = args
            .get(i + 1)
            .ok_or_else(|| format!("missing value for {flag}"))?;
        match flag {
            "--criteria" => criteria_path = Some(val.clone()),
            "--triple" => triple_path = Some(val.clone()),
            "--opening" => opening_path = Some(val.clone()),
            "--key" => key = val.clone(),
            "--salt" => salt = val.clone(),
            "--prev" => prev = Some(val.clone()),
            other => return Err(format!("unknown verify option: {other}")),
        }
        i += 2;
    }

    let crit_path = criteria_path
        .as_deref()
        .ok_or_else(|| "verify requires --criteria <FILE>".to_owned())?;
    let crit_raw =
        fs::read_to_string(crit_path).map_err(|e| format!("failed reading {crit_path}: {e}"))?;
    let criteria: certified_compression::ScreeningCriteria =
        serde_json::from_str(&crit_raw).map_err(|e| format!("invalid criteria JSON: {e}"))?;

    let triple_raw = read_json_source(triple_path.as_deref())?;
    let triple: certified_compression::SignalTriple = serde_json::from_str(&triple_raw)
        .map_err(|e| format!("invalid signal triple JSON: {e}"))?;

    let report = if let Some(open_path) = opening_path.as_deref() {
        let open_raw = fs::read_to_string(open_path)
            .map_err(|e| format!("failed reading {open_path}: {e}"))?;
        let bundle: certified_compression::CertifyBundle = serde_json::from_str(&open_raw)
            .map_err(|e| format!("invalid opening bundle JSON: {e}"))?;
        certified_compression::verify_with_opening(
            &criteria,
            &triple,
            &bundle.records,
            salt.as_bytes(),
            key.as_bytes(),
            prev.as_deref(),
        )
    } else {
        certified_compression::verify(&criteria, &triple, key.as_bytes(), prev.as_deref())
    };

    let encoded =
        serde_json::to_string_pretty(&report).map_err(|e| format!("JSON encode error: {e}"))?;
    println!("{encoded}");
    if report.valid {
        Ok(())
    } else {
        Err(format!("verification failed: {}", report.status))
    }
}

fn run_gp_demo(args: &[String]) -> Result<(), String> {
    let mut key = certified_compression::DEFAULT_DEMO_KEY.to_owned();
    let mut out_path: Option<String> = None;

    let mut i = 0;
    while i < args.len() {
        let flag = args[i].as_str();
        let val = args
            .get(i + 1)
            .ok_or_else(|| format!("missing value for {flag}"))?;
        match flag {
            "--key" => key = val.clone(),
            "--out" => out_path = Some(val.clone()),
            other => return Err(format!("unknown gp-demo option: {other}")),
        }
        i += 2;
    }

    let result = certified_compression::run_gp_synthetic_demo(key.as_bytes())?;
    let encoded =
        serde_json::to_string_pretty(&result).map_err(|e| format!("JSON encode error: {e}"))?;
    if let Some(p) = out_path {
        fs::write(&p, format!("{encoded}\n")).map_err(|e| format!("failed writing {p}: {e}"))?;
    } else {
        println!("{encoded}");
    }
    if result.ledger_verified_without_records && result.tampered_urgent_count_rejected {
        Ok(())
    } else {
        Err("GP synthetic demo invariant failed".to_owned())
    }
}

fn dispatch() -> Result<(), String> {
    let args: Vec<String> = env::args().collect();
    match args.get(1).map(String::as_str) {
        Some("run") => run_single(&args[2..]),
        Some("sweep") => run_sweep(&args[2..]),
        Some("certify") => run_certify(&args[2..]),
        Some("verify") => run_verify(&args[2..]),
        Some("gp-demo") => run_gp_demo(&args[2..]),
        Some("golden") => {
            let kind = args.get(2).map(String::as_str).ok_or_else(|| {
                "usage: swarm golden <readout|mission-command|veto|certified-compression>"
                    .to_owned()
            })?;
            run_golden(kind)
        }
        _ => Err(
            "usage: swarm <run [flags] | sweep [--steps N] [--seed S] [--out FILE] | certify [--input FILE] [--out FILE] [--key KEY] [--salt SALT] [--prev HEX] | verify --criteria FILE [--triple FILE] [--key KEY] [--prev HEX] [--opening FILE --salt SALT] | gp-demo [--key KEY] [--out FILE] | golden <readout|mission-command|veto|certified-compression>>"
                .to_owned(),
        ),
    }
}

fn main() -> ExitCode {
    match dispatch() {
        Ok(()) => ExitCode::SUCCESS,
        Err(msg) => {
            eprintln!("error: {msg}");
            ExitCode::FAILURE
        }
    }
}
