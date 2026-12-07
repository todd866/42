//! Command-line interface `ro` for `religion-objectives` exact JSON evaluation and CSV sweeps.

use religion_objectives::{pilots, rulings_drift, undefined_good};
use serde::{Serialize, de::DeserializeOwned};
use std::fs::{self, File};
use std::io::{self, BufWriter, Write};
use std::path::Path;
use std::process::ExitCode;

const USAGE: &str = "\
usage:
  ro sweep <model|all> [--out PATH]
  ro eval <model> < input.json

eval models: undefined_good, rulings_drift, ramadan, prayer, compressions
sweep models: undefined_good, rulings_drift, rukhsah, taamei";

const SWEEP_MODELS: [&str; 4] = ["undefined_good", "rulings_drift", "rukhsah", "taamei"];

fn write_csv_undefined_good(w: &mut impl Write) -> io::Result<()> {
    writeln!(
        w,
        "guides_added,reification,geom_residual,harmonic_residual,finger_target,structural_error"
    )?;
    for r in undefined_good::sweep() {
        writeln!(
            w,
            "{},{:.4},{:.6},{:.6},{:.4},{:.4}",
            r.guides_added,
            r.reification,
            r.geom_residual,
            r.harmonic_residual,
            r.finger_target,
            r.structural_error
        )?;
    }
    Ok(())
}

fn write_csv_rulings_drift(w: &mut impl Write) -> io::Result<()> {
    writeln!(
        w,
        "drift_rate,age,drift,frozen_fit,workaround_share,workaround_fit,open_override_fit"
    )?;
    for r in rulings_drift::sweep() {
        writeln!(
            w,
            "{:.4},{:.4},{:.4},{:.4},{:.6},{:.4},{:.4}",
            r.drift_rate,
            r.age,
            r.drift,
            r.frozen_fit,
            r.workaround_share,
            r.workaround_fit,
            r.open_override_fit
        )?;
    }
    Ok(())
}

fn write_csv_rukhsah(w: &mut impl Write) -> io::Result<()> {
    writeln!(w, "nafs_to_din_ratio,excess_burden,advantage,rukhsah_triggered")?;
    for r in pilots::sweep_rukhsah() {
        writeln!(
            w,
            "{:.4},{:.4},{:.4},{}",
            r.nafs_to_din_ratio, r.excess_burden, r.advantage, r.rukhsah_triggered
        )?;
    }
    Ok(())
}

fn write_csv_taamei(w: &mut impl Write) -> io::Result<()> {
    writeln!(
        w,
        "compliance_cost,unexposed_risk,perceived_gain,true_gain,trap_active"
    )?;
    for r in pilots::sweep_taamei() {
        writeln!(
            w,
            "{:.4},{:.4},{:.4},{:.4},{}",
            r.compliance_cost, r.unexposed_risk, r.perceived_gain, r.true_gain, r.trap_active
        )?;
    }
    Ok(())
}

fn write_sweep(model: &str, w: &mut impl Write) -> Result<(), String> {
    let res = match model {
        "undefined_good" => write_csv_undefined_good(w),
        "rulings_drift" => write_csv_rulings_drift(w),
        "rukhsah" => write_csv_rukhsah(w),
        "taamei" => write_csv_taamei(w),
        other => return Err(format!("unknown sweep model '{other}'\n{USAGE}")),
    };
    res.map_err(|e| format!("write error: {e}"))
}

fn run_sweep(args: &[String]) -> Result<(), String> {
    let model = args
        .first()
        .ok_or_else(|| format!("missing sweep model\n{USAGE}"))?;
    let mut out_path: Option<&str> = None;
    let mut idx = 1;
    while idx < args.len() {
        match args[idx].as_str() {
            "--out" => {
                let path = args
                    .get(idx + 1)
                    .ok_or_else(|| "missing value after --out".to_owned())?;
                out_path = Some(path.as_str());
                idx += 2;
            }
            other => return Err(format!("unexpected argument '{other}'\n{USAGE}")),
        }
    }

    if model == "all" {
        let dir = out_path.ok_or_else(|| "sweep all requires --out DIR".to_owned())?;
        fs::create_dir_all(dir).map_err(|e| format!("create dir {dir}: {e}"))?;
        for m in SWEEP_MODELS {
            let path = Path::new(dir).join(format!("{m}.csv"));
            let file = File::create(&path).map_err(|e| format!("create {}: {e}", path.display()))?;
            let mut writer = BufWriter::new(file);
            write_sweep(m, &mut writer)?;
            writer
                .flush()
                .map_err(|e| format!("flush {}: {e}", path.display()))?;
        }
        Ok(())
    } else if let Some(path) = out_path {
        let file = File::create(path).map_err(|e| format!("create {path}: {e}"))?;
        let mut writer = BufWriter::new(file);
        write_sweep(model, &mut writer)?;
        writer.flush().map_err(|e| format!("flush {path}: {e}"))
    } else {
        let stdout = io::stdout();
        let mut handle = stdout.lock();
        write_sweep(model, &mut handle)
    }
}

fn eval_json<I, O, F>(f: F) -> Result<(), String>
where
    I: DeserializeOwned,
    O: Serialize,
    F: FnOnce(&I) -> religion_objectives::Result<O>,
{
    let stdin = io::stdin();
    let input: I = serde_json::from_reader(stdin.lock()).map_err(|e| format!("invalid JSON: {e}"))?;
    let output = f(&input).map_err(|e| format!("evaluation error: {e}"))?;
    let stdout = io::stdout();
    serde_json::to_writer_pretty(stdout.lock(), &output)
        .map_err(|e| format!("serialize error: {e}"))?;
    println!();
    Ok(())
}

fn run_eval(args: &[String]) -> Result<(), String> {
    let model = args
        .first()
        .ok_or_else(|| format!("missing eval model\n{USAGE}"))?;
    match model.as_str() {
        "undefined_good" => eval_json(undefined_good::evaluate),
        "rulings_drift" => eval_json(rulings_drift::evaluate),
        "ramadan" => eval_json(pilots::evaluate_ramadan),
        "prayer" => eval_json(pilots::evaluate_prayer),
        "compressions" => eval_json(pilots::evaluate_compressions),
        other => Err(format!("unknown eval model '{other}'\n{USAGE}")),
    }
}

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let result = match args.first().map(String::as_str) {
        Some("sweep") => run_sweep(&args[1..]),
        Some("eval") => run_eval(&args[1..]),
        _ => Err(USAGE.to_owned()),
    };
    match result {
        Ok(()) => ExitCode::SUCCESS,
        Err(msg) => {
            eprintln!("{msg}");
            ExitCode::FAILURE
        }
    }
}
