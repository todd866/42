//! Loaders and reproducible analyses for the openly licensed datasets in `data/social-brain/`.
//!
//! No network calls are performed. All paths resolve relative to the repository root
//! (`CARGO_MANIFEST_DIR/../..`).

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};

use crate::layers::{LayerAuditSummary, LayerRow, audit_layers};
use crate::ols::{
    MultipleOlsFit, OlsFit, PredictionInterval, RegressionError, fit_multiple_ols, fit_ols,
    pearson_r,
};

/// Human neocortex ratio from Stephan, Frahm & Baron (1981) as used by Dunbar (1992, 1993)
/// and recorded in `cowl2017_neocortex.csv`.
pub const HUMAN_NEOCORTEX_RATIO: f64 = 4.10;

/// Human endocranial volume (cc) used for the brain-volume + body-mass extrapolation check
/// (Isler et al. 2008 / Lindenfors et al. 2021 reference value).
pub const HUMAN_ECV_CC: f64 = 1350.0;

/// Human adult body mass (g) used alongside `HUMAN_ECV_CC`.
pub const HUMAN_BODY_MASS_G: f64 = 60_000.0;

/// Published Dunbar (1992, 1993) RMA intercept on `log10(N) = a + b * log10(CR)`.
pub const PUBLISHED_RMA_INTERCEPT: f64 = 0.093;

/// Published Dunbar (1992, 1993) RMA slope on `log10(N) = a + b * log10(CR)`.
pub const PUBLISHED_RMA_SLOPE: f64 = 3.389;

/// Strepsirrhine and tarsier genera in the Stephan (1981) sample (excluded in anthropoid fits).
const NON_ANTHROPOID_GENERA: &[&str] = &[
    "Avahi",
    "Cheirogaleus",
    "Eulemur",
    "Galago",
    "Galagoides",
    "Indri",
    "Lepilemur",
    "Loris",
    "Microcebus",
    "Nycticebus",
    "Otolemur",
    "Perodicticus",
    "Propithecus",
    "Tarsius",
    "Varecia",
];

/// Errors encountered while reading or analysing the local datasets.
#[derive(Debug)]
pub enum DataError {
    /// Underlying filesystem error.
    Io(std::io::Error),
    /// Regression or statistical computation failure.
    Regression(RegressionError),
    /// Malformed CSV/TSV file.
    Parse(String),
}

impl std::fmt::Display for DataError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Io(err) => write!(f, "I/O error: {err}"),
            Self::Regression(err) => write!(f, "regression error: {err}"),
            Self::Parse(msg) => write!(f, "parse error: {msg}"),
        }
    }
}

impl std::error::Error for DataError {}

impl From<std::io::Error> for DataError {
    fn from(value: std::io::Error) -> Self {
        Self::Io(value)
    }
}

impl From<RegressionError> for DataError {
    fn from(value: RegressionError) -> Self {
        Self::Regression(value)
    }
}

/// Resolve the `data/social-brain` directory from `CARGO_MANIFEST_DIR`.
pub fn data_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("..")
        .join("..")
        .join("data")
        .join("social-brain")
}

/// Evaluate the published Dunbar (1992, 1993) RMA equation at a given neocortex ratio.
pub fn published_rma_prediction(neocortex_ratio: f64) -> f64 {
    10.0_f64.powf(PUBLISHED_RMA_INTERCEPT + PUBLISHED_RMA_SLOPE * neocortex_ratio.log10())
}

/// One species record from `cowl2017_neocortex.csv` carrying a Stephan (1981) neocortex ratio.
#[derive(Debug, Clone)]
pub struct NeocortexRecord {
    /// Binomial species name (`Genus_species`).
    pub species: String,
    /// Genus name.
    pub genus: String,
    /// Stephan et al. (1981) neocortex ratio `CR`.
    pub neocortex_ratio: f64,
}

/// One species record from `street2017_primates.tsv`.
#[derive(Debug, Clone)]
pub struct StreetRecord {
    /// Binomial species name.
    pub species: String,
    /// Genus name.
    pub genus: String,
    /// Endocranial volume (cc) from Isler et al. (2008), if present.
    pub ecv: Option<f64>,
    /// Body mass (g), if present.
    pub body_mass: Option<f64>,
    /// PanTHERIA social group size, if present.
    pub group_size: Option<f64>,
}

/// One species record from `powell2017_primates.csv`.
#[derive(Debug, Clone)]
pub struct PowellRecord {
    /// Binomial species name.
    pub species: String,
    /// Genus name.
    pub genus: String,
    /// `log10(ECV)`, if present.
    pub log_ecv: Option<f64>,
    /// `log10(BodyMass)`, if present.
    pub log_body_mass: Option<f64>,
    /// `log10(% Fruit in diet)`, if present.
    pub log_fruit: Option<f64>,
    /// `log10(CombiGroupSize)`, if present.
    pub log_group_size: Option<f64>,
}

fn parse_opt_f64(s: &str) -> Option<f64> {
    let trimmed = s.trim();
    if trimmed.is_empty() || trimmed.eq_ignore_ascii_case("NA") {
        None
    } else {
        trimmed.parse::<f64>().ok().filter(|v| v.is_finite())
    }
}

fn genus_of(species: &str) -> String {
    species
        .split('_')
        .next()
        .unwrap_or(species)
        .trim()
        .to_string()
}

fn is_anthropoid_genus(genus: &str) -> bool {
    !NON_ANTHROPOID_GENERA.contains(&genus)
}

/// Load Stephan (1981) neocortex ratios from `cowl2017_neocortex.csv`.
pub fn load_cowl_neocortex() -> Result<Vec<NeocortexRecord>, DataError> {
    let path = data_dir().join("cowl2017_neocortex.csv");
    let raw = fs::read_to_string(path)?;
    let mut lines = raw.lines();
    let header = lines
        .next()
        .ok_or_else(|| DataError::Parse("empty cowl2017_neocortex.csv".to_string()))?;
    let cols: Vec<&str> = header.split(',').collect();
    let sp_idx = cols
        .iter()
        .position(|&c| c.trim() == "Species")
        .ok_or_else(|| DataError::Parse("missing Species column".to_string()))?;
    let neo_idx = cols
        .iter()
        .position(|&c| c.trim() == "neocortexratio")
        .ok_or_else(|| DataError::Parse("missing neocortexratio column".to_string()))?;

    let mut out = Vec::new();
    for line in lines {
        if line.trim().is_empty() {
            continue;
        }
        let fields: Vec<&str> = line.split(',').collect();
        if fields.len() <= neo_idx || fields.len() <= sp_idx {
            continue;
        }
        if let Some(cr) = parse_opt_f64(fields[neo_idx]) {
            let species = fields[sp_idx].trim().to_string();
            let genus = genus_of(&species);
            out.push(NeocortexRecord {
                species,
                genus,
                neocortex_ratio: cr,
            });
        }
    }
    Ok(out)
}

/// Load Street et al. (2017) PanTHERIA + Isler primate table from `street2017_primates.tsv`.
pub fn load_street_primates() -> Result<Vec<StreetRecord>, DataError> {
    let path = data_dir().join("street2017_primates.tsv");
    let raw = fs::read_to_string(path)?;
    let mut lines = raw.lines();
    let header = lines
        .next()
        .ok_or_else(|| DataError::Parse("empty street2017_primates.tsv".to_string()))?;
    let cols: Vec<&str> = header.split('\t').collect();
    let idx = |name: &str| -> Result<usize, DataError> {
        cols.iter()
            .position(|&c| c.trim() == name)
            .ok_or_else(|| DataError::Parse(format!("missing column {name}")))
    };
    let sp_idx = idx("Species")?;
    let ecv_idx = idx("ECV")?;
    let gs_idx = idx("Group_size")?;
    let bm_idx = idx("Body_mass")?;

    let mut out = Vec::new();
    for line in lines {
        if line.trim().is_empty() {
            continue;
        }
        let fields: Vec<&str> = line.split('\t').collect();
        if fields.len() <= bm_idx {
            continue;
        }
        let species = fields[sp_idx].trim().to_string();
        if species.is_empty() {
            continue;
        }
        let genus = genus_of(&species);
        out.push(StreetRecord {
            species,
            genus,
            ecv: parse_opt_f64(fields[ecv_idx]),
            body_mass: parse_opt_f64(fields[bm_idx]),
            group_size: parse_opt_f64(fields[gs_idx]),
        });
    }
    Ok(out)
}

/// Load Powell, Isler & Barton (2017) primate table from `powell2017_primates.csv`.
pub fn load_powell_primates() -> Result<Vec<PowellRecord>, DataError> {
    let path = data_dir().join("powell2017_primates.csv");
    let raw = fs::read_to_string(path)?;
    let mut lines = raw.lines();
    let header = lines
        .next()
        .ok_or_else(|| DataError::Parse("empty powell2017_primates.csv".to_string()))?;
    let cols: Vec<&str> = header.split(',').collect();
    let idx = |name: &str| -> Result<usize, DataError> {
        cols.iter()
            .position(|&c| c.trim() == name)
            .ok_or_else(|| DataError::Parse(format!("missing column {name}")))
    };
    let sp_idx = idx("Species")?;
    let ecv_idx = idx("logECV")?;
    let bm_idx = idx("logBodyMass")?;
    let fr_idx = idx("logFruit")?;
    let gs_idx = idx("logCombiGroupSize")?;

    let mut out = Vec::new();
    for line in lines {
        if line.trim().is_empty() {
            continue;
        }
        let fields: Vec<&str> = line.split(',').collect();
        if fields.len() <= gs_idx {
            continue;
        }
        let species = fields[sp_idx].trim().to_string();
        if species.is_empty() {
            continue;
        }
        let genus = genus_of(&species);
        out.push(PowellRecord {
            species,
            genus,
            log_ecv: parse_opt_f64(fields[ecv_idx]),
            log_body_mass: parse_opt_f64(fields[bm_idx]),
            log_fruit: parse_opt_f64(fields[fr_idx]),
            log_group_size: parse_opt_f64(fields[gs_idx]),
        });
    }
    Ok(out)
}

/// Load Zhou et al. (2005) published layer means from `zhou2005_layers.csv`.
pub fn load_zhou_layers() -> Result<Vec<LayerRow>, DataError> {
    let path = data_dir().join("zhou2005_layers.csv");
    let raw = fs::read_to_string(path)?;
    let mut out = Vec::new();
    for line in raw.lines().skip(1) {
        if line.trim().is_empty() {
            continue;
        }
        let fields: Vec<&str> = line.split(',').collect();
        if fields.len() < 4 {
            return Err(DataError::Parse(format!("short row in zhou2005_layers.csv: {line}")));
        }
        let layer = fields[0]
            .trim()
            .parse::<usize>()
            .map_err(|e| DataError::Parse(e.to_string()))?;
        let label = fields[1].trim().to_string();
        let mean_circle_size = fields[2]
            .trim()
            .parse::<f64>()
            .map_err(|e| DataError::Parse(e.to_string()))?;
        let reported_ratio = parse_opt_f64(fields[3]);
        out.push(LayerRow {
            layer,
            label,
            mean_circle_size,
            reported_ratio,
        });
    }
    Ok(out)
}

/// Named regression result bundling the OLS/RMA fit and the 95% human extrapolation.
#[derive(Debug, Clone)]
pub struct ExtrapolationReport {
    /// Human-readable name of the dataset and taxonomic scope.
    pub label: String,
    /// Bivariate OLS and RMA fit on `log10(GroupSize) ~ log10(CR)`.
    pub fit: OlsFit,
    /// 95% confidence and prediction intervals evaluated at `log10(4.10)`.
    pub human_pi: PredictionInterval,
    /// 95% prediction interval evaluated at the sample mean `x_bar` (for leverage comparison).
    pub mean_pi: PredictionInterval,
}

fn mean_map(entries: BTreeMap<String, Vec<f64>>) -> BTreeMap<String, f64> {
    entries
        .into_iter()
        .filter(|(_, vals)| !vals.is_empty())
        .map(|(k, vals)| {
            let m = vals.iter().sum::<f64>() / (vals.len() as f64);
            (k, m)
        })
        .collect()
}

/// Run all bivariate neocortex-ratio regressions across the open CC0 / CC BY datasets.
pub fn run_neocortex_extrapolations() -> Result<Vec<ExtrapolationReport>, DataError> {
    let cowl = load_cowl_neocortex()?;
    let street = load_street_primates()?;
    let powell = load_powell_primates()?;

    let mut neo_genus_acc: BTreeMap<String, Vec<f64>> = BTreeMap::new();
    let mut neo_sp: BTreeMap<String, f64> = BTreeMap::new();
    for r in &cowl {
        neo_genus_acc
            .entry(r.genus.clone())
            .or_default()
            .push(r.neocortex_ratio);
        neo_sp.insert(r.species.clone(), r.neocortex_ratio);
    }
    let neo_genus = mean_map(neo_genus_acc);

    let mut street_gs_genus_acc: BTreeMap<String, Vec<f64>> = BTreeMap::new();
    let mut street_gs_sp: BTreeMap<String, f64> = BTreeMap::new();
    for r in &street {
        if let Some(gs) = r.group_size
            && gs > 0.0
        {
            street_gs_genus_acc
                .entry(r.genus.clone())
                .or_default()
                .push(gs);
            street_gs_sp.insert(r.species.clone(), gs);
        }
    }
    let street_gs_genus = mean_map(street_gs_genus_acc);

    let mut powell_gs_genus_acc: BTreeMap<String, Vec<f64>> = BTreeMap::new();
    for r in &powell {
        if let Some(lgs) = r.log_group_size {
            powell_gs_genus_acc
                .entry(r.genus.clone())
                .or_default()
                .push(10.0_f64.powf(lgs));
        }
    }
    let powell_gs_genus = mean_map(powell_gs_genus_acc);

    let x0 = HUMAN_NEOCORTEX_RATIO.log10();
    let build = |label: &str, xs: Vec<f64>, ys: Vec<f64>| -> Result<ExtrapolationReport, DataError> {
        let fit = fit_ols(&xs, &ys)?;
        let human_pi = fit.predict_95_log10(x0)?;
        let mean_pi = fit.predict_95_log10(fit.mean_x)?;
        Ok(ExtrapolationReport {
            label: label.to_string(),
            fit,
            human_pi,
            mean_pi,
        })
    };

    // 1. All non-human primate genera: Stephan (1981) CR x PanTHERIA/Street (2017) group size
    let (mut xs, mut ys) = (Vec::new(), Vec::new());
    for (g, &cr) in &neo_genus {
        if g == "Homo" {
            continue;
        }
        if let Some(&gs) = street_gs_genus.get(g) {
            xs.push(cr.log10());
            ys.push(gs.log10());
        }
    }
    let rep_street_all = build("Stephan CR x Street/PanTHERIA (all genera)", xs, ys)?;

    // 2. Anthropoid genera only: Stephan CR x PanTHERIA/Street group size
    let (mut xs, mut ys) = (Vec::new(), Vec::new());
    for (g, &cr) in &neo_genus {
        if g == "Homo" || !is_anthropoid_genus(g) {
            continue;
        }
        if let Some(&gs) = street_gs_genus.get(g) {
            xs.push(cr.log10());
            ys.push(gs.log10());
        }
    }
    let rep_street_anth = build("Stephan CR x Street/PanTHERIA (anthropoid genera)", xs, ys)?;

    // 3. All non-human primate genera: Stephan CR x Powell et al. (2017) CombiGroupSize
    let (mut xs, mut ys) = (Vec::new(), Vec::new());
    for (g, &cr) in &neo_genus {
        if g == "Homo" {
            continue;
        }
        if let Some(&gs) = powell_gs_genus.get(g) {
            xs.push(cr.log10());
            ys.push(gs.log10());
        }
    }
    let rep_powell_all = build("Stephan CR x Powell 2017 (all genera)", xs, ys)?;

    // 4. Species-level: Stephan CR (Cowl 2017) x PanTHERIA/Street (2017)
    let (mut xs, mut ys) = (Vec::new(), Vec::new());
    for (sp, &cr) in &neo_sp {
        if sp.starts_with("Homo") {
            continue;
        }
        if let Some(&gs) = street_gs_sp.get(sp) {
            xs.push(cr.log10());
            ys.push(gs.log10());
        }
    }
    let rep_street_sp = build("Stephan CR x Street/PanTHERIA (all species)", xs, ys)?;

    Ok(vec![
        rep_street_all,
        rep_street_anth,
        rep_powell_all,
        rep_street_sp,
    ])
}

/// Summary of the brain-volume + body-mass group-size multiple regression extrapolated to humans.
#[derive(Debug, Clone)]
pub struct BrainBodyExtrapolation {
    /// Dataset description.
    pub label: String,
    /// Multiple OLS fit `log10(GroupSize) ~ 1 + log10(ECV) + log10(BodyMass)`.
    pub fit: MultipleOlsFit,
    /// Human point prediction on the original scale.
    pub point: f64,
    /// Human 95% confidence interval for the conditional mean.
    pub ci: (f64, f64),
    /// Human 95% prediction interval for a new observation.
    pub pi: (f64, f64),
    /// Leverage `x0^T (X^T X)^{-1} x0` at the human brain/body values.
    pub leverage: f64,
}

/// Fit `log10(GroupSize) ~ 1 + log10(ECV) + log10(BodyMass)` on Street (2017) and Powell (2017).
pub fn run_brain_body_extrapolations() -> Result<Vec<BrainBodyExtrapolation>, DataError> {
    let x0 = [1.0, HUMAN_ECV_CC.log10(), HUMAN_BODY_MASS_G.log10()];

    let street = load_street_primates()?;
    let mut s_rows = Vec::new();
    let mut s_ys = Vec::new();
    for r in &street {
        if r.species.starts_with("Homo") {
            continue;
        }
        if let (Some(ecv), Some(bm), Some(gs)) = (r.ecv, r.body_mass, r.group_size)
            && ecv > 0.0
            && bm > 0.0
            && gs > 0.0
        {
            s_rows.push(vec![1.0, ecv.log10(), bm.log10()]);
            s_ys.push(gs.log10());
        }
    }
    let s_fit = fit_multiple_ols(&s_rows, &s_ys)?;
    let s_pred = s_fit.predict_95_log10(&x0)?;

    let powell = load_powell_primates()?;
    let mut p_rows = Vec::new();
    let mut p_ys = Vec::new();
    for r in &powell {
        if r.species.starts_with("Homo") {
            continue;
        }
        if let (Some(lecv), Some(lbm), Some(lgs)) = (r.log_ecv, r.log_body_mass, r.log_group_size) {
            p_rows.push(vec![1.0, lecv, lbm]);
            p_ys.push(lgs);
        }
    }
    let p_fit = fit_multiple_ols(&p_rows, &p_ys)?;
    let p_pred = p_fit.predict_95_log10(&x0)?;

    Ok(vec![
        BrainBodyExtrapolation {
            label: "Street 2017 (Isler ECV + BodyMass -> PanTHERIA GS)".to_string(),
            fit: s_fit,
            point: s_pred.point,
            ci: s_pred.ci,
            pi: s_pred.pi,
            leverage: s_pred.leverage,
        },
        BrainBodyExtrapolation {
            label: "Powell 2017 (ECV + BodyMass -> CombiGroupSize)".to_string(),
            fit: p_fit,
            point: p_pred.point,
            ci: p_pred.ci,
            pi: p_pred.pi,
            leverage: p_pred.leverage,
        },
    ])
}

/// Diet vs. sociality confound check on `powell2017_primates.csv`.
#[derive(Debug, Clone)]
pub struct ConfoundReport {
    /// Complete species count with ECV, BodyMass, GroupSize, and Fruit.
    pub n: usize,
    /// Correlation of body-mass-residualized `log10(ECV)` with `log10(GroupSize)`.
    pub r_rel_ecv_group_size: f64,
    /// Correlation of body-mass-residualized `log10(ECV)` with `log10(% Fruit)`.
    pub r_rel_ecv_fruit: f64,
    /// Sample correlation between `log10(GroupSize)` and `log10(% Fruit)`.
    pub r_group_size_fruit: f64,
    /// Joint OLS `log10(ECV) ~ 1 + log10(BodyMass) + log10(GroupSize) + log10(Fruit)`.
    pub joint_fit: MultipleOlsFit,
    /// Model without fruit: `log10(ECV) ~ 1 + log10(BodyMass) + log10(GroupSize)`.
    pub social_only_fit: MultipleOlsFit,
    /// Model without group size: `log10(ECV) ~ 1 + log10(BodyMass) + log10(Fruit)`.
    pub diet_only_fit: MultipleOlsFit,
}

/// Run the diet-versus-sociality partial regression audit on `powell2017_primates.csv`.
pub fn run_diet_sociality_confound() -> Result<ConfoundReport, DataError> {
    let powell = load_powell_primates()?;
    let mut ecv = Vec::new();
    let mut bm = Vec::new();
    let mut gs = Vec::new();
    let mut fruit = Vec::new();
    for r in &powell {
        if r.species.starts_with("Homo") {
            continue;
        }
        if let (Some(e), Some(b), Some(g), Some(f)) =
            (r.log_ecv, r.log_body_mass, r.log_group_size, r.log_fruit)
        {
            ecv.push(e);
            bm.push(b);
            gs.push(g);
            fruit.push(f);
        }
    }
    let n = ecv.len();
    let body_fit = fit_ols(&bm, &ecv)?;
    let rel_ecv: Vec<f64> = bm
        .iter()
        .zip(ecv.iter())
        .map(|(&b, &e)| e - (body_fit.intercept + body_fit.slope * b))
        .collect();
    let r_rel_ecv_group_size = pearson_r(&rel_ecv, &gs)?;
    let r_rel_ecv_fruit = pearson_r(&rel_ecv, &fruit)?;
    let r_group_size_fruit = pearson_r(&gs, &fruit)?;

    let joint_rows: Vec<Vec<f64>> = (0..n)
        .map(|i| vec![1.0, bm[i], gs[i], fruit[i]])
        .collect();
    let social_rows: Vec<Vec<f64>> = (0..n).map(|i| vec![1.0, bm[i], gs[i]]).collect();
    let diet_rows: Vec<Vec<f64>> = (0..n).map(|i| vec![1.0, bm[i], fruit[i]]).collect();

    Ok(ConfoundReport {
        n,
        r_rel_ecv_group_size,
        r_rel_ecv_fruit,
        r_group_size_fruit,
        joint_fit: fit_multiple_ols(&joint_rows, &ecv)?,
        social_only_fit: fit_multiple_ols(&social_rows, &ecv)?,
        diet_only_fit: fit_multiple_ols(&diet_rows, &ecv)?,
    })
}

/// Recompute the Zhou et al. (2005) layer-ratio audit from `zhou2005_layers.csv`.
pub fn run_zhou_layer_audit() -> Result<(Vec<LayerRow>, LayerAuditSummary), DataError> {
    let rows = load_zhou_layers()?;
    let summary = audit_layers(&rows);
    Ok((rows, summary))
}
