//! Layer-ratio recomputation for cumulative circles vs. exclusive increments.
//!
//! Checks the published mean circle sizes of Zhou, Sornette, Hill & Dunbar (2005)
//! against the exact per-layer time-budget formula proved in `Anthro.Scaling.Layers`
//! and `Anthro.SocialBrain.LayerAudit`.

/// One layer entry from the published mean circle series.
#[derive(Debug, Clone, PartialEq)]
pub struct LayerRow {
    /// Layer index `0, 1, ..., 6`.
    pub layer: usize,
    /// Human-readable label (e.g. `support_clique`, `sympathy_group`).
    pub label: String,
    /// Published cumulative mean circle size `S_k`.
    pub mean_circle_size: f64,
    /// Ratio `S_k / S_{k-1}` reported in the paper, if present.
    pub reported_ratio: Option<f64>,
}

/// Recomputed cumulative and exclusive-increment ratios for a layer series.
#[derive(Debug, Clone, PartialEq)]
pub struct LayerAuditSummary {
    /// Recomputed cumulative ratios `S_k / S_{k-1}` for `k = 1..`.
    pub cumulative_ratios: Vec<f64>,
    /// Arithmetic mean of cumulative ratios `S_1/S_0 .. S_m/S_{m-1}`.
    pub mean_cumulative_ratio: f64,
    /// Geometric mean of cumulative ratios `(S_m / S_0)^(1/m)`.
    pub geom_mean_cumulative_ratio: f64,
    /// Exclusive-ring increments `Delta_k = S_k - S_{k-1}` for `k = 1..`.
    pub exclusive_increments: Vec<f64>,
    /// Exclusive-ring ratios `Delta_k / Delta_{k-1}` for `k = 2..`.
    pub exclusive_ratios: Vec<f64>,
    /// Whether the cumulative ratios are strictly decreasing (required by geometric increments).
    pub cumulative_strictly_decreasing: bool,
    /// First index `k` where `cumulative_ratios[k] >= cumulative_ratios[k-1]`, if any.
    pub first_non_decreasing_step: Option<usize>,
}

/// Exact cumulative ratio `(r^(k+2) - 1) / (r^(k+1) - 1)` from `Anthro.Scaling.Layers`.
pub fn theoretical_cumulative_ratio(r: f64, k: usize) -> f64 {
    let num = r.powi((k + 2) as i32) - 1.0;
    let den = r.powi((k + 1) as i32) - 1.0;
    num / den
}

/// Recompute cumulative and exclusive-layer ratios from a sequence of cumulative circle sizes.
pub fn audit_layers(rows: &[LayerRow]) -> LayerAuditSummary {
    let mut cumulative_ratios = Vec::new();
    let mut exclusive_increments = Vec::new();
    for pair in rows.windows(2) {
        cumulative_ratios.push(pair[1].mean_circle_size / pair[0].mean_circle_size);
        exclusive_increments.push(pair[1].mean_circle_size - pair[0].mean_circle_size);
    }
    let mut exclusive_ratios = Vec::new();
    for pair in exclusive_increments.windows(2) {
        exclusive_ratios.push(pair[1] / pair[0]);
    }
    let mean_cumulative_ratio = if cumulative_ratios.is_empty() {
        0.0
    } else {
        cumulative_ratios.iter().sum::<f64>() / (cumulative_ratios.len() as f64)
    };
    let geom_mean_cumulative_ratio = if let (Some(first), Some(last)) = (rows.first(), rows.last())
    {
        let steps = (rows.len() - 1) as f64;
        if steps > 0.0 && first.mean_circle_size > 0.0 {
            (last.mean_circle_size / first.mean_circle_size).powf(1.0 / steps)
        } else {
            0.0
        }
    } else {
        0.0
    };
    let mut first_non_decreasing_step = None;
    for i in 1..cumulative_ratios.len() {
        if cumulative_ratios[i] >= cumulative_ratios[i - 1] {
            first_non_decreasing_step = Some(i);
            break;
        }
    }
    let cumulative_strictly_decreasing = first_non_decreasing_step.is_none();

    LayerAuditSummary {
        cumulative_ratios,
        mean_cumulative_ratio,
        geom_mean_cumulative_ratio,
        exclusive_increments,
        exclusive_ratios,
        cumulative_strictly_decreasing,
        first_non_decreasing_step,
    }
}
