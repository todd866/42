//! Fixed rational golden vectors shared between Rust and Lean.
//!
//! Every expected value here is proved symbolically in
//! `Anthro.SocialBrain.Extrapolation` and `Anthro.SocialBrain.LayerAudit`.

use crate::layers::theoretical_cumulative_ratio;
use crate::ols::{OlsFit, PredictionInterval, RegressionError, fit_ols};

/// Exact OLS golden vector matching `Anthro.SocialBrain.Extrapolation.golden_ols_check`.
///
/// Sample: `xs = [-1, 0, 1, 2]`, `ys = [0, 2, 1, 3]`, query `x0 = 3`, `t = 2`, base `2`.
/// Exact rational outputs:
/// - `mean_x = 1/2`, `mean_y = 3/2`, `S_xx = 5`, `S_yy = 5`, `S_xy = 4`
/// - `slope = 4/5`, `intercept = 11/10`, `R^2 = 16/25`
/// - `SSE = 9/5`, `s^2 = 9/10`
/// - at `x0 = 3`: `y_hat = 7/2`, `leverage = 3/2`, `pred_var_factor = 5/2`,
///   `pred_var = 9/4`, `se_pred = 3/2`, `pred_half_width = 3`
/// - on base-2 original scale: `mult_factor = 8`, `upper / lower = 64`.
pub fn golden_ols_vector() -> Result<(OlsFit, PredictionInterval), RegressionError> {
    let xs = [-1.0, 0.0, 1.0, 2.0];
    let ys = [0.0, 2.0, 1.0, 3.0];
    let fit = fit_ols(&xs, &ys)?;
    let pi = fit.predict_with_t(3.0, 2.0, 2.0)?;
    Ok((fit, pi))
}

/// Exact cumulative layer ratios at `r = 3` for `k = 0..=4`,
/// matching `Anthro.SocialBrain.LayerAudit.golden_cumulative_ratio_three`.
///
/// Exact rational values: `[4, 13/4, 40/13, 121/40, 364/121]`.
pub fn golden_layer_ratios_three() -> [f64; 5] {
    [
        theoretical_cumulative_ratio(3.0, 0),
        theoretical_cumulative_ratio(3.0, 1),
        theoretical_cumulative_ratio(3.0, 2),
        theoretical_cumulative_ratio(3.0, 3),
        theoretical_cumulative_ratio(3.0, 4),
    ]
}
