//! Ordinary least squares, reduced major axis, prediction intervals, and multiple regression.
//!
//! All formulas match the Lean specifications in `Anthro.SocialBrain.Extrapolation` and
//! `Anthro.SocialBrain.Confounds` using only the Rust standard library.

/// Result of a simple bivariate ordinary least squares (and reduced major axis) fit.
#[derive(Debug, Clone, PartialEq)]
pub struct OlsFit {
    /// Sample size `n`.
    pub n: usize,
    /// Sample mean of predictor `x`.
    pub mean_x: f64,
    /// Sample mean of response `y`.
    pub mean_y: f64,
    /// Sum of squared deviations `S_xx = sum (x_i - mean_x)^2`.
    pub sxx: f64,
    /// Sum of squared deviations `S_yy = sum (y_i - mean_y)^2`.
    pub syy: f64,
    /// Sum of cross-products `S_xy = sum (x_i - mean_x)(y_i - mean_y)`.
    pub sxy: f64,
    /// OLS slope `S_xy / S_xx`.
    pub slope: f64,
    /// OLS intercept `mean_y - slope * mean_x`.
    pub intercept: f64,
    /// Coefficient of determination `R^2 = S_xy^2 / (S_xx * S_yy)`.
    pub r_squared: f64,
    /// Residual sum of squares `SSE = sum (y_i - y_hat_i)^2`.
    pub sse: f64,
    /// Unbiased residual variance estimate `s^2 = SSE / (n - 2)`.
    pub s_squared: f64,
    /// Reduced major axis slope `sign(S_xy) * sqrt(S_yy / S_xx)`.
    pub rma_slope: f64,
    /// Reduced major axis intercept `mean_y - rma_slope * mean_x`.
    pub rma_intercept: f64,
}

/// Prediction and confidence intervals at a query point `x0`, on log10 and original scales.
#[derive(Debug, Clone, PartialEq)]
pub struct PredictionInterval {
    /// Query predictor value on the regression scale (e.g. `log10(CR)`).
    pub x0: f64,
    /// Predicted mean response on the regression scale `intercept + slope * x0`.
    pub y_hat: f64,
    /// Leverage `1/n + (x0 - mean_x)^2 / S_xx`.
    pub leverage: f64,
    /// Prediction variance factor `1 + leverage`.
    pub pred_var_factor: f64,
    /// Variance of the conditional mean estimator `s^2 * leverage`.
    pub mean_var: f64,
    /// Variance of the prediction error `s^2 * (1 + leverage)`.
    pub pred_var: f64,
    /// Standard error of the conditional mean `sqrt(mean_var)`.
    pub se_mean: f64,
    /// Standard error of a new observation `sqrt(pred_var)`.
    pub se_pred: f64,
    /// Critical `t` quantile used for the interval.
    pub t_crit: f64,
    /// Half-width on the regression scale for the mean confidence interval.
    pub mean_half_width: f64,
    /// Half-width on the regression scale for the prediction interval.
    pub pred_half_width: f64,
    /// Back-transformed point prediction `base^y_hat`.
    pub point_orig: f64,
    /// Back-transformed confidence interval for the conditional mean `(lower, upper)`.
    pub ci_orig: (f64, f64),
    /// Back-transformed prediction interval for a new observation `(lower, upper)`.
    pub pi_orig: (f64, f64),
    /// Multiplicative prediction factor `base^pred_half_width`.
    pub mult_factor: f64,
    /// Upper arm on the original scale `pi_orig.1 - point_orig`.
    pub upper_arm: f64,
    /// Lower arm on the original scale `point_orig - pi_orig.0`.
    pub lower_arm: f64,
    /// RMA point prediction on the original scale `base^(rma_intercept + rma_slope * x0)`.
    pub rma_point_orig: f64,
}

/// Multiple OLS regression fit `y = X beta + e` (column 0 is typically the intercept `1.0`).
#[derive(Debug, Clone, PartialEq)]
pub struct MultipleOlsFit {
    /// Sample size `n`.
    pub n: usize,
    /// Number of parameters `p` (including intercept).
    pub p: usize,
    /// Estimated regression coefficients `beta`.
    pub beta: Vec<f64>,
    /// Inverse Gram matrix `(X^T X)^{-1}` in row-major `p x p` order.
    pub xtx_inv: Vec<f64>,
    /// Residual sum of squares.
    pub sse: f64,
    /// Total sum of squares around `mean_y`.
    pub sst: f64,
    /// Unbiased residual variance `SSE / (n - p)`.
    pub s_squared: f64,
    /// Coefficient of determination `1 - SSE / SST`.
    pub r_squared: f64,
    /// Standard errors of each coefficient `sqrt(s^2 * (X^T X)^{-1}_{jj})`.
    pub se_beta: Vec<f64>,
    /// `t`-statistics `beta_j / se_beta_j`.
    pub t_stats: Vec<f64>,
}

/// Errors returned by regression and numerical routines.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RegressionError {
    /// Input arrays have mismatched lengths or too few observations (`n < 3` for simple OLS).
    InsufficientData(&'static str),
    /// Predictor variance is zero (`S_xx == 0`) or design matrix is singular.
    SingularDesign(&'static str),
    /// Invalid statistical parameter (e.g. `df == 0`, `base <= 1`).
    InvalidParameter(&'static str),
}

impl std::fmt::Display for RegressionError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::InsufficientData(msg)
            | Self::SingularDesign(msg)
            | Self::InvalidParameter(msg) => f.write_str(msg),
        }
    }
}

impl std::error::Error for RegressionError {}

/// Fit bivariate ordinary least squares and reduced major axis regressions.
pub fn fit_ols(xs: &[f64], ys: &[f64]) -> Result<OlsFit, RegressionError> {
    if xs.len() != ys.len() {
        return Err(RegressionError::InsufficientData(
            "x and y vectors have different lengths",
        ));
    }
    let n = xs.len();
    if n < 3 {
        return Err(RegressionError::InsufficientData(
            "simple OLS prediction interval requires at least 3 observations",
        ));
    }
    let nf = n as f64;
    let mean_x = xs.iter().sum::<f64>() / nf;
    let mean_y = ys.iter().sum::<f64>() / nf;

    let mut sxx = 0.0;
    let mut syy = 0.0;
    let mut sxy = 0.0;
    for (&x, &y) in xs.iter().zip(ys.iter()) {
        let dx = x - mean_x;
        let dy = y - mean_y;
        sxx += dx * dx;
        syy += dy * dy;
        sxy += dx * dy;
    }
    if sxx <= 0.0 || !sxx.is_finite() {
        return Err(RegressionError::SingularDesign(
            "predictor variance S_xx is zero or non-finite",
        ));
    }
    let slope = sxy / sxx;
    let intercept = mean_y - slope * mean_x;
    let sse = xs
        .iter()
        .zip(ys.iter())
        .map(|(&x, &y)| {
            let e = y - (intercept + slope * x);
            e * e
        })
        .sum::<f64>();
    let s_squared = sse / ((n - 2) as f64);
    let r_squared = if syy > 0.0 {
        (sxy * sxy) / (sxx * syy)
    } else {
        0.0
    };
    let sign = if sxy < 0.0 { -1.0 } else { 1.0 };
    let rma_slope = sign * (syy / sxx).sqrt();
    let rma_intercept = mean_y - rma_slope * mean_x;

    Ok(OlsFit {
        n,
        mean_x,
        mean_y,
        sxx,
        syy,
        sxy,
        slope,
        intercept,
        r_squared,
        sse,
        s_squared,
        rma_slope,
        rma_intercept,
    })
}

impl OlsFit {
    /// Compute confidence and prediction intervals at `x0` for a given critical `t` and log base.
    pub fn predict_with_t(
        &self,
        x0: f64,
        t_crit: f64,
        base: f64,
    ) -> Result<PredictionInterval, RegressionError> {
        if !(base > 1.0 && base.is_finite()) {
            return Err(RegressionError::InvalidParameter("log base must exceed 1"));
        }
        if !(t_crit >= 0.0 && t_crit.is_finite()) {
            return Err(RegressionError::InvalidParameter(
                "critical t must be finite and non-negative",
            ));
        }
        let y_hat = self.intercept + self.slope * x0;
        let dx0 = x0 - self.mean_x;
        let leverage = (1.0 / (self.n as f64)) + (dx0 * dx0) / self.sxx;
        let pred_var_factor = 1.0 + leverage;
        let mean_var = self.s_squared * leverage;
        let pred_var = self.s_squared * pred_var_factor;
        let se_mean = mean_var.sqrt();
        let se_pred = pred_var.sqrt();
        let mean_half_width = t_crit * se_mean;
        let pred_half_width = t_crit * se_pred;
        let point_orig = base.powf(y_hat);
        let ci_orig = (
            base.powf(y_hat - mean_half_width),
            base.powf(y_hat + mean_half_width),
        );
        let pi_orig = (
            base.powf(y_hat - pred_half_width),
            base.powf(y_hat + pred_half_width),
        );
        let mult_factor = base.powf(pred_half_width);
        let upper_arm = pi_orig.1 - point_orig;
        let lower_arm = point_orig - pi_orig.0;
        let rma_y_hat = self.rma_intercept + self.rma_slope * x0;
        let rma_point_orig = base.powf(rma_y_hat);

        Ok(PredictionInterval {
            x0,
            y_hat,
            leverage,
            pred_var_factor,
            mean_var,
            pred_var,
            se_mean,
            se_pred,
            t_crit,
            mean_half_width,
            pred_half_width,
            point_orig,
            ci_orig,
            pi_orig,
            mult_factor,
            upper_arm,
            lower_arm,
            rma_point_orig,
        })
    }

    /// Compute two-sided 95% confidence and prediction intervals on the `log10` scale.
    pub fn predict_95_log10(&self, x0: f64) -> Result<PredictionInterval, RegressionError> {
        let t = t_crit_two_sided_95(self.n - 2)?;
        self.predict_with_t(x0, t, 10.0)
    }
}

/// Fit multiple OLS regression `y = X beta + e` using Gaussian elimination with partial pivoting.
pub fn fit_multiple_ols(rows: &[Vec<f64>], ys: &[f64]) -> Result<MultipleOlsFit, RegressionError> {
    let n = rows.len();
    if n != ys.len() || n == 0 {
        return Err(RegressionError::InsufficientData(
            "design matrix rows and response length mismatch or empty",
        ));
    }
    let p = rows[0].len();
    if p == 0 || n <= p {
        return Err(RegressionError::InsufficientData(
            "multiple OLS requires strictly more observations than parameters",
        ));
    }
    if rows.iter().any(|r| r.len() != p) {
        return Err(RegressionError::InsufficientData(
            "inconsistent row width in design matrix",
        ));
    }

    let mut xtx = vec![0.0; p * p];
    let mut xty = vec![0.0; p];
    for (row, &y) in rows.iter().zip(ys.iter()) {
        for j in 0..p {
            xty[j] += row[j] * y;
            for k in 0..p {
                xtx[j * p + k] += row[j] * row[k];
            }
        }
    }

    let xtx_inv = invert_matrix(&xtx, p)?;
    let mut beta = vec![0.0; p];
    for j in 0..p {
        let mut acc = 0.0;
        for k in 0..p {
            acc += xtx_inv[j * p + k] * xty[k];
        }
        beta[j] = acc;
    }

    let mean_y = ys.iter().sum::<f64>() / (n as f64);
    let mut sse = 0.0;
    let mut sst = 0.0;
    for (row, &y) in rows.iter().zip(ys.iter()) {
        let y_hat: f64 = row.iter().zip(beta.iter()).map(|(x, b)| x * b).sum();
        let e = y - y_hat;
        sse += e * e;
        let dy = y - mean_y;
        sst += dy * dy;
    }
    let s_squared = sse / ((n - p) as f64);
    let r_squared = if sst > 0.0 { 1.0 - sse / sst } else { 0.0 };
    let mut se_beta = vec![0.0; p];
    let mut t_stats = vec![0.0; p];
    for j in 0..p {
        let se = (s_squared * xtx_inv[j * p + j]).max(0.0).sqrt();
        se_beta[j] = se;
        t_stats[j] = if se > 0.0 { beta[j] / se } else { 0.0 };
    }

    Ok(MultipleOlsFit {
        n,
        p,
        beta,
        xtx_inv,
        sse,
        sst,
        s_squared,
        r_squared,
        se_beta,
        t_stats,
    })
}

/// Prediction and confidence intervals for a multiple OLS query on the `log10` scale.
#[derive(Debug, Clone, PartialEq)]
pub struct MultiplePrediction {
    /// Back-transformed point prediction `10^y_hat`.
    pub point: f64,
    /// Back-transformed 95% confidence interval for the conditional mean.
    pub ci: (f64, f64),
    /// Back-transformed 95% prediction interval for a new observation.
    pub pi: (f64, f64),
    /// Query leverage `x0^T (X^T X)^{-1} x0`.
    pub leverage: f64,
}

impl MultipleOlsFit {
    /// Predict at a new covariate vector `x0` on the `log10` scale.
    pub fn predict_95_log10(&self, x0: &[f64]) -> Result<MultiplePrediction, RegressionError> {
        if x0.len() != self.p {
            return Err(RegressionError::InvalidParameter(
                "query vector length must match parameter count",
            ));
        }
        let y_hat: f64 = x0.iter().zip(self.beta.iter()).map(|(x, b)| x * b).sum();
        let mut leverage = 0.0;
        for j in 0..self.p {
            for k in 0..self.p {
                leverage += x0[j] * self.xtx_inv[j * self.p + k] * x0[k];
            }
        }
        let t = t_crit_two_sided_95(self.n - self.p)?;
        let se_mean = (self.s_squared * leverage).max(0.0).sqrt();
        let se_pred = (self.s_squared * (1.0 + leverage)).max(0.0).sqrt();
        let point = 10.0_f64.powf(y_hat);
        let ci = (
            10.0_f64.powf(y_hat - t * se_mean),
            10.0_f64.powf(y_hat + t * se_mean),
        );
        let pi = (
            10.0_f64.powf(y_hat - t * se_pred),
            10.0_f64.powf(y_hat + t * se_pred),
        );
        Ok(MultiplePrediction {
            point,
            ci,
            pi,
            leverage,
        })
    }
}

/// Invert a `p x p` matrix via Gauss-Jordan elimination with partial pivoting.
fn invert_matrix(mat: &[f64], p: usize) -> Result<Vec<f64>, RegressionError> {
    let mut aug = vec![0.0; p * (2 * p)];
    for r in 0..p {
        for c in 0..p {
            aug[r * (2 * p) + c] = mat[r * p + c];
        }
        aug[r * (2 * p) + p + r] = 1.0;
    }
    for col in 0..p {
        let mut pivot_row = col;
        let mut best = aug[col * (2 * p) + col].abs();
        for r in (col + 1)..p {
            let v = aug[r * (2 * p) + col].abs();
            if v > best {
                best = v;
                pivot_row = r;
            }
        }
        if best < 1e-14 || !best.is_finite() {
            return Err(RegressionError::SingularDesign(
                "normal equations matrix is singular",
            ));
        }
        if pivot_row != col {
            for c in 0..(2 * p) {
                aug.swap(col * (2 * p) + c, pivot_row * (2 * p) + c);
            }
        }
        let piv = aug[col * (2 * p) + col];
        for c in 0..(2 * p) {
            aug[col * (2 * p) + c] /= piv;
        }
        for r in 0..p {
            if r != col {
                let factor = aug[r * (2 * p) + col];
                for c in 0..(2 * p) {
                    aug[r * (2 * p) + c] -= factor * aug[col * (2 * p) + c];
                }
            }
        }
    }
    let mut inv = vec![0.0; p * p];
    for r in 0..p {
        for c in 0..p {
            inv[r * p + c] = aug[r * (2 * p) + p + c];
        }
    }
    Ok(inv)
}

/// Lanczos approximation to `ln(Gamma(z))` for `z > 0`.
fn ln_gamma(z: f64) -> f64 {
    const COEFFS: [f64; 9] = [
        0.999_999_999_999_809_9,
        676.520_368_121_885_1,
        -1_259.139_216_722_402_8,
        771.323_428_777_653_1,
        -176.615_029_162_140_6,
        12.507_343_278_686_905,
        -0.138_571_095_265_720_12,
        9.984_369_578_019_572e-6,
        1.505_632_735_149_311_6e-7,
    ];
    let z = z - 1.0;
    let mut x = COEFFS[0];
    for (i, &c) in COEFFS.iter().enumerate().skip(1) {
        x += c / (z + i as f64);
    }
    let t = z + 7.5;
    0.5 * (2.0 * std::f64::consts::PI).ln() + (z + 0.5) * t.ln() - t + x.ln()
}

/// Continued-fraction evaluation of the regularized incomplete beta function `I_x(a, b)`.
fn betacf(a: f64, b: f64, x: f64) -> f64 {
    const MAX_IT: usize = 200;
    const EPS: f64 = 3.0e-14;
    const FPMIN: f64 = 1.0e-300;
    let qab = a + b;
    let qap = a + 1.0;
    let qam = a - 1.0;
    let mut c = 1.0;
    let mut d = 1.0 - qab * x / qap;
    if d.abs() < FPMIN {
        d = FPMIN;
    }
    d = 1.0 / d;
    let mut h = d;
    for m in 1..=MAX_IT {
        let mf = m as f64;
        let m2 = 2.0 * mf;
        let aa = mf * (b - mf) * x / ((qam + m2) * (a + m2));
        d = 1.0 + aa * d;
        if d.abs() < FPMIN {
            d = FPMIN;
        }
        c = 1.0 + aa / c;
        if c.abs() < FPMIN {
            c = FPMIN;
        }
        d = 1.0 / d;
        h *= d * c;
        let aa2 = -(a + mf) * (qab + mf) * x / ((a + m2) * (qap + m2));
        d = 1.0 + aa2 * d;
        if d.abs() < FPMIN {
            d = FPMIN;
        }
        c = 1.0 + aa2 / c;
        if c.abs() < FPMIN {
            c = FPMIN;
        }
        d = 1.0 / d;
        let del = d * c;
        h *= del;
        if (del - 1.0).abs() < EPS {
            break;
        }
    }
    h
}

/// Regularized incomplete beta function `I_x(a, b)` for `0 <= x <= 1`, `a > 0`, `b > 0`.
fn reg_incomplete_beta(a: f64, b: f64, x: f64) -> f64 {
    if x <= 0.0 {
        return 0.0;
    }
    if x >= 1.0 {
        return 1.0;
    }
    let bt = (ln_gamma(a + b) - ln_gamma(a) - ln_gamma(b) + a * x.ln() + b * (1.0 - x).ln()).exp();
    if x < (a + 1.0) / (a + b + 2.0) {
        bt * betacf(a, b, x) / a
    } else {
        1.0 - bt * betacf(b, a, 1.0 - x) / b
    }
}

/// Two-sided Student-`t` tail probability `P(|T_df| >= t)` for `t >= 0`.
pub fn student_t_two_sided_p(t: f64, df: usize) -> Result<f64, RegressionError> {
    if df == 0 {
        return Err(RegressionError::InvalidParameter(
            "degrees of freedom must be positive",
        ));
    }
    let v = df as f64;
    let x = v / (v + t * t);
    Ok(reg_incomplete_beta(0.5 * v, 0.5, x))
}

/// Exact two-sided 95% Student-`t` critical value `t_{0.975, df}` by bisection.
pub fn t_crit_two_sided_95(df: usize) -> Result<f64, RegressionError> {
    if df == 0 {
        return Err(RegressionError::InvalidParameter(
            "degrees of freedom must be positive",
        ));
    }
    let target = 0.05;
    let mut lo = 0.0_f64;
    let mut hi = 20.0_f64;
    while student_t_two_sided_p(hi, df)? > target {
        hi *= 2.0;
    }
    for _ in 0..80 {
        let mid = 0.5 * (lo + hi);
        if student_t_two_sided_p(mid, df)? > target {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    Ok(0.5 * (lo + hi))
}

/// Pearson sample correlation between two slices.
pub fn pearson_r(xs: &[f64], ys: &[f64]) -> Result<f64, RegressionError> {
    if xs.len() != ys.len() || xs.len() < 2 {
        return Err(RegressionError::InsufficientData(
            "correlation requires equal-length vectors of length >= 2",
        ));
    }
    let n = xs.len() as f64;
    let mx = xs.iter().sum::<f64>() / n;
    let my = ys.iter().sum::<f64>() / n;
    let mut sxx = 0.0;
    let mut syy = 0.0;
    let mut sxy = 0.0;
    for (&x, &y) in xs.iter().zip(ys.iter()) {
        let dx = x - mx;
        let dy = y - my;
        sxx += dx * dx;
        syy += dy * dy;
        sxy += dx * dy;
    }
    if sxx <= 0.0 || syy <= 0.0 {
        return Err(RegressionError::SingularDesign(
            "zero variance in correlation input",
        ));
    }
    Ok(sxy / (sxx * syy).sqrt())
}
