//! BioSystems 3 (2026) — Intelligence as High-Dimensional Coherence
//! (`doi:10.1016/j.biosystems.2026.105704`).
//!
//! Exact rational (`ℚ`) mirrors of `Published.Intelligence` plus floating-point evaluators
//! for §2.5 human cortex MEG numbers, §4.3 collapse energy (`1000 → 10`), §5.1 brain power
//! budget (`20 W` at `310 K`), §5.2 `I_gain(r)`, and exact 2D VAS BFS verifying minimum `8`
//! transitions (disproving published `4`).

use crate::error::{PaperError, Result};
use crate::rational::Rational;
use std::collections::{BTreeMap, VecDeque};

/// Exact rational critical observable dimension `D_crit = C_commit τ_e / (α h_track)` (§1.2).
pub fn d_crit_q(
    c_commit: Rational,
    tau_e: Rational,
    alpha: Rational,
    h_track: Rational,
) -> Result<Rational> {
    c_commit
        .checked_mul(tau_e)?
        .checked_div(alpha.checked_mul(h_track)?)
}

/// Exact rational dynamical entropy rate `H_dyn = α h_track D_eff / τ_e` (§1.2).
pub fn h_dyn_q(
    alpha: Rational,
    h_track: Rational,
    d_eff: Rational,
    tau_e: Rational,
) -> Result<Rational> {
    alpha
        .checked_mul(h_track)?
        .checked_mul(d_eff)?
        .checked_div(tau_e)
}

/// Exact rational MEG cortical heuristic `D_eff = sparsity * parcels * bands` (§2.5 Eq. 18).
pub fn meg_deff_q(sparsity: Rational, parcels: u64, bands: u64) -> Result<Rational> {
    sparsity
        .checked_mul(Rational::from_int(i128::from(parcels)))?
        .checked_mul(Rational::from_int(i128::from(bands)))
}

/// Exact BFS minimum number of steps from `(0, 0)` to `target` under the paper's 2D VAS
/// transitions `T₁=(0,+2), T₂=(0,-1), T₃=(+1,0), T₄=(+1,-1)` (§3.4–3.5).
pub fn vas_2d_paper_min_steps(target: (i64, i64)) -> Option<u32> {
    let mut dist: BTreeMap<(i64, i64), u32> = BTreeMap::new();
    let mut queue = VecDeque::new();
    dist.insert((0, 0), 0);
    queue.push_back((0_i64, 0_i64));
    let moves = [(0_i64, 2_i64), (0, -1), (1, 0), (1, -1)];
    while let Some((x, y)) = queue.pop_front() {
        let d = *dist.get(&(x, y))?;
        if (x, y) == target {
            return Some(d);
        }
        if d >= 20 {
            continue;
        }
        for (dx, dy) in moves {
            let nxt = (x + dx, y + dy);
            if nxt.0 >= 0
                && nxt.0 <= target.0 + 4
                && nxt.1 >= -4
                && nxt.1 <= target.1 + 4
                && let std::collections::btree_map::Entry::Vacant(e) = dist.entry(nxt)
            {
                e.insert(d + 1);
                queue.push_back(nxt);
            }
        }
    }
    None
}

/// Collapse information `ΔI = log₂(D_pre / D_post)` bits and Landauer energy in Joules (§4.3).
pub fn collapse_bits_and_energy(d_pre: f64, d_post: f64, temp_k: f64) -> Result<(f64, f64)> {
    if d_pre <= 0.0 || d_post <= 0.0 || temp_k <= 0.0 {
        return Err(PaperError::InvalidDomain(
            "D_pre, D_post, and temperature must be positive",
        ));
    }
    const K_B: f64 = 1.380_649e-23;
    let bits = (d_pre / d_post).log2();
    let energy = K_B * temp_k * core::f64::consts::LN_2 * bits;
    Ok((bits, energy))
}

/// Maximum thermodynamic bit rate `P_avail / (k_B T ln 2)` in bits/s (§5.1).
pub fn power_bit_rate_ceiling(power_w: f64, temp_k: f64) -> Result<f64> {
    if power_w <= 0.0 || temp_k <= 0.0 {
        return Err(PaperError::InvalidDomain(
            "power and temperature must be positive",
        ));
    }
    const K_B: f64 = 1.380_649e-23;
    Ok(power_w / (K_B * temp_k * core::f64::consts::LN_2))
}

/// Heuristic information gain `I_gain(r) = -log₂(1 - r²)` (§5.2, Eq. 29).
pub fn i_gain(r: f64) -> Result<f64> {
    if !(0.0..1.0).contains(&r) {
        return Err(PaperError::InvalidDomain("coherence r must lie in [0, 1)"));
    }
    Ok(-(1.0 - r * r).log2())
}
