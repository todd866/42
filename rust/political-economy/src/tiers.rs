//! Five-tier multilevel population structure mirroring `PoliticalEconomy.Tiers`.

use serde::{Deserialize, Serialize};

/// Five nested social tiers from individual to state.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Tier {
    /// Individual level (`⊥`, index 0).
    Individual = 0,
    /// Household / immediate unit (index 1).
    Unit = 1,
    /// Local band / kin cluster (index 2).
    Band = 2,
    /// Community / settlement (index 3).
    Community = 3,
    /// State tier (`⊤`, index 4).
    State = 4,
}

impl Tier {
    /// All five tiers in order from finest to coarsest.
    pub const ALL: [Self; 5] = [
        Self::Individual,
        Self::Unit,
        Self::Band,
        Self::Community,
        Self::State,
    ];

    /// The four sub-state tiers.
    pub const LOWER: [Self; 4] = [Self::Individual, Self::Unit, Self::Band, Self::Community];

    /// Numeric tier index in `0..=4`.
    pub const fn index(self) -> usize {
        self as usize
    }

    /// Lowercase CSV/JSON label.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Individual => "individual",
            Self::Unit => "unit",
            Self::Band => "band",
            Self::Community => "community",
            Self::State => "state",
        }
    }
}

/// Epistemic status tag separating proved structural relations from empirical conjectures.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ClaimStatus {
    /// Structural theorem checked in Lean 4.
    Proved,
    /// Empirical or historical parameterisation.
    Conjecture,
}
