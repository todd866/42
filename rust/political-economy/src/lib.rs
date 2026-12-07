//! Multilevel political economy models and simulators verified against Lean 4.

pub mod authority;
pub mod channel;
pub mod debt;
pub mod history;
pub mod honour;
pub mod lifecycle;
pub mod monopoly;
pub mod rational;
pub mod religion;
pub mod rules;
pub mod scapegoat;
pub mod signal;
pub mod stack;
pub mod synchrony;
pub mod tiers;
pub mod weapons;

pub use published_papers::{PaperError as Error, Result};
pub use rational::Rational;
pub use tiers::{ClaimStatus, Tier};
