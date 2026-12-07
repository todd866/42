//! # `published-papers`
//!
//! Zero-dependency Rust computational mirror of Ian Todd's published papers,
//! anchored bit-for-bit to Lean 4 `#eval` golden vectors exported from
//! the formal Lean 4 golden vectors.

#![forbid(unsafe_code)]
#![deny(missing_docs)]

pub mod beyond_bayesian;
pub mod coherence_time;
pub mod error;
pub mod falsifiability;
pub mod intelligence;
pub mod ipi_thermodynamic_foundation;
pub mod json;
pub mod maxwell_timing;
pub mod rational;

pub use error::{PaperError, Result};
pub use rational::Rational;
