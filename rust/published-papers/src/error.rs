//! Typed error enum for `published-papers`.

use core::fmt;

/// Errors returned by exact rational and floating-point paper computations.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PaperError {
    /// Division by zero or invalid zero denominator.
    ZeroDenominator,
    /// Arithmetic overflow in exact 128-bit integer arithmetic.
    Overflow,
    /// Parameter outside the domain required by the published formula.
    InvalidDomain(&'static str),
    /// Malformed or unexpected JSON structure while parsing golden vectors.
    JsonParse(String),
}

impl fmt::Display for PaperError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::ZeroDenominator => write!(f, "zero denominator"),
            Self::Overflow => write!(f, "exact integer arithmetic overflow"),
            Self::InvalidDomain(msg) => write!(f, "invalid parameter domain: {msg}"),
            Self::JsonParse(msg) => write!(f, "JSON parse error: {msg}"),
        }
    }
}

impl std::error::Error for PaperError {}

/// Convenience result alias for `published-papers`.
pub type Result<T> = core::result::Result<T, PaperError>;
