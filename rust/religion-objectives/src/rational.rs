//! Exact reduced rational numbers serialized as `{ "num": i128, "den": i128 }`.

use crate::{Error, Result};
use published_papers::Rational as Exact;
use serde::{Deserialize, Serialize};
use std::fmt;

/// Reduced rational with a signed 128-bit numerator and positive denominator.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(try_from = "Parts", into = "Parts")]
pub struct Rational(Exact);

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Parts {
    num: i128,
    den: i128,
}

impl TryFrom<Parts> for Rational {
    type Error = Error;

    fn try_from(parts: Parts) -> Result<Self> {
        Self::new(parts.num, parts.den)
    }
}

impl From<Rational> for Parts {
    fn from(q: Rational) -> Self {
        Self {
            num: q.0.num(),
            den: q.0.den() as i128,
        }
    }
}

impl fmt::Display for Rational {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.denominator() == 1 {
            write!(f, "{}", self.numerator())
        } else {
            write!(f, "{}/{}", self.numerator(), self.denominator())
        }
    }
}

impl Rational {
    /// Zero (`0/1`).
    pub const ZERO: Self = Self(Exact::ZERO);
    /// One (`1/1`).
    pub const ONE: Self = Self(Exact::ONE);

    /// Construct a reduced fraction.
    pub fn new(num: i128, den: i128) -> Result<Self> {
        let q = Exact::new(num, den)?;
        i128::try_from(q.den()).map_err(|_| Error::Overflow)?;
        Ok(Self(q))
    }

    /// Construct an integer rational.
    pub const fn integer(value: i128) -> Self {
        Self(Exact::from_int(value))
    }

    /// Signed numerator.
    pub fn numerator(self) -> i128 {
        self.0.num()
    }

    /// Positive denominator.
    pub fn denominator(self) -> u128 {
        self.0.den()
    }

    /// Convert to IEEE 754 `f64`.
    pub fn to_f64(self) -> f64 {
        self.0.to_f64()
    }

    /// Negation with checked arithmetic.
    pub fn checked_neg(self) -> Result<Self> {
        Self::ZERO.checked_sub(self)
    }

    /// Absolute value with checked arithmetic.
    pub fn checked_abs(self) -> Result<Self> {
        if self < Self::ZERO {
            self.checked_neg()
        } else {
            Ok(self)
        }
    }

    /// Checked addition.
    pub fn checked_add(self, rhs: Self) -> Result<Self> {
        self.0.checked_add(rhs.0).map(Self)
    }

    /// Checked subtraction.
    pub fn checked_sub(self, rhs: Self) -> Result<Self> {
        self.0.checked_sub(rhs.0).map(Self)
    }

    /// Checked multiplication.
    pub fn checked_mul(self, rhs: Self) -> Result<Self> {
        self.0.checked_mul(rhs.0).map(Self)
    }

    /// Checked division.
    pub fn checked_div(self, rhs: Self) -> Result<Self> {
        self.0.checked_div(rhs.0).map(Self)
    }

    /// Checked non-negative integer power.
    pub fn checked_pow(self, exp: u32) -> Result<Self> {
        let mut acc = Self::ONE;
        for _ in 0..exp {
            acc = acc.checked_mul(self)?;
        }
        Ok(acc)
    }
}
