//! Exact reduced rational arithmetic matching Lean's `ℚ`.

use serde::{Deserialize, Serialize};
use std::cmp::Ordering;
use std::ops::{Add, Div, Mul, Neg, Sub};

/// Reduced rational number `num / den` with strictly positive denominator `den > 0`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct Rat {
    /// Numerator in lowest terms.
    pub num: i128,
    /// Strictly positive denominator in lowest terms.
    pub den: i128,
}

fn gcd_u128(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

impl Rat {
    /// Zero (`0 / 1`).
    pub const ZERO: Self = Self { num: 0, den: 1 };
    /// One (`1 / 1`).
    pub const ONE: Self = Self { num: 1, den: 1 };

    /// Construct a reduced rational, rejecting a zero denominator.
    pub fn new(num: i128, den: i128) -> Result<Self, String> {
        if den == 0 {
            return Err("rational denominator must be nonzero".to_owned());
        }
        let (n, d) = if den < 0 { (-num, -den) } else { (num, den) };
        if n == 0 {
            return Ok(Self::ZERO);
        }
        let g = gcd_u128(n.unsigned_abs(), d.unsigned_abs()) as i128;
        Ok(Self {
            num: n / g,
            den: d / g,
        })
    }

    /// Construct a rational from an integer.
    pub const fn from_int(n: i128) -> Self {
        Self { num: n, den: 1 }
    }

    /// Construct a rational from an unsigned integer.
    pub const fn from_usize(n: usize) -> Self {
        Self {
            num: n as i128,
            den: 1,
        }
    }

    /// Validate and normalize a deserialized rational.
    pub fn normalized(self) -> Result<Self, String> {
        Self::new(self.num, self.den)
    }

    /// Square `self * self`.
    pub fn sq(self) -> Self {
        self * self
    }

    /// Convert to IEEE-754 `f64`.
    pub fn to_f64(self) -> f64 {
        (self.num as f64) / (self.den as f64)
    }

    /// Checked division rejecting zero divisor.
    pub fn checked_div(self, rhs: Self) -> Result<Self, String> {
        if rhs.num == 0 {
            return Err("division by zero rational".to_owned());
        }
        Self::new(self.num * rhs.den, self.den * rhs.num)
    }
}

impl Ord for Rat {
    fn cmp(&self, other: &Self) -> Ordering {
        (self.num * other.den).cmp(&(other.num * self.den))
    }
}

impl PartialOrd for Rat {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Add for Rat {
    type Output = Self;

    fn add(self, rhs: Self) -> Self::Output {
        let num = self.num * rhs.den + rhs.num * self.den;
        let den = self.den * rhs.den;
        let g = gcd_u128(num.unsigned_abs(), den.unsigned_abs()) as i128;
        Self {
            num: num / g,
            den: den / g,
        }
    }
}

impl Sub for Rat {
    type Output = Self;

    fn sub(self, rhs: Self) -> Self::Output {
        let num = self.num * rhs.den - rhs.num * self.den;
        let den = self.den * rhs.den;
        if num == 0 {
            return Self::ZERO;
        }
        let g = gcd_u128(num.unsigned_abs(), den.unsigned_abs()) as i128;
        Self {
            num: num / g,
            den: den / g,
        }
    }
}

impl Mul for Rat {
    type Output = Self;

    fn mul(self, rhs: Self) -> Self::Output {
        let num = self.num * rhs.num;
        if num == 0 {
            return Self::ZERO;
        }
        let den = self.den * rhs.den;
        let g = gcd_u128(num.unsigned_abs(), den.unsigned_abs()) as i128;
        Self {
            num: num / g,
            den: den / g,
        }
    }
}

impl Div for Rat {
    type Output = Self;

    fn div(self, rhs: Self) -> Self::Output {
        let (num, den) = if rhs.num < 0 {
            (-self.num * rhs.den, -self.den * rhs.num)
        } else {
            (self.num * rhs.den, self.den * rhs.num)
        };
        if num == 0 {
            return Self::ZERO;
        }
        let g = gcd_u128(num.unsigned_abs(), den.unsigned_abs()) as i128;
        Self {
            num: num / g,
            den: den / g,
        }
    }
}

impl Neg for Rat {
    type Output = Self;

    fn neg(self) -> Self::Output {
        Self {
            num: -self.num,
            den: self.den,
        }
    }
}
