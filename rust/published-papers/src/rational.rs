//! Exact canonical rational numbers (`ℚ`) matching Lean 4 `Rat` bit-for-bit.
//!
//! Every [`Rational`] is reduced to lowest terms with strictly positive denominator
//! (`den > 0`, `gcd(|num|, den) == 1`, and `0` represented as `0 / 1`), mirroring Lean 4's
//! canonical `Rat` representation (`q.num : Int`, `q.den : Nat`).

use crate::error::{PaperError, Result};
use core::cmp::Ordering;
use core::fmt;

/// Canonical reduced rational `num / den` with `den > 0` and `gcd(|num|, den) = 1`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Rational {
    num: i128,
    den: u128,
}

fn gcd_u128(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

impl Rational {
    /// Additive identity `0 / 1`.
    pub const ZERO: Self = Self { num: 0, den: 1 };
    /// Multiplicative identity `1 / 1`.
    pub const ONE: Self = Self { num: 1, den: 1 };

    /// Construct a reduced canonical rational from numerator and denominator.
    pub fn new(num: i128, den: i128) -> Result<Self> {
        if den == 0 {
            return Err(PaperError::ZeroDenominator);
        }
        if num == 0 {
            return Ok(Self::ZERO);
        }
        let (signed_num, abs_den) = if den < 0 {
            let n = num.checked_neg().ok_or(PaperError::Overflow)?;
            (n, den.unsigned_abs())
        } else {
            (num, den.unsigned_abs())
        };
        let g = gcd_u128(signed_num.unsigned_abs(), abs_den);
        let g_i128 = i128::try_from(g).map_err(|_| PaperError::Overflow)?;
        Ok(Self {
            num: signed_num / g_i128,
            den: abs_den / g,
        })
    }

    /// Construct an integer rational `n / 1`.
    #[must_use]
    pub const fn from_int(n: i128) -> Self {
        Self { num: n, den: 1 }
    }

    /// Canonical signed numerator.
    #[must_use]
    pub const fn num(self) -> i128 {
        self.num
    }

    /// Canonical strictly positive denominator.
    #[must_use]
    pub const fn den(self) -> u128 {
        self.den
    }

    /// Convert to IEEE 754 `f64`.
    #[must_use]
    pub fn to_f64(self) -> f64 {
        (self.num as f64) / (self.den as f64)
    }

    /// Checked addition `self + rhs`.
    pub fn checked_add(self, rhs: Self) -> Result<Self> {
        let d1 = i128::try_from(self.den).map_err(|_| PaperError::Overflow)?;
        let d2 = i128::try_from(rhs.den).map_err(|_| PaperError::Overflow)?;
        let lhs_term = self.num.checked_mul(d2).ok_or(PaperError::Overflow)?;
        let rhs_term = rhs.num.checked_mul(d1).ok_or(PaperError::Overflow)?;
        let num = lhs_term.checked_add(rhs_term).ok_or(PaperError::Overflow)?;
        let den = d1.checked_mul(d2).ok_or(PaperError::Overflow)?;
        Self::new(num, den)
    }

    /// Checked subtraction `self - rhs`.
    pub fn checked_sub(self, rhs: Self) -> Result<Self> {
        let neg = rhs.checked_neg()?;
        self.checked_add(neg)
    }

    /// Checked negation `-self`.
    pub fn checked_neg(self) -> Result<Self> {
        let n = self.num.checked_neg().ok_or(PaperError::Overflow)?;
        Ok(Self {
            num: n,
            den: self.den,
        })
    }

    /// Checked multiplication `self * rhs` with cross-cancellation to avoid overflow.
    pub fn checked_mul(self, rhs: Self) -> Result<Self> {
        if self.num == 0 || rhs.num == 0 {
            return Ok(Self::ZERO);
        }
        let g1 = gcd_u128(self.num.unsigned_abs(), rhs.den);
        let g2 = gcd_u128(rhs.num.unsigned_abs(), self.den);
        let g1_i = i128::try_from(g1).map_err(|_| PaperError::Overflow)?;
        let g2_i = i128::try_from(g2).map_err(|_| PaperError::Overflow)?;
        let a = self.num / g1_i;
        let b = rhs.num / g2_i;
        let d1 = self.den / g2;
        let d2 = rhs.den / g1;
        let num = a.checked_mul(b).ok_or(PaperError::Overflow)?;
        let den_u = d1.checked_mul(d2).ok_or(PaperError::Overflow)?;
        let den = i128::try_from(den_u).map_err(|_| PaperError::Overflow)?;
        Self::new(num, den)
    }

    /// Checked division `self / rhs`.
    pub fn checked_div(self, rhs: Self) -> Result<Self> {
        if rhs.num == 0 {
            return Err(PaperError::ZeroDenominator);
        }
        let den_i = i128::try_from(rhs.den).map_err(|_| PaperError::Overflow)?;
        let inv = Self::new(den_i, rhs.num)?;
        self.checked_mul(inv)
    }

    /// Checked non-negative integer power `self ^ exp`.
    pub fn checked_pow(self, mut exp: u32) -> Result<Self> {
        let mut base = self;
        let mut acc = Self::ONE;
        while exp > 0 {
            if exp & 1 == 1 {
                acc = acc.checked_mul(base)?;
            }
            exp >>= 1;
            if exp > 0 {
                base = base.checked_mul(base)?;
            }
        }
        Ok(acc)
    }

    /// Absolute value `|self|`.
    pub fn checked_abs(self) -> Result<Self> {
        if self.num < 0 {
            self.checked_neg()
        } else {
            Ok(self)
        }
    }
}

impl Ord for Rational {
    fn cmp(&self, other: &Self) -> Ordering {
        // Exact comparison without overflow via sign check then cross-multiplication in i128
        // (or fallback via f64 only impossible when denominators fit in i64; for safety use exact
        // 256-bit product comparison).
        match (self.num.cmp(&0), other.num.cmp(&0)) {
            (Ordering::Less, Ordering::Equal | Ordering::Greater) => return Ordering::Less,
            (Ordering::Equal | Ordering::Greater, Ordering::Less) => return Ordering::Greater,
            (Ordering::Equal, Ordering::Equal) => return Ordering::Equal,
            (Ordering::Equal, Ordering::Greater) => return Ordering::Less,
            (Ordering::Greater, Ordering::Equal) => return Ordering::Greater,
            _ => {}
        }
        let lhs = mul_u128_wide(self.num.unsigned_abs(), other.den);
        let rhs = mul_u128_wide(other.num.unsigned_abs(), self.den);
        if self.num > 0 {
            lhs.cmp(&rhs)
        } else {
            rhs.cmp(&lhs)
        }
    }
}

impl PartialOrd for Rational {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

fn mul_u128_wide(a: u128, b: u128) -> (u128, u128) {
    let a_lo = a & 0xffff_ffff_ffff_ffff;
    let a_hi = a >> 64;
    let b_lo = b & 0xffff_ffff_ffff_ffff;
    let b_hi = b >> 64;

    let lo_lo = a_lo * b_lo;
    let hi_lo = a_hi * b_lo;
    let lo_hi = a_lo * b_hi;
    let hi_hi = a_hi * b_hi;

    let mid1 = (lo_lo >> 64) + (hi_lo & 0xffff_ffff_ffff_ffff) + (lo_hi & 0xffff_ffff_ffff_ffff);
    let lo = (lo_lo & 0xffff_ffff_ffff_ffff) | ((mid1 & 0xffff_ffff_ffff_ffff) << 64);
    let hi = hi_hi + (hi_lo >> 64) + (lo_hi >> 64) + (mid1 >> 64);
    (hi, lo)
}

impl fmt::Display for Rational {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.den == 1 {
            write!(f, "{}", self.num)
        } else {
            write!(f, "{}/{}", self.num, self.den)
        }
    }
}
