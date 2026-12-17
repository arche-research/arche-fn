// Copyright (c) 2026 Stella Tingjin Dong.
// Dual-licensed under Apache-2.0 OR MIT.

//! Signed binary fixed-point arithmetic (`Q32.32`, `Q32.64`, and `Q64.64`) with exact
//! 256-bit pure-integer widening multiplication matching `ArcheFN/Fixed/DyadicQ.lean` and
//! `ArcheFN/LDL/FusedOpsAndOverflow.lean` bit-for-bit.

const MASK64: u128 = 0xFFFF_FFFF_FFFF_FFFF;

/// Exact two's-complement 256-bit signed integer `(hi as ℤ) * 2^128 + (lo as ℤ)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct I256 {
    pub lo: u128,
    pub hi: i128,
}

impl I256 {
    /// Sign-extends an `i128` into an exact 256-bit signed integer.
    #[inline]
    pub const fn from_i128(x: i128) -> Self {
        Self {
            lo: x as u128,
            hi: x >> 127,
        }
    }

    /// Exact unsigned `128 x 128 -> 256` limb multiplication using 64-bit sub-limbs.
    #[inline]
    pub const fn umul128(x: u128, y: u128) -> (u128, u128) {
        let x_lo = x & MASK64;
        let x_hi = x >> 64;
        let y_lo = y & MASK64;
        let y_hi = y >> 64;

        let p0 = x_lo * y_lo;
        let p1 = x_lo * y_hi;
        let p2 = x_hi * y_lo;
        let p3 = x_hi * y_hi;

        let mid = (p0 >> 64) + (p1 & MASK64) + (p2 & MASK64);
        let lo = (p0 & MASK64) | ((mid & MASK64) << 64);
        let hi = p3 + (p1 >> 64) + (p2 >> 64) + (mid >> 64);
        (lo, hi)
    }

    /// Exact branch-free signed `128 x 128 -> 256` multiplication.
    #[inline]
    pub const fn imul128(a: i128, b: i128) -> Self {
        let au = a as u128;
        let bu = b as u128;
        let (lo, uhi) = Self::umul128(au, bu);
        let mask_a = (a >> 127) as u128;
        let mask_b = (b >> 127) as u128;
        let hi_u = uhi.wrapping_sub(mask_a & bu).wrapping_sub(mask_b & au);
        Self {
            lo,
            hi: hi_u as i128,
        }
    }

    /// Adds a non-negative `u128` offset (`< 2^128`) with exact carry into `hi`.
    #[inline]
    pub const fn add_u128(self, rhs: u128) -> Self {
        let (lo, carry) = self.lo.overflowing_add(rhs);
        let hi = self.hi.wrapping_add(carry as i128);
        Self { lo, hi }
    }

    /// Exact 256-bit two's-complement addition.
    #[inline]
    pub const fn add(self, rhs: Self) -> Self {
        let (lo, carry) = self.lo.overflowing_add(rhs.lo);
        let hi = self.hi.wrapping_add(rhs.hi).wrapping_add(carry as i128);
        Self { lo, hi }
    }

    /// Exact 256-bit two's-complement subtraction.
    #[inline]
    pub const fn sub(self, rhs: Self) -> Self {
        let (lo, borrow) = self.lo.overflowing_sub(rhs.lo);
        let hi = self.hi.wrapping_sub(rhs.hi).wrapping_sub(borrow as i128);
        Self { lo, hi }
    }

    /// Exact 256-bit absolute value as unsigned `(lo: u128, hi: u128)`.
    #[inline]
    pub const fn unsigned_abs(self) -> (u128, u128) {
        if self.hi < 0 {
            let inv_lo = !self.lo;
            let inv_hi = (!self.hi) as u128;
            let (lo, carry) = inv_lo.overflowing_add(1);
            let hi = inv_hi.wrapping_add(carry as u128);
            (lo, hi)
        } else {
            (self.lo, self.hi as u128)
        }
    }

    /// Euclidean floor right-shift by 64 bits (`⌊self / 2^64⌋`) as `i128` (wrapping mod `2^128`),
    /// exact whenever the mathematical quotient lies in `[-2^127, 2^127)`.
    #[inline]
    pub const fn shr64_floor_i128(self) -> i128 {
        (((self.hi as u128) << 64) | (self.lo >> 64)) as i128
    }

    /// Checks whether `⌊self / 2^64⌋` lies strictly inside signed 128-bit `[-2^127, 2^127)`.
    #[inline]
    pub const fn shr64_fits_i128(self) -> bool {
        let q_hi = self.hi >> 63;
        q_hi == 0 || q_hi == -1
    }

    /// Euclidean floor right-shift by 120 bits (`⌊self / 2^120⌋`) as `i128`, used for internal
    /// wide `Q7.120` fused Newton evaluations.
    #[inline]
    pub const fn shr120_floor_i128(self) -> i128 {
        (((self.hi as u128) << 8) | (self.lo >> 120)) as i128
    }
}

/// Signed 64-bit `Q32.32` fixed-point value (`raw / 2^32`, `ArcheFN.Q32_32`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord)]
pub struct Q32_32(pub i64);

impl Q32_32 {
    pub const ZERO: Self = Self(0);
    pub const ONE: Self = Self(1_i64 << 32);

    /// Exact integer embedding `n * 2^32` (`ArcheFN.FixQ.ofInt 32`).
    #[inline]
    pub const fn of_int(n: i32) -> Self {
        Self((n as i64) << 32)
    }

    #[inline]
    pub const fn add(self, rhs: Self) -> Self {
        Self(self.0.wrapping_add(rhs.0))
    }

    #[inline]
    pub const fn sub(self, rhs: Self) -> Self {
        Self(self.0.wrapping_sub(rhs.0))
    }

    #[inline]
    pub const fn neg(self) -> Self {
        Self(self.0.wrapping_neg())
    }

    /// Euclidean floor division by `2` (`ArcheFN.FixQ.halveFloor`).
    #[inline]
    pub const fn halve_floor(self) -> Self {
        Self(self.0 >> 1)
    }

    /// Floor-rounded `Q32.32` multiplication `⌊(a * b) / 2^32⌋` (`ArcheFN.FixQ.mulFloor`).
    #[inline]
    pub const fn mul_floor(self, rhs: Self) -> Self {
        let prod = (self.0 as i128) * (rhs.0 as i128);
        Self((prod >> 32) as i64)
    }

    /// Nearest-rounded ties-up `Q32.32` multiplication `⌊(a * b + 2^31) / 2^32⌋`
    /// (`ArcheFN.FixQ.mulRoundNearest`).
    #[inline]
    pub const fn mul_round_nearest(self, rhs: Self) -> Self {
        let prod = (self.0 as i128) * (rhs.0 as i128);
        let biased = prod + (1_i128 << 31);
        Self((biased >> 32) as i64)
    }
}

/// Checks signed 64-bit safety on widened `i128` raw `Q32.32` values (`ArcheFN.inSignedBits 64`).
#[inline]
pub const fn in_signed_bits_64(raw: i128) -> bool {
    raw >= (i64::MIN as i128) && raw <= (i64::MAX as i128)
}

/// Checks signed 128-bit safety on a 256-bit `Q64.64` shifted quotient (`ArcheFN.inSignedBits 128`).
#[inline]
pub const fn in_signed_bits_128_i256(prod_plus_bias: I256) -> bool {
    prod_plus_bias.shr64_fits_i128()
}

/// Signed 128-bit `Q64.64` fixed-point value (`raw / 2^64`, `ArcheFN.Q64_64`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord)]
pub struct Q64_64(pub i128);

impl Q64_64 {
    pub const ZERO: Self = Self(0);
    pub const ONE: Self = Self(1_i128 << 64);

    /// Exact integer embedding `n * 2^64` (`ArcheFN.FixQ.ofInt 64`).
    #[inline]
    pub const fn of_int(n: i64) -> Self {
        Self((n as i128) << 64)
    }

    #[inline]
    pub const fn add(self, rhs: Self) -> Self {
        Self(self.0.wrapping_add(rhs.0))
    }

    #[inline]
    pub const fn sub(self, rhs: Self) -> Self {
        Self(self.0.wrapping_sub(rhs.0))
    }

    #[inline]
    pub const fn neg(self) -> Self {
        Self(self.0.wrapping_neg())
    }

    /// Euclidean floor division by `2` (`ArcheFN.FixQ.halveFloor`).
    #[inline]
    pub const fn halve_floor(self) -> Self {
        halve_floor_q64_64(self)
    }

    /// Floor-rounded `Q64.64` multiplication (`ArcheFN.FixQ.mulFloor`).
    #[inline]
    pub const fn mul_floor(self, rhs: Self) -> Self {
        mul_floor_q64_64(self, rhs)
    }

    /// Nearest-rounded ties-up `Q64.64` multiplication (`ArcheFN.FixQ.mulRoundNearest`).
    #[inline]
    pub const fn mul_round_nearest(self, rhs: Self) -> Self {
        mul_round_nearest_q64_64(self, rhs)
    }
}

/// Euclidean floor halving `⌊a.raw / 2⌋` on `Q64_64` (`ArcheFN.FixQ.halveFloor`).
#[inline]
pub const fn halve_floor_q64_64(a: Q64_64) -> Q64_64 {
    Q64_64(a.0 >> 1)
}

/// Exact 256-bit floor-rounded `Q64.64` multiplication `⌊(a.raw * b.raw) / 2^64⌋`
/// matching `ArcheFN.FixQ.mulFloor` bit-for-bit.
#[inline]
pub const fn mul_floor_q64_64(a: Q64_64, b: Q64_64) -> Q64_64 {
    let prod = I256::imul128(a.0, b.0);
    Q64_64(prod.shr64_floor_i128())
}

/// Exact 256-bit nearest-rounded ties-up `Q64.64` multiplication
/// `⌊(a.raw * b.raw + 2^63) / 2^64⌋` matching `ArcheFN.FixQ.mulRoundNearest` bit-for-bit.
#[inline]
pub const fn mul_round_nearest_q64_64(a: Q64_64, b: Q64_64) -> Q64_64 {
    let prod = I256::imul128(a.0, b.0);
    let biased = prod.add_u128(1_u128 << 63);
    Q64_64(biased.shr64_floor_i128())
}

/// Signed 96-bit `Q32.64` safety predicate `-(2^95) ≤ x.raw < 2^95`
/// matching `ArcheFN.Q32_64_safe` (`FixQ.inSignedBits 96`).
#[inline]
pub const fn in_signed_bits_96(x: Q64_64) -> bool {
    x.0 >= -(1_i128 << 95) && x.0 < (1_i128 << 95)
}

/// Two's-complement 96-bit signed register wraparound `((r + 2^95) mod 2^96) - 2^95`
/// matching `ArcheFN.wrapSigned96` bit-for-bit.
#[inline]
pub const fn wrap_signed_96(r: i128) -> i128 {
    (r << 32) >> 32
}

/// Hardware 96-bit `Q32.64` nearest-rounded multiplication with 96-bit output wraparound
/// matching `ArcheFN.mulQ32_64` bit-for-bit.
#[inline]
pub const fn mul_q32_64(a: Q64_64, b: Q64_64) -> Q64_64 {
    let exact = mul_round_nearest_q64_64(a, b);
    Q64_64(wrap_signed_96(exact.0))
}

/// Complex fixed-point `Q32.32` value (`ArcheFN.CFixQ 32`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct CFixQ32 {
    pub re: Q32_32,
    pub im: Q32_32,
}

impl CFixQ32 {
    #[inline]
    pub const fn new(re: Q32_32, im: Q32_32) -> Self {
        Self { re, im }
    }

    #[inline]
    pub const fn add(self, rhs: Self) -> Self {
        Self {
            re: self.re.add(rhs.re),
            im: self.im.add(rhs.im),
        }
    }

    #[inline]
    pub const fn sub(self, rhs: Self) -> Self {
        Self {
            re: self.re.sub(rhs.re),
            im: self.im.sub(rhs.im),
        }
    }

    #[inline]
    pub const fn conj(self) -> Self {
        Self {
            re: self.re,
            im: self.im.neg(),
        }
    }

    #[inline]
    pub const fn halve_floor(self) -> Self {
        Self {
            re: self.re.halve_floor(),
            im: self.im.halve_floor(),
        }
    }

    #[inline]
    pub const fn cmul_round(self, rhs: Self) -> Self {
        let rr = self.re.mul_round_nearest(rhs.re);
        let ii = self.im.mul_round_nearest(rhs.im);
        let ri = self.re.mul_round_nearest(rhs.im);
        let ir = self.im.mul_round_nearest(rhs.re);
        Self {
            re: rr.sub(ii),
            im: ri.add(ir),
        }
    }
}

/// Complex fixed-point `Q64.64` value (`ArcheFN.CFixQ 64`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct CFixQ64 {
    pub re: Q64_64,
    pub im: Q64_64,
}

impl CFixQ64 {
    pub const ZERO: Self = Self {
        re: Q64_64::ZERO,
        im: Q64_64::ZERO,
    };
    pub const ONE: Self = Self {
        re: Q64_64::ONE,
        im: Q64_64::ZERO,
    };

    #[inline]
    pub const fn new(re: Q64_64, im: Q64_64) -> Self {
        Self { re, im }
    }

    #[inline]
    pub const fn of_ints(re: i64, im: i64) -> Self {
        Self {
            re: Q64_64::of_int(re),
            im: Q64_64::of_int(im),
        }
    }

    #[inline]
    pub const fn add(self, rhs: Self) -> Self {
        Self {
            re: self.re.add(rhs.re),
            im: self.im.add(rhs.im),
        }
    }

    #[inline]
    pub const fn sub(self, rhs: Self) -> Self {
        Self {
            re: self.re.sub(rhs.re),
            im: self.im.sub(rhs.im),
        }
    }

    #[inline]
    pub const fn neg(self) -> Self {
        Self {
            re: self.re.neg(),
            im: self.im.neg(),
        }
    }

    #[inline]
    pub const fn conj(self) -> Self {
        Self {
            re: self.re,
            im: self.im.neg(),
        }
    }

    #[inline]
    pub const fn halve_floor(self) -> Self {
        Self {
            re: halve_floor_q64_64(self.re),
            im: halve_floor_q64_64(self.im),
        }
    }

    #[inline]
    pub const fn cmul_round(self, rhs: Self) -> Self {
        cmul_round_q64_64(self, rhs)
    }
}

/// Complex `Q64.64` multiplication via 4 nearest-rounded integer multiplications
/// matching `ArcheFN.CFixQ.cmulRound` bit-for-bit.
#[inline]
pub const fn cmul_round_q64_64(z: CFixQ64, w: CFixQ64) -> CFixQ64 {
    let rr = mul_round_nearest_q64_64(z.re, w.re);
    let ii = mul_round_nearest_q64_64(z.im, w.im);
    let ri = mul_round_nearest_q64_64(z.re, w.im);
    let ir = mul_round_nearest_q64_64(z.im, w.re);
    CFixQ64 {
        re: rr.sub(ii),
        im: ri.add(ir),
    }
}
