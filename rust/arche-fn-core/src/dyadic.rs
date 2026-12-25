// Copyright (c) 2026 Stella Tingjin Dong.
// Dual-licensed under Apache-2.0 OR MIT.

//! Signed binary fixed-point arithmetic (`Q32.32`, `Q2.62`, `Q32.64`, and `Q64.64`), Option A
//! half-width unsigned `u64` `Q0.64` + sign-bit unit twiddle multiplication, and exact 256-bit
//! pure-integer widening multiplication matching `ArcheFN/Fixed/DyadicQ.lean` and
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

    /// Exact branchless constant-time 256-bit absolute value as unsigned `(lo: u128, hi: u128)`.
    #[inline]
    pub const fn unsigned_abs(self) -> (u128, u128) {
        let mask = (self.hi >> 127) as u128;
        let inv_lo = self.lo ^ mask;
        let inv_hi = (self.hi as u128) ^ mask;
        let (lo, carry) = inv_lo.overflowing_add(mask & 1);
        let hi = inv_hi.wrapping_add(carry as u128);
        (lo, hi)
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

/// Signed 64-bit `Q2.62` fixed-point value (`raw / 2^62`, range `[-2, 2)`, `ArcheFN.Q2_62`),
/// used in Mode C1 `CompactExpandedKey` for contractive internal `ffLDL` nodes (`|l10| < 1`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord)]
pub struct Q2_62(pub i64);

impl Q2_62 {
    pub const ZERO: Self = Self(0);

    /// Exact overflow-safe rounded quotient `⌊(x.raw + 2) / 4⌋` in `i128`.
    #[inline]
    const fn rounded_quot_i128(x: Q64_64) -> i128 {
        (x.0 >> 2) + ((x.0 & 2) >> 1)
    }

    /// Returns `true` iff `⌊(x.raw + 2) / 4⌋` lies within signed 64-bit `Q2.62` (`[-2, 2)`).
    #[inline]
    pub const fn fits_q64_64_round(x: Q64_64) -> bool {
        let q = Self::rounded_quot_i128(x);
        ((q.wrapping_sub(i64::MIN as i128) as u128) >> 64) == 0
    }

    /// Checked nearest-rounded compression from `Q64.64` to `Q2.62`, returning `None` if
    /// `⌊(x.raw + 2) / 4⌋` overflows `i64` (`|x| >= 2` on the positive side or `< -2`).
    #[inline]
    pub const fn try_from_q64_64_round(x: Q64_64) -> Option<Self> {
        let q = Self::rounded_quot_i128(x);
        if ((q.wrapping_sub(i64::MIN as i128) as u128) >> 64) == 0 {
            Some(Self(q as i64))
        } else {
            None
        }
    }

    /// Nearest-rounded compression from `Q64.64` to `Q2.62` (`⌊(x.raw + 2) / 4⌋`),
    /// matching `ArcheFN.FixQ.roundQ64ToQ2_62` bit-for-bit.
    #[inline]
    pub const fn from_q64_64_round(x: Q64_64) -> Self {
        Self(Self::rounded_quot_i128(x) as i64)
    }

    /// Exact 0-error promotion back to `Q64.64` (`raw * 4`),
    /// matching `ArcheFN.FixQ.promoteQ2_62ToQ64` bit-for-bit.
    #[inline]
    pub const fn to_q64_64(self) -> Q64_64 {
        Q64_64((self.0 as i128) << 2)
    }
}

/// Complex 64-bit `Q2.62 (i64)` value (`16 B/complex`) for contractive internal `ffLDL` nodes.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
#[repr(C)]
pub struct CFixQ2_62 {
    pub re: Q2_62,
    pub im: Q2_62,
}

impl CFixQ2_62 {
    pub const ZERO: Self = Self {
        re: Q2_62::ZERO,
        im: Q2_62::ZERO,
    };

    /// Checked nearest-rounded complex compression from `CFixQ64` to `CFixQ2_62`.
    #[inline]
    pub const fn try_from_cfixq64_round(z: CFixQ64) -> Option<Self> {
        match (
            Q2_62::try_from_q64_64_round(z.re),
            Q2_62::try_from_q64_64_round(z.im),
        ) {
            (Some(re), Some(im)) => Some(Self { re, im }),
            _ => None,
        }
    }

    #[inline]
    pub const fn from_cfixq64_round(z: CFixQ64) -> Self {
        Self {
            re: Q2_62::from_q64_64_round(z.re),
            im: Q2_62::from_q64_64_round(z.im),
        }
    }

    #[inline]
    pub const fn to_cfixq64(self) -> CFixQ64 {
        CFixQ64 {
            re: self.re.to_q64_64(),
            im: self.im.to_q64_64(),
        }
    }
}

/// Exact 96-bit signed `Q32.64` packed scalar (`12 B`, 4-byte aligned, zero `unsafe`),
/// storing `[-2^31, 2^31)` integer + 64-bit fraction losslessly (`0` ULP) for Mode C1
/// `b_fft` (`|F_fft| <= 200,000`) and `root_l10` (`|root_l10| <= 32`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
#[repr(C)]
pub struct PackedQ32_64 {
    pub lo_lo: u32,
    pub lo_hi: u32,
    pub hi: i32,
}

impl PackedQ32_64 {
    pub const ZERO: Self = Self {
        lo_lo: 0,
        lo_hi: 0,
        hi: 0,
    };

    /// Packs a `Q32_64_safe` (`in_signed_bits_96`) `Q64.64` value with 0-ULP loss.
    #[inline]
    pub const fn from_q64_64(x: Q64_64) -> Self {
        let lo = x.0 as u64;
        let hi = (x.0 >> 64) as i32;
        Self {
            lo_lo: lo as u32,
            lo_hi: (lo >> 32) as u32,
            hi,
        }
    }

    /// Unpacks back to `Q64.64` with 0-ULP loss.
    #[inline]
    pub const fn to_q64_64(self) -> Q64_64 {
        let lo = (self.lo_lo as u64) | ((self.lo_hi as u64) << 32);
        let raw = ((self.hi as i128) << 64) | (lo as i128);
        Q64_64(raw)
    }
}

/// Complex 96-bit `Q32.64` packed value (`24 B/complex`) for Mode C1 `b_fft` and `root_l10`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
#[repr(C)]
pub struct CFixQ32_64 {
    pub re: PackedQ32_64,
    pub im: PackedQ32_64,
}

impl CFixQ32_64 {
    pub const ZERO: Self = Self {
        re: PackedQ32_64::ZERO,
        im: PackedQ32_64::ZERO,
    };

    #[inline]
    pub const fn from_cfixq64(z: CFixQ64) -> Self {
        Self {
            re: PackedQ32_64::from_q64_64(z.re),
            im: PackedQ32_64::from_q64_64(z.im),
        }
    }

    #[inline]
    pub const fn to_cfixq64(self) -> CFixQ64 {
        CFixQ64 {
            re: self.re.to_q64_64(),
            im: self.im.to_q64_64(),
        }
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

/// Branchless conditional negation of an `i128` (`neg_bit in {0, 1}`).
#[inline]
pub const fn apply_sign_i128_ct(x: i128, neg_bit: u8) -> i128 {
    let mask = -((neg_bit & 1) as i128);
    (x ^ mask).wrapping_sub(mask)
}

/// Half-width branchless nearest-rounded ties-up multiplication `⌊(z_raw * w_mag + 2^63) / 2^64⌋`
/// for signed `z_raw : i128` and unsigned `Q0.64` magnitude `w_mag : u64` (`0 <= w_mag < 2^64`),
/// using only 2 `64x64 -> 128` integer multiplications instead of 4.
#[inline]
pub const fn mul_round_u64_q0_64(z_raw: i128, w_mag: u64) -> Q64_64 {
    let z_u = z_raw as u128;
    let z_lo = z_u & MASK64;
    let z_hi = z_u >> 64;
    let w = w_mag as u128;

    let p0_biased = z_lo * w + (1_u128 << 63);
    let p1 = z_hi * w;
    let mask_z = (z_raw >> 127) as u128;
    let q_u = ((p0_biased >> 64) + p1).wrapping_sub((mask_z & w) << 64);
    Q64_64(q_u as i128)
}

/// Half-width branchless signed scalar multiplication by an unsigned `u64` `Q0.64` magnitude and
/// 1-bit sign flag (`w_neg in {0, 1}`), proven 0-ULP bit-identical to `mul_round_nearest_q64_64`
/// in `ArcheFN.CFixQ.cmulUnitQ0_64_zero_ulp_equiv`, including at `z = Q64_64(i128::MIN)` without
/// signed negation wraparound.
#[inline]
pub const fn mul_signed_by_mag_q0_64(z: Q64_64, w_mag: u64, w_neg: u8) -> Q64_64 {
    let sign_z_mask = z.0 >> 127;
    let sign_z = (sign_z_mask & 1) as u8;
    let abs_z = ((z.0 ^ sign_z_mask).wrapping_sub(sign_z_mask)) as u128;
    let net_neg = (sign_z ^ (w_neg & 1)) & 1;

    let z_lo = abs_z & MASK64;
    let z_hi = abs_z >> 64;
    let w = w_mag as u128;

    // Exact ties-up rounding: floor((signed_prod + 2^63) / 2^64).
    // For net_neg == 0: +floor((abs_z * w + 2^63) / 2^64).
    // For net_neg == 1: -floor((abs_z * w + 2^63 - 1) / 2^64).
    let bias = (1_u128 << 63) - (net_neg as u128);
    let p0 = z_lo * w + bias;
    let q_u = (p0 >> 64) + z_hi * w;
    Q64_64(apply_sign_i128_ct(q_u as i128, net_neg))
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

/// Level-1 zero-multiplication `z * (+i) = (-z.im, z.re)`, proven 0-ULP bit-identical to
/// `cmul_round_q64_64(z, (0, 2^64))` in `ArcheFN.CFixQ.cmul_pos_i_zero_ulp`.
#[inline]
pub const fn cmul_pos_i_q64_64(z: CFixQ64) -> CFixQ64 {
    CFixQ64 {
        re: z.im.neg(),
        im: z.re,
    }
}

/// Level-1 zero-multiplication `z * (-i) = (z.im, -z.re)`, proven 0-ULP bit-identical to
/// `cmul_round_q64_64(z, (0, -2^64))` in `ArcheFN.CFixQ.cmul_neg_i_zero_ulp`.
#[inline]
pub const fn cmul_neg_i_q64_64(z: CFixQ64) -> CFixQ64 {
    CFixQ64 {
        re: z.im,
        im: z.re.neg(),
    }
}

/// Complex `Q64.64` multiplication via 4 nearest-rounded integer multiplications
/// matching `ArcheFN.CFixQ.cmulRound` bit-for-bit.
#[inline(never)]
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

/// Option A compact unit-circle complex multiplication (`CFixQ64 * (re_mag, im_mag, re_neg, im_neg)`),
/// halving the limb multiplication count (`8` `64x64` multiplies vs `16`) while remaining 100%
/// 0-ULP bit-identical to `cmul_round_q64_64` (`ArcheFN.CFixQ.cmulUnitQ0_64_zero_ulp_equiv`).
#[inline(never)]
pub const fn cmul_compact_q0_64(
    z: CFixQ64,
    re_mag: u64,
    im_mag: u64,
    re_neg: bool,
    im_neg: bool,
) -> CFixQ64 {
    let rneg = re_neg as u8;
    let ineg = im_neg as u8;
    let rr = mul_signed_by_mag_q0_64(z.re, re_mag, rneg);
    let ii = mul_signed_by_mag_q0_64(z.im, im_mag, ineg);
    let ri = mul_signed_by_mag_q0_64(z.re, im_mag, ineg);
    let ir = mul_signed_by_mag_q0_64(z.im, re_mag, rneg);
    CFixQ64 {
        re: rr.sub(ii),
        im: ri.add(ir),
    }
}

/// Exported standalone symbol alias matching `ArcheFN.CFixQ.cmulUnitQ0_64` for ARM64 assembly
/// branch-freedom verification (`0` conditional branches in `--release --emit=asm`).
#[inline(never)]
pub const fn cmul_unit_q0_64(
    z: CFixQ64,
    re_mag: u64,
    im_mag: u64,
    re_neg: bool,
    im_neg: bool,
) -> CFixQ64 {
    cmul_compact_q0_64(z, re_mag, im_mag, re_neg, im_neg)
}
