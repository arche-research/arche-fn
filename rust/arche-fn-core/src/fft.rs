// Copyright (c) 2026 Stella Tingjin Dong.
// Dual-licensed under Apache-2.0 OR MIT.

//! Negacyclic `splitfft` and `mergefft` in 128-bit `Q64.64` for `FN-DSA-512` (`n = 512, k = 9`)
//! and `FN-DSA-1024` (`n = 1024, k = 10`), matching `ArcheFN/FFT/SplitFFTBounds.lean` bit-for-bit.
//!
//! Includes Option A compact twiddle tables (Level-1 `×(±i)` zero-multiply fast path + Levels 2..=10
//! unsigned `u64` `Q0.64` magnitudes + packed 1-bit real-sign bitmap, `~8.1 KiB` for `FN-DSA-512`),
//! precomputed natural-order indices eliminating runtime `bitrev` loops, and kernel-certified
//! `HALF_ANGLES_Q120` half-angle primitive roots.

use crate::dyadic::{
    cmul_compact_q0_64, cmul_neg_i_q64_64, cmul_pos_i_q64_64, cmul_round_q64_64, CFixQ64, I256,
    Q64_64,
};
use crate::{DEPTH1024, DEPTH512, N1024, N512};

const ONE_Q120: u128 = 1_u128 << 120;

/// Nearest-integer square root of a 241-bit unsigned integer `(val_hi << 128) | val_lo`
/// (`val_hi <= 1 << 113`), returning `⌊(sqrt(4 * V) + 1) / 2⌋` via pure-integer binary search.
const fn isqrt_u256_nearest(val_hi: u128, val_lo: u128) -> u128 {
    let v4_hi = (val_hi << 2) | (val_lo >> 126);
    let v4_lo = val_lo << 2;

    let mut lo: u128 = 0;
    let mut hi: u128 = 1_u128 << 122;
    while lo + 1 < hi {
        let mid = lo + ((hi - lo) >> 1);
        let (sq_lo, sq_hi) = I256::umul128(mid, mid);
        if sq_hi < v4_hi || (sq_hi == v4_hi && sq_lo <= v4_lo) {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    (lo + 1) >> 1
}

/// Shifts `u <= 2 * 2^120` left by `119` bits into `(hi, lo)` representing `u * 2^119`.
#[inline]
const fn shl119_u256(u: u128) -> (u128, u128) {
    let hi = u >> 9;
    let lo = u << 119;
    (hi, lo)
}

/// Compile-time table of half-angle primitive roots `g[m] = exp(i * pi / 2^m)` in signed `Q7.120`
/// for `m = 0..=11` (`g[0] = (-1, 0)`, `g[1] = (0, 1)`, ..., `g[11] = exp(i * pi / 2048)`),
/// certified in `ArcheFN.halfAnglesQ120_unit_cert` and `ArcheFN.halfAnglesQ120_recurrence_cert`.
const fn build_half_angles_q120() -> [(i128, i128); 12] {
    let mut table = [(0_i128, 0_i128); 12];
    table[0] = (-(ONE_Q120 as i128), 0);
    let mut c: u128 = 0;
    let mut s: u128 = ONE_Q120;
    table[1] = (c as i128, s as i128);

    let mut m: usize = 2;
    while m <= 11 {
        let (chi, clo) = shl119_u256(ONE_Q120 + c);
        let (shi, slo) = shl119_u256(ONE_Q120 - c);
        c = isqrt_u256_nearest(chi, clo);
        s = isqrt_u256_nearest(shi, slo);
        table[m] = (c as i128, s as i128);
        m += 1;
    }
    table
}

/// Kernel-certified `Q7.120` half-angle root table `exp(i * pi / 2^m)` (`m = 0..=11`).
pub const HALF_ANGLES_Q120: [(i128, i128); 12] = build_half_angles_q120();

#[inline]
const fn mul_q120(a: i128, b: i128) -> i128 {
    I256::imul128(a, b)
        .add_u128(1_u128 << 119)
        .shr120_floor_i128()
}

#[inline]
const fn cmul_q120(a: (i128, i128), b: (i128, i128)) -> (i128, i128) {
    let re = mul_q120(a.0, b.0) - mul_q120(a.1, b.1);
    let im = mul_q120(a.0, b.1) + mul_q120(a.1, b.0);
    (re, im)
}

/// Evaluates the exact `4096`-th root of unity `exp(i * pi * m / 2048)` in `Q7.120` and
/// rounds once to `CFixQ64` (`Q64.64`, achieving `< 1` ULP unit-circle accuracy).
pub const fn root_4096_q64_64(m: usize) -> CFixQ64 {
    let idx = m & 4095;
    let mut acc: (i128, i128) = if (idx & 2048) != 0 {
        (-(ONE_Q120 as i128), 0)
    } else {
        (ONE_Q120 as i128, 0)
    };
    let mut bit: usize = 0;
    while bit < 11 {
        if ((idx >> bit) & 1) != 0 {
            acc = cmul_q120(acc, HALF_ANGLES_Q120[11 - bit]);
        }
        bit += 1;
    }
    let re64 = (acc.0 + (1_i128 << 55)) >> 56;
    let im64 = (acc.1 + (1_i128 << 55)) >> 56;
    CFixQ64::new(Q64_64(re64), Q64_64(im64))
}

#[inline]
const fn bitrev(mut x: usize, bits: usize) -> usize {
    let mut r: usize = 0;
    let mut i: usize = 0;
    while i < bits {
        r = (r << 1) | (x & 1);
        x >>= 1;
        i += 1;
    }
    r
}

const fn build_twiddles_1024() -> [CFixQ64; 1023] {
    let mut out = [CFixQ64::ZERO; 1023];
    let mut level: usize = 1;
    while level <= 10 {
        let half = 1_usize << (level - 1);
        let base = half - 1;
        let scale = 1_usize << (11 - level);
        let mut j: usize = 0;
        while j < half {
            let odd = (bitrev(j, level - 1) << 1) + 1;
            out[base + j] = root_4096_q64_64(odd * scale);
            j += 1;
        }
        level += 1;
    }
    out
}

/// Complete precomputed `Q64.64` negacyclic twiddle tower for levels `1..=10` (`1,023` entries;
/// indices `0..511` form the exact depth-9 tower for `FN-DSA-512`).
pub static TWIDDLES_1024: [CFixQ64; 1023] = build_twiddles_1024();

/// Option A compact unsigned `u64` `Q0.64` `(re_mag, im_mag)` pair (`16 B`) for Levels `2..=10`
/// (`level 1` is handled by `cmul_pos_i_q64_64` / `cmul_neg_i_q64_64` with 0 multiplications;
/// every root in levels `2..=10` satisfies `0 < |re|, |im| < 1`, so both magnitudes fit strictly
/// inside `u64` `Q0.64` with 0-ULP precision!).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
#[repr(C)]
pub struct CompactTwiddleMag {
    pub re_mag: u64,
    pub im_mag: u64,
}

const fn build_compact_bitrev_twiddles() -> ([CompactTwiddleMag; 1023], [u64; 16]) {
    let full = build_twiddles_1024();
    let mut mags = [CompactTwiddleMag {
        re_mag: 0,
        im_mag: 0,
    }; 1023];
    let mut re_neg_bits = [0_u64; 16];
    // idx 0 is level 1 (+i = (0, 2^64)), handled by Level-1 x(+-i) fast path.
    let mut idx: usize = 1;
    while idx < 1023 {
        let re = full[idx].re.0;
        let im = full[idx].im.0;
        let (re_mag, is_neg) = if re < 0 {
            ((-re) as u64, true)
        } else {
            (re as u64, false)
        };
        let im_mag = im as u64; // im > 0 for all odd angles in (0, pi)
        mags[idx] = CompactTwiddleMag { re_mag, im_mag };
        if is_neg {
            re_neg_bits[idx >> 6] |= 1_u64 << (idx & 63);
        }
        idx += 1;
    }
    (mags, re_neg_bits)
}

const fn build_compact_natural_twiddles() -> ([CompactTwiddleMag; 1023], [u64; 16]) {
    let full = build_twiddles_1024();
    let mut mags = [CompactTwiddleMag {
        re_mag: 0,
        im_mag: 0,
    }; 1023];
    let mut re_neg_bits = [0_u64; 16];
    let mut level: usize = 2;
    while level <= 10 {
        let half = 1_usize << (level - 1);
        let base = half - 1;
        let mut j: usize = 0;
        while j < half {
            let src_idx = base + bitrev(j, level - 1);
            let dst_idx = base + j;
            let re = full[src_idx].re.0;
            let im = full[src_idx].im.0;
            let (re_mag, is_neg) = if re < 0 {
                ((-re) as u64, true)
            } else {
                (re as u64, false)
            };
            mags[dst_idx] = CompactTwiddleMag {
                re_mag,
                im_mag: im as u64,
            };
            if is_neg {
                re_neg_bits[dst_idx >> 6] |= 1_u64 << (dst_idx & 63);
            }
            j += 1;
        }
        level += 1;
    }
    (mags, re_neg_bits)
}

const COMPACT_BITREV_BUILD: ([CompactTwiddleMag; 1023], [u64; 16]) =
    build_compact_bitrev_twiddles();
const COMPACT_NATURAL_BUILD: ([CompactTwiddleMag; 1023], [u64; 16]) =
    build_compact_natural_twiddles();

/// Option A bit-reversed compact `Q0.64` twiddle magnitudes (`511 * 16 B = 8,176 B` for `FN-DSA-512`).
pub static COMPACT_TWIDDLE_MAGS_1024: [CompactTwiddleMag; 1023] = COMPACT_BITREV_BUILD.0;
/// Packed 1-bit real-sign bitmap (`64 B` for `FN-DSA-512`, `128 B` for `FN-DSA-1024`; `im > 0` always).
pub static COMPACT_TWIDDLE_RE_NEG_1024: [u64; 16] = COMPACT_BITREV_BUILD.1;

/// Precomputed natural-order Option A compact `Q0.64` twiddle magnitudes (`0` runtime `bitrev`!).
pub static COMPACT_NATURAL_MAGS_1024: [CompactTwiddleMag; 1023] = COMPACT_NATURAL_BUILD.0;
/// Packed 1-bit real-sign bitmap for natural-order twiddles.
pub static COMPACT_NATURAL_RE_NEG_1024: [u64; 16] = COMPACT_NATURAL_BUILD.1;

/// Fixed-point `splitfft` butterfly matching `ArcheFN.splitStepFix` bit-for-bit:
/// `(halveFloor(x0 + x1), halveFloor(cmulRound(conj(zeta), x0 - x1)))`.
#[inline]
pub const fn split_step_q64_64(
    zeta: CFixQ64,
    x0: CFixQ64,
    x1: CFixQ64,
) -> (CFixQ64, CFixQ64) {
    let y0 = x0.add(x1).halve_floor();
    let diff = x0.sub(x1);
    let prod = cmul_round_q64_64(zeta.conj(), diff);
    let y1 = prod.halve_floor();
    (y0, y1)
}

/// Fixed-point `mergefft` butterfly matching `ArcheFN.mergeStepFix` bit-for-bit:
/// `let t = cmulRound(zeta, y1); (y0 + t, y0 - t)`.
#[inline]
pub const fn merge_step_q64_64(
    zeta: CFixQ64,
    y0: CFixQ64,
    y1: CFixQ64,
) -> (CFixQ64, CFixQ64) {
    let t = cmul_round_q64_64(zeta, y1);
    (y0.add(t), y0.sub(t))
}

/// Level-1 zero-multiply `splitfft` butterfly (`zeta = +i`, `conj(zeta) = -i`).
#[inline]
pub const fn split_step_level1_q64_64(x0: CFixQ64, x1: CFixQ64) -> (CFixQ64, CFixQ64) {
    let y0 = x0.add(x1).halve_floor();
    let diff = x0.sub(x1);
    let y1 = cmul_neg_i_q64_64(diff).halve_floor();
    (y0, y1)
}

/// Level-1 zero-multiply `mergefft` butterfly (`zeta = +i`).
#[inline]
pub const fn merge_step_level1_q64_64(y0: CFixQ64, y1: CFixQ64) -> (CFixQ64, CFixQ64) {
    let t = cmul_pos_i_q64_64(y1);
    (y0.add(t), y0.sub(t))
}

/// Option A compact `splitfft` butterfly for `level >= 2` (`conj(zeta)` has `im_neg = true`).
#[inline]
pub const fn split_step_compact_q0_64(
    mag: CompactTwiddleMag,
    re_neg: bool,
    x0: CFixQ64,
    x1: CFixQ64,
) -> (CFixQ64, CFixQ64) {
    let y0 = x0.add(x1).halve_floor();
    let diff = x0.sub(x1);
    let prod = cmul_compact_q0_64(diff, mag.re_mag, mag.im_mag, re_neg, true);
    (y0, prod.halve_floor())
}

/// Option A compact `mergefft` butterfly for `level >= 2` (`zeta` has `im_neg = false`).
#[inline]
pub const fn merge_step_compact_q0_64(
    mag: CompactTwiddleMag,
    re_neg: bool,
    y0: CFixQ64,
    y1: CFixQ64,
) -> (CFixQ64, CFixQ64) {
    let t = cmul_compact_q0_64(y1, mag.re_mag, mag.im_mag, re_neg, false);
    (y0.add(t), y0.sub(t))
}

#[inline]
pub fn natural_compact_twiddle(level: usize, j: usize) -> (CompactTwiddleMag, bool) {
    if level < 2 || level > DEPTH1024 {
        return (
            CompactTwiddleMag {
                re_mag: 0,
                im_mag: 0,
            },
            false,
        );
    }
    let half = 1_usize << (level - 1);
    if j >= half {
        return (
            CompactTwiddleMag {
                re_mag: 0,
                im_mag: 0,
            },
            false,
        );
    }
    let idx = (half - 1) + j;
    let mag = COMPACT_NATURAL_MAGS_1024[idx];
    let re_neg = ((COMPACT_NATURAL_RE_NEG_1024[idx >> 6] >> (idx & 63)) & 1) != 0;
    (mag, re_neg)
}

#[inline]
pub fn bitrev_compact_twiddle(idx: usize) -> (CompactTwiddleMag, bool) {
    if idx >= COMPACT_TWIDDLE_MAGS_1024.len() {
        return (
            CompactTwiddleMag {
                re_mag: 0,
                im_mag: 0,
            },
            false,
        );
    }
    let mag = COMPACT_TWIDDLE_MAGS_1024[idx];
    let re_neg = ((COMPACT_TWIDDLE_RE_NEG_1024[idx >> 6] >> (idx & 63)) & 1) != 0;
    (mag, re_neg)
}

/// Recursive in-place depth-`depth` (`depth <= 10`, `buf.len() == 1 << depth`) fixed-point
/// `splitfft` matching `ArcheFN.splitFFTTreeFix` bit-for-bit via Option A compact twiddles.
/// Returns cleanly without panicking if `depth > DEPTH1024` or `buf.len() != (1 << depth)`.
pub fn split_fft_q64_64(buf: &mut [CFixQ64], depth: usize) {
    if depth == 0 || depth > DEPTH1024 || buf.len() != (1_usize << depth) {
        return;
    }
    if depth == 1 {
        let (y0, y1) = split_step_level1_q64_64(buf[0], buf[1]);
        buf[0] = y0;
        buf[1] = y1;
        return;
    }
    let half = 1_usize << (depth - 1);
    let tw_base = half - 1;
    for j in 0..half {
        let (mag, re_neg) = bitrev_compact_twiddle(tw_base + j);
        let (y0, y1) = split_step_compact_q0_64(mag, re_neg, buf[j], buf[j + half]);
        buf[j] = y0;
        buf[j + half] = y1;
    }
    let (left, right) = buf.split_at_mut(half);
    split_fft_q64_64(left, depth - 1);
    split_fft_q64_64(right, depth - 1);
}

/// Recursive in-place depth-`depth` (`depth <= 10`, `buf.len() == 1 << depth`) fixed-point
/// `mergefft` matching `ArcheFN.mergeFFTTreeFix` bit-for-bit via Option A compact twiddles.
/// Returns cleanly without panicking if `depth > DEPTH1024` or `buf.len() != (1 << depth)`.
pub fn merge_fft_q64_64(buf: &mut [CFixQ64], depth: usize) {
    if depth == 0 || depth > DEPTH1024 || buf.len() != (1_usize << depth) {
        return;
    }
    if depth == 1 {
        let (x0, x1) = merge_step_level1_q64_64(buf[0], buf[1]);
        buf[0] = x0;
        buf[1] = x1;
        return;
    }
    let half = 1_usize << (depth - 1);
    let (left, right) = buf.split_at_mut(half);
    merge_fft_q64_64(left, depth - 1);
    merge_fft_q64_64(right, depth - 1);

    let tw_base = half - 1;
    for j in 0..half {
        let (mag, re_neg) = bitrev_compact_twiddle(tw_base + j);
        let (x0, x1) = merge_step_compact_q0_64(mag, re_neg, buf[j], buf[j + half]);
        buf[j] = x0;
        buf[j + half] = x1;
    }
}

/// Full `FN-DSA-512` (`n = 512, depth = 9`) in-place `splitfft` in `Q64.64`.
#[inline]
pub fn split_fft_q64_64_512(buf: &mut [CFixQ64; N512]) {
    split_fft_q64_64(buf.as_mut_slice(), DEPTH512);
}

/// Full `FN-DSA-512` (`n = 512, depth = 9`) in-place `mergefft` in `Q64.64`.
#[inline]
pub fn merge_fft_q64_64_512(buf: &mut [CFixQ64; N512]) {
    merge_fft_q64_64(buf.as_mut_slice(), DEPTH512);
}

/// Full `FN-DSA-1024` (`n = 1024, depth = 10`) in-place `splitfft` in `Q64.64`.
#[inline]
pub fn split_fft_q64_64_1024(buf: &mut [CFixQ64; N1024]) {
    split_fft_q64_64(buf.as_mut_slice(), DEPTH1024);
}

/// Full `FN-DSA-1024` (`n = 1024, depth = 10`) in-place `mergefft` in `Q64.64`.
#[inline]
pub fn merge_fft_q64_64_1024(buf: &mut [CFixQ64; N1024]) {
    merge_fft_q64_64(buf.as_mut_slice(), DEPTH1024);
}
