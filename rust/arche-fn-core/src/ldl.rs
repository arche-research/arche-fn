// Copyright (c) 2026 Stella Tingjin Dong.
// Dual-licensed under Apache-2.0 OR MIT.

//! Fused `ffLDL` leaf and tree operators (`newton_recip_fused_q64_64`, `newton_sqrt_fused_q64_64`,
//! `recip_pos_fused_q64_64`, `sqrt_pos_fused_q64_64`) and `Q32.64` safe `1/q`-first scaling
//! (`scale_invq_first_q32_64`), matching `ArcheFN/LDL/FusedOpsAndOverflow.lean` and
//! `ArcheFN/EndToEnd/FFSamplingAndSign.lean` bit-for-bit.

use crate::dyadic::{mul_q32_64, mul_round_nearest_q64_64, I256, Q64_64};
use crate::Q_FALCON;

/// Concrete `x = 12289` witness (`ArcheFN.xSampleQ64`).
pub const X_SAMPLE_Q64: Q64_64 = Q64_64::of_int(Q_FALCON as i64);

/// Concrete `F = 200_000` secret-key FFT witness (`ArcheFN.fSampleQ64`).
pub const F_SAMPLE_Q64: Q64_64 = Q64_64::of_int(200_000);

/// Nearest-rounded `INVQ_WIDE` constant `round(2^64 / 12289) = 1_501_077_717_772_768`
/// matching `ArcheFN.invQWide64` (`((2^64 + 12289 / 2) / 12289)`) bit-for-bit.
pub const INVQ_WIDE_64: Q64_64 =
    Q64_64((((1_u128 << 64) + ((Q_FALCON as u128) / 2)) / (Q_FALCON as u128)) as i128);

/// Verified 120-bit integer constant `round(2^120 / sqrt(2))` (`ArcheFN.invSqrt2Raw120`),
/// certified in `ArcheFN.invSqrt2_q120_sq_error_bound` to satisfy `|c^2 - 1/2| < 2^(-119)`.
pub const INV_SQRT2_Q120: i128 = 939_906_129_562_517_623_222_788_173_740_722_879;

/// Safe `1/q`-first scaling in 96-bit `Q32.64` (`mulQ32_64 (mulQ32_64 x invQWide64) F_coeff`),
/// proven in `ArcheFN.q32_64_scale_invq_first_no_overflow_and_kat_equiv` to remain strictly inside
/// `Q32_64_safe` and produce bit-identical raw output to 128-bit `Q64.64`.
#[inline]
pub const fn scale_invq_first_q32_64(x: Q64_64, f_coeff: Q64_64) -> Q64_64 {
    let x_scaled = mul_q32_64(x, INVQ_WIDE_64);
    mul_q32_64(x_scaled, f_coeff)
}

/// Reference 128-bit `Q64.64` `1/q`-first scaling (`out64` in
/// `ArcheFN.q32_64_scale_invq_first_no_overflow_and_kat_equiv`).
#[inline]
pub const fn scale_invq_first_q64_64(x: Q64_64, f_coeff: Q64_64) -> Q64_64 {
    let x_scaled = mul_round_nearest_q64_64(x, INVQ_WIDE_64);
    mul_round_nearest_q64_64(x_scaled, f_coeff)
}

/// Nearest-rounded multiplication in internal wide signed `Q7.120` (`120` fractional bits).
#[inline]
const fn mul_round_nearest_q120(a: i128, b: i128) -> i128 {
    I256::imul128(a, b)
        .add_u128(1_u128 << 119)
        .shr120_floor_i128()
}

const TWO_Q120: i128 = 2_i128 << 120;
const THRESH_25_OVER_16_Q120: i128 = (25_i128 << 120) >> 4;

/// Closed-form seed `y0 = 16 / 41` in `Q7.120` for `d in [(5/4)^2, 2^2] = [25/16, 4]`
/// (`ArcheFN.newtonRecipIter_analytic_fips206_bound`).
const SEED_RECIP_16_OVER_41_Q120: i128 = (((16_u128 << 120) + 20) / 41) as i128;

/// Closed-form seed `y0 = 13 / 8` in `Q7.120` for Heron square-root refinement on `[25/16, 4]`
/// (`ArcheFN.newtonSqrtIter_analytic_fips206_bound`).
const SEED_SQRT_13_OVER_8_Q120: i128 = (13_i128 << 120) >> 3;

/// Closed-form seed `8 / 13` in `Q7.120` for internal division-free reciprocal `1 / y`
/// on `y in [5/4, 2]` (`|1 - y * (8/13)| <= 3/13`, 6 steps -> `< 2^(-135)`).
const SEED_INV_Y_8_OVER_13_Q120: i128 = (((8_u128 << 120) + 6) / 13) as i128;

/// Constant-time, division-free internal `1 / y` in `Q7.120` for `y in [5/4, 2]`.
#[inline]
const fn recip_y_on_five_fourths_to_two_q120(y_q120: i128) -> i128 {
    let mut r = SEED_INV_Y_8_OVER_13_Q120;
    let mut k: usize = 0;
    while k < 6 {
        let yr = mul_round_nearest_q120(y_q120, r);
        r = mul_round_nearest_q120(r, TWO_Q120 - yr);
        k += 1;
    }
    r
}

#[inline]
const fn newton_recip_core_q120(d_q120: i128) -> i128 {
    let mut y = SEED_RECIP_16_OVER_41_Q120;
    let mut k: usize = 0;
    while k < 7 {
        let dy = mul_round_nearest_q120(d_q120, y);
        y = mul_round_nearest_q120(y, TWO_Q120 - dy);
        k += 1;
    }
    y
}

#[inline]
const fn newton_sqrt_core_q120(d_q120: i128) -> i128 {
    let mut y = SEED_SQRT_13_OVER_8_Q120;
    let mut k: usize = 0;
    while k < 6 {
        let inv_y = recip_y_on_five_fourths_to_two_q120(y);
        let d_over_y = mul_round_nearest_q120(d_q120, inv_y);
        y = (y + d_over_y) >> 1;
        k += 1;
    }
    y
}

/// Fused constant-time fixed-point reciprocal `1 / d` (`RECIP_FUSED`) in `Q64.64` across the
/// FIPS 206 `ffLDL` diagonal interval `d in [25/16, 4]`:
/// runs 7 Newton-Raphson iterations `y |-> y * (2 - d * y)` from seed `16 / 41` in wide `Q7.120`
/// (`< 2^(-106)` analytic error in `ArcheFN.newtonRecipIter_analytic_fips206_bound`) and rounds
/// once to `Q64.64` (`< 2^(-64)` total error, zero floats, zero hardware `div` instructions).
pub const fn newton_recip_fused_q64_64(d: Q64_64) -> Q64_64 {
    let y = newton_recip_core_q120(d.0 << 56);
    Q64_64((y + (1_i128 << 55)) >> 56)
}

/// Fused constant-time fixed-point square root `sqrt(d)` (`SQRT_FUSED`) in `Q64.64` across the
/// FIPS 206 `ffLDL` diagonal interval `d in [25/16, 4]`:
/// runs 6 Heron iterations `y |-> (y + d / y) / 2` from seed `13 / 8` in wide `Q7.120`
/// (`ArcheFN.newtonSqrtIter_analytic_fips206_bound`) using constant-time reciprocal multiplication
/// for `d / y` and rounds once to `Q64.64` (`< 2^(-64)` error, zero floats, zero `div` ops).
pub const fn newton_sqrt_fused_q64_64(d: Q64_64) -> Q64_64 {
    let y = newton_sqrt_core_q120(d.0 << 56);
    Q64_64((y + (1_i128 << 55)) >> 56)
}

/// Range-reduced division-free positive reciprocal `1 / d` in `Q64.64` for arbitrary `d > 0`
/// (including top-level `~20,000` `ffLDL` diagonals), matching
/// `ArcheFN.dyadic_recip_range_reduction_sound`:
/// normalizes `d` by `2^s` into `[2, 4) subset [25/16, 4]` in wide `Q7.120`, runs 7 Newton steps,
/// and shifts back by `2^(-s)` with single nearest rounding to `Q64.64`. Returns `ZERO` if `d <= 0`.
pub const fn recip_pos_fused_q64_64(d: Q64_64) -> Q64_64 {
    if d.0 <= 0 {
        return Q64_64::ZERO;
    }
    let u = d.0 as u128;
    let msb = 127 - (u.leading_zeros() as i32);
    let s = msb - 65;

    let d_q120 = if msb <= 121 {
        (u << ((121 - msb) as u32)) as i128
    } else {
        let shr = (msb - 121) as u32;
        ((u + (1_u128 << (shr - 1))) >> shr) as i128
    };

    let y_q120 = newton_recip_core_q120(d_q120);
    let total_shr = 56 + s;
    if total_shr >= 127 {
        Q64_64::ZERO
    } else if total_shr > 0 {
        let sh = total_shr as u32;
        Q64_64((y_q120 + (1_i128 << (sh - 1))) >> sh)
    } else if total_shr == 0 {
        Q64_64(y_q120)
    } else {
        let shl = (-total_shr) as u32;
        if shl >= 63 {
            Q64_64(i128::MAX)
        } else {
            Q64_64(y_q120 << shl)
        }
    }
}

/// Range-reduced division-free positive square root `sqrt(d)` in `Q64.64` for arbitrary `d > 0`,
/// matching `ArcheFN.sqrtRangeReduced` and `ArcheFN.dyadic_sqrt_range_reduction_sound`:
/// normalizes `d` by an even power `2^(2 * e)` into `[1, 4)` in wide `Q7.120`, folds `[1, 25/16)`
/// via `2 * d_even in [2, 25/8) subset [25/16, 4]` and `INV_SQRT2_Q120`, runs 6 Heron steps, and
/// scales by `2^e` with single nearest rounding to `Q64.64`. Returns `ZERO` if `d <= 0`.
pub const fn sqrt_pos_fused_q64_64(d: Q64_64) -> Q64_64 {
    if d.0 <= 0 {
        return Q64_64::ZERO;
    }
    let u = d.0 as u128;
    let msb = 127 - (u.leading_zeros() as i32);
    let e = (msb - 64) >> 1;

    let shl_even = 56 - 2 * e;
    let d_even_q120 = if shl_even >= 0 {
        (u << (shl_even as u32)) as i128
    } else {
        let shr = (-shl_even) as u32;
        ((u + (1_u128 << (shr - 1))) >> shr) as i128
    };

    let need_fold = d_even_q120 < THRESH_25_OVER_16_Q120;
    let d_in_q120 = if need_fold {
        d_even_q120 << 1
    } else {
        d_even_q120
    };
    let y_raw_q120 = newton_sqrt_core_q120(d_in_q120);
    let y_folded_q120 = mul_round_nearest_q120(y_raw_q120, INV_SQRT2_Q120);
    let fold_mask = -(need_fold as i128);
    let y_q120 = (y_folded_q120 & fold_mask) | (y_raw_q120 & !fold_mask);

    let total_shr = 56 - e;
    if total_shr >= 127 {
        Q64_64::ZERO
    } else if total_shr > 0 {
        let sh = total_shr as u32;
        Q64_64((y_q120 + (1_i128 << (sh - 1))) >> sh)
    } else if total_shr == 0 {
        Q64_64(y_q120)
    } else {
        let shl = (-total_shr) as u32;
        Q64_64(y_q120 << shl)
    }
}
