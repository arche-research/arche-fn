// Copyright (c) 2026 Stella Tingjin Dong.
// Dual-licensed under Apache-2.0 OR MIT.

//! Fused `ffLDL` leaf operators (`newton_recip_fused_q64_64`, `newton_sqrt_fused_q64_64`) and
//! `Q32.64` safe `1/q`-first scaling (`scale_invq_first_q32_64`), matching
//! `ArcheFN/LDL/FusedOpsAndOverflow.lean` bit-for-bit.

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

/// Fused constant-time fixed-point reciprocal `1 / d` (`RECIP_FUSED`) in `Q64.64` across the
/// FIPS 206 `ffLDL` diagonal interval `d in [25/16, 4]`:
/// runs 7 Newton-Raphson iterations `y |-> y * (2 - d * y)` from seed `16 / 41` in wide `Q7.120`
/// (`< 2^(-106)` analytic error in `ArcheFN.newtonRecipIter_analytic_fips206_bound`) and rounds
/// once to `Q64.64` (`< 2^(-64)` total error, zero floats, zero hardware `div` instructions).
pub const fn newton_recip_fused_q64_64(d: Q64_64) -> Q64_64 {
    let d_q120 = d.0 << 56;
    let mut y = SEED_RECIP_16_OVER_41_Q120;
    let mut k: usize = 0;
    while k < 7 {
        let dy = mul_round_nearest_q120(d_q120, y);
        y = mul_round_nearest_q120(y, TWO_Q120 - dy);
        k += 1;
    }
    Q64_64((y + (1_i128 << 55)) >> 56)
}

/// Fused constant-time fixed-point square root `sqrt(d)` (`SQRT_FUSED`) in `Q64.64` across the
/// FIPS 206 `ffLDL` diagonal interval `d in [25/16, 4]`:
/// runs 6 Heron iterations `y |-> (y + d / y) / 2` from seed `13 / 8` in wide `Q7.120`
/// (`ArcheFN.newtonSqrtIter_analytic_fips206_bound`) using constant-time reciprocal multiplication
/// for `d / y` and rounds once to `Q64.64` (`< 2^(-64)` error, zero floats, zero `div` ops).
pub const fn newton_sqrt_fused_q64_64(d: Q64_64) -> Q64_64 {
    let d_q120 = d.0 << 56;
    let mut y = SEED_SQRT_13_OVER_8_Q120;
    let mut k: usize = 0;
    while k < 6 {
        let inv_y = recip_y_on_five_fourths_to_two_q120(y);
        let d_over_y = mul_round_nearest_q120(d_q120, inv_y);
        y = (y + d_over_y) >> 1;
        k += 1;
    }
    Q64_64((y + (1_i128 << 55)) >> 56)
}
