// Copyright (c) 2026 Stella Tingjin Dong.
// Dual-licensed under Apache-2.0 OR MIT.

//! Fused `ffLDL` leaf and tree operators (`newton_recip_fused_q64_64`, `newton_sqrt_fused_q64_64`,
//! `recip_pos_fused_q64_64`, `sqrt_pos_fused_q64_64`) and `Q32.64` safe `1/q`-first scaling
//! (`scale_invq_first_q32_64`), matching `ArcheFN/LDL/FusedOpsAndOverflow.lean` and
//! `ArcheFN/EndToEnd/FFSamplingAndSign.lean` bit-for-bit with zero secret-dependent branches.

use core::hint::black_box;

use crate::dyadic::{mul_q32_64, mul_round_nearest_q64_64, I256, Q64_64};
use crate::Q_FALCON;

/// Concrete `x = 12288` (`q - 1`) mod-`q` coefficient witness (`ArcheFN.xSampleQ64`).
pub const X_SAMPLE_Q64: Q64_64 = Q64_64::of_int((Q_FALCON - 1) as i64);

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

/// Branch-free `u128 << sh` for `sh in 0..=127` using explicit 64-bit limb masks.
#[inline]
const fn shl_u128_ct(u: u128, sh: u32) -> u128 {
    let lo = u as u64;
    let hi = (u >> 64) as u64;
    let k = sh & 63;
    let ge64_mask = black_box((-(((sh >> 6) & 1) as i64)) as u64);
    let carry = (lo >> 1) >> (63 - k);
    let lo_k = lo << k;
    let hi_k = (hi << k) | carry;
    let out_lo = lo_k & !ge64_mask;
    let out_hi = (hi_k & !ge64_mask) | (lo_k & ge64_mask);
    ((out_hi as u128) << 64) | (out_lo as u128)
}

/// Branch-free `u128 >> sh` for `sh in 0..=127` using explicit 64-bit limb masks.
#[inline]
const fn shr_u128_ct(u: u128, sh: u32) -> u128 {
    let lo = u as u64;
    let hi = (u >> 64) as u64;
    let k = sh & 63;
    let ge64_mask = black_box((-(((sh >> 6) & 1) as i64)) as u64);
    let carry = (hi << 1) << (63 - k);
    let lo_k = (lo >> k) | carry;
    let hi_k = hi >> k;
    let out_lo = (lo_k & !ge64_mask) | (hi_k & ge64_mask);
    let out_hi = hi_k & !ge64_mask;
    ((out_hi as u128) << 64) | (out_lo as u128)
}

/// Branch-free normalization of positive `u` (`msb in 0..=126`) into `Q7.120` by signed left
/// shift `shl_signed in -6..=121` (nearest-rounding when `shl_signed < 0`).
#[inline]
const fn norm_u128_to_q120_ct(u: u128, shl_signed: i32) -> i128 {
    let is_shr_mask32 = shl_signed >> 31;
    let shl_amt = ((shl_signed & !is_shr_mask32) as u32) & 127;
    let neg_shl = shl_signed.wrapping_neg();
    let shr_safe =
        ((((neg_shl & is_shr_mask32) as u32) & 7) | (1_u32 & !(is_shr_mask32 as u32))) & 7;
    let left_val = shl_u128_ct(u, shl_amt) as i128;
    let right_val = ((u.wrapping_add(1_u128 << (shr_safe - 1))) >> shr_safe) as i128;
    let sel_shr = black_box(is_shr_mask32 as i128);
    (right_val & sel_shr) | (left_val & !sel_shr)
}

/// Branch-free nearest-rounded scaling from non-negative `y_q120` (`Q7.120`) to `Q64.64`
/// by arithmetic right shift `total_shr`, saturating branchlessly to `i128::MAX` whenever
/// a left shift (`total_shr < 0`) would overflow signed 128-bit `Q64.64`.
#[inline]
const fn round_q120_to_q64_ct(y_q120: i128, total_shr: i32) -> i128 {
    let yu = (y_q120 & i128::MAX) as u128;
    let ge127 = ((126_i32.wrapping_sub(total_shr)) >> 31) as i128;
    let gt0 = ((0_i32.wrapping_sub(total_shr)) >> 31) as i128 & !ge127;
    let nz_bit = (((total_shr | total_shr.wrapping_neg()) as u32) >> 31) as i128;
    let eq0 = -(1_i128 - nz_bit);
    // Any left shift >= 9 bits overflows i128::MAX for normalized Q7.120 inputs (`yu >= 2^118`).
    // For left shifts in `1..=8`, check `(yu >> (127 - sh_neg)) != 0` branchlessly.
    let lt_neg8 = ((total_shr.wrapping_add(8)) >> 31) as i128;
    let neg_small = ((total_shr >> 31) as i128) & !lt_neg8;

    let gt0_u32 = gt0 as u32;
    let sh_pos = (((total_shr as u32) & gt0_u32) & 127) | (1_u32 & !gt0_u32);
    let half = shl_u128_ct(1, sh_pos - 1);
    let pos_val = shr_u128_ct(yu.wrapping_add(half), sh_pos) as i128;

    let neg_u32 = neg_small as u32;
    let sh_neg = (((total_shr.wrapping_neg() as u32) & neg_u32) & 15) | (1_u32 & !neg_u32);
    let ovf_hi = shr_u128_ct(yu, 127 - sh_neg);
    let ovf_bit = ((ovf_hi | ovf_hi.wrapping_neg()) >> 127) as i128;
    let ovf_small = (-ovf_bit) & neg_small;
    let sat_mask = lt_neg8 | ovf_small;
    let neg_in_range = neg_small & !ovf_small;
    let neg_val = shl_u128_ct(yu, sh_neg) as i128;

    let m_gt0 = black_box(gt0);
    let m_eq0 = black_box(eq0);
    let m_neg = black_box(neg_in_range);
    let m_sat = black_box(sat_mask);

    (pos_val & m_gt0) | (y_q120 & m_eq0) | (neg_val & m_neg) | (i128::MAX & m_sat)
}

/// Constant-time, division-free internal `1 / y` in `Q7.120` for `y in [5/4, 2]`.
#[inline(always)]
const fn newton_recip_step_q120(x_pos: i128, r: i128) -> i128 {
    let xr = mul_round_nearest_q120(x_pos, r);
    mul_round_nearest_q120(r, TWO_Q120 - xr)
}

#[inline(always)]
const fn recip_y_on_five_fourths_to_two_q120(y_q120: i128) -> i128 {
    let y_pos = y_q120 & i128::MAX;
    let r1 = newton_recip_step_q120(y_pos, SEED_INV_Y_8_OVER_13_Q120);
    let r2 = newton_recip_step_q120(y_pos, r1);
    let r3 = newton_recip_step_q120(y_pos, r2);
    let r4 = newton_recip_step_q120(y_pos, r3);
    let r5 = newton_recip_step_q120(y_pos, r4);
    newton_recip_step_q120(y_pos, r5)
}

#[inline(always)]
const fn newton_recip_core_q120(d_q120: i128) -> i128 {
    let d_pos = d_q120 & i128::MAX;
    let y1 = newton_recip_step_q120(d_pos, SEED_RECIP_16_OVER_41_Q120);
    let y2 = newton_recip_step_q120(d_pos, y1);
    let y3 = newton_recip_step_q120(d_pos, y2);
    let y4 = newton_recip_step_q120(d_pos, y3);
    let y5 = newton_recip_step_q120(d_pos, y4);
    let y6 = newton_recip_step_q120(d_pos, y5);
    newton_recip_step_q120(d_pos, y6)
}

#[inline(always)]
const fn newton_heron_step_q120(d_pos: i128, y: i128) -> i128 {
    let inv_y = recip_y_on_five_fourths_to_two_q120(y);
    let d_over_y = mul_round_nearest_q120(d_pos, inv_y);
    (y + d_over_y) >> 1
}

#[inline(always)]
const fn newton_sqrt_core_q120(d_q120: i128) -> i128 {
    let d_pos = d_q120 & i128::MAX;
    let y1 = newton_heron_step_q120(d_pos, SEED_SQRT_13_OVER_8_Q120);
    let y2 = newton_heron_step_q120(d_pos, y1);
    let y3 = newton_heron_step_q120(d_pos, y2);
    let y4 = newton_heron_step_q120(d_pos, y3);
    let y5 = newton_heron_step_q120(d_pos, y4);
    newton_heron_step_q120(d_pos, y5)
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

/// Branch-free, range-reduced division-free positive reciprocal `1 / d` in `Q64.64` for
/// arbitrary `d > 0` (including top-level `~20,000` `ffLDL` diagonals), matching
/// `ArcheFN.dyadic_recip_range_reduction_sound`:
/// normalizes `d` by `2^s` into `[2, 4) subset [25/16, 4]` in wide `Q7.120`, runs 7 Newton steps,
/// and shifts back by `2^(-s)` with single nearest rounding to `Q64.64`. Returns `ZERO` if `d <= 0`.
#[inline(never)]
pub const fn recip_pos_fused_q64_64(d: Q64_64) -> Q64_64 {
    let pos_mask = black_box((d.0.wrapping_neg() & !d.0) >> 127);
    let u = ((d.0 & pos_mask) as u128) | (1_u128 & !(pos_mask as u128));
    let msb = 127 - (u.leading_zeros() as i32);
    let s = msb - 65;

    let d_q120 = norm_u128_to_q120_ct(u, 121 - msb);
    let y_q120 = newton_recip_core_q120(d_q120);
    let out_raw = round_q120_to_q64_ct(y_q120, 56 + s);
    Q64_64(out_raw & pos_mask)
}

/// Branch-free, range-reduced division-free positive square root `sqrt(d)` in `Q64.64` for
/// arbitrary `d > 0`, matching `ArcheFN.sqrtRangeReduced` and
/// `ArcheFN.dyadic_sqrt_range_reduction_sound`:
/// normalizes `d` by an even power `2^(2 * e)` into `[1, 4)` in wide `Q7.120`, folds `[1, 25/16)`
/// via `2 * d_even in [2, 25/8) subset [25/16, 4]` and `INV_SQRT2_Q120`, runs 6 Heron steps, and
/// scales by `2^e` with single nearest rounding to `Q64.64`. Returns `ZERO` if `d <= 0`.
#[inline(never)]
pub const fn sqrt_pos_fused_q64_64(d: Q64_64) -> Q64_64 {
    let pos_mask = black_box((d.0.wrapping_neg() & !d.0) >> 127);
    let u = ((d.0 & pos_mask) as u128) | (1_u128 & !(pos_mask as u128));
    let msb = 127 - (u.leading_zeros() as i32);
    let e = (msb - 64) >> 1;

    let d_even_q120 = norm_u128_to_q120_ct(u, 56 - 2 * e);
    let fold_mask = black_box((d_even_q120.wrapping_sub(THRESH_25_OVER_16_Q120)) >> 127);
    let d_in_q120 = ((d_even_q120 << 1) & fold_mask) | (d_even_q120 & !fold_mask);
    let y_raw_q120 = newton_sqrt_core_q120(d_in_q120);
    let y_folded_q120 = mul_round_nearest_q120(y_raw_q120, INV_SQRT2_Q120);
    let y_q120 = (y_folded_q120 & fold_mask) | (y_raw_q120 & !fold_mask);

    let out_raw = round_q120_to_q64_ct(y_q120, 56 - e);
    Q64_64(out_raw & pos_mask)
}
