// Copyright (c) 2026 Stella Tingjin Dong.
// Dual-licensed under Apache-2.0 OR MIT.

//! Constant-time fixed-point `BerExp`, 18-entry 72-bit `BaseSampler` RCDT scan, and outer
//! NIST FIPS 206 (`FN-DSA-512` / `FN-DSA-1024`) signature norm acceptance gate, matching
//! `ArcheFN/Sampling/BerExpAndSamplerZ.lean` bit-for-bit with zero secret-dependent branches.

use crate::dyadic::{mul_round_nearest_q64_64, Q64_64};
use crate::{N1024, N512};

/// NIST FIPS 206 `FN-DSA-512` squared Euclidean signature norm bound `beta_2^2 = 34,034,726`
/// (`ArcheFN.beta2Sq_fn512`).
pub const BETA2_SQ_FN512: u64 = 34_034_726;

/// NIST FIPS 206 `FN-DSA-1024` squared Euclidean signature norm bound `beta_2^2 = 70,265,242`
/// (`ArcheFN.beta2Sq_fn1024`).
pub const BETA2_SQ_FN1024: u64 = 70_265_242;

/// NIST FIPS 206 signature coefficient `L_infinity` bound `840` (`ArcheFN.linfBound_fndsa`).
pub const LINF_BOUND_FNDSA: i16 = 840;

const LINF_SQ_BOUND_FNDSA: u64 = 840 * 840;

const fn factorial_u128(n: usize) -> u128 {
    let mut acc: u128 = 1;
    let mut k: usize = 2;
    while k <= n {
        acc *= k as u128;
        k += 1;
    }
    acc
}

const fn build_exp_neg_coeffs_q64<const N: usize>() -> [Q64_64; N] {
    let mut out = [Q64_64::ZERO; N];
    out[0] = Q64_64::ONE;
    if N > 1 {
        out[1] = Q64_64(-(1_i128 << 64));
    }
    let mut j: usize = 2;
    while j < N {
        let fact = factorial_u128(j);
        let mag = (((1_u128 << 64) + (fact / 2)) / fact) as i128;
        out[j] = if (j & 1) == 0 {
            Q64_64(mag)
        } else {
            Q64_64(-mag)
        };
        j += 1;
    }
    out
}

/// Quantized `Q64.64` coefficients `(-1)^j / j!` (`j = 0..=12`, 13 terms) for degree-12 `exp(-r)`.
pub const EXP_NEG_COEFFS_DEG12: [Q64_64; 13] = build_exp_neg_coeffs_q64::<13>();

/// Quantized `Q64.64` coefficients `(-1)^j / j!` (`j = 0..=16`, 17 terms) for degree-16 `exp(-r)`.
pub const EXP_NEG_COEFFS_DEG16: [Q64_64; 17] = build_exp_neg_coeffs_q64::<17>();

/// Constant-time degree-12 `Q64.64` Horner evaluation of `exp(-r)` on `r in [0, ln 2]`
/// matching `ArcheFN.hornerFix` (`< 2^(-36)` truncation remainder certified in Lean 4).
#[inline]
pub const fn horner_exp_neg_deg12_q64_64(r: Q64_64) -> Q64_64 {
    let mut acc = EXP_NEG_COEFFS_DEG12[12];
    let mut j: usize = 12;
    while j > 0 {
        j -= 1;
        acc = EXP_NEG_COEFFS_DEG12[j].add(mul_round_nearest_q64_64(r, acc));
    }
    acc
}

/// Constant-time degree-16 `Q64.64` Horner evaluation of `exp(-r)` on `r in [0, ln 2]`
/// matching `ArcheFN.hornerFix` (`< 2^(-52)` truncation remainder certified in Lean 4).
#[inline]
pub const fn horner_exp_neg_q64_64(r: Q64_64) -> Q64_64 {
    let mut acc = EXP_NEG_COEFFS_DEG16[16];
    let mut j: usize = 16;
    while j > 0 {
        j -= 1;
        acc = EXP_NEG_COEFFS_DEG16[j].add(mul_round_nearest_q64_64(r, acc));
    }
    acc
}

/// Constant-time dyadic shift `2^(-s) * p_r` in `BerExp` with **strict bitwise zeroing whenever
/// `s >= 64`**, matching `ArcheFN.berExpScale true s p_r` and mathematically preventing the
/// `BerExp` `s >= 64 -> 63` shift-saturation Renyi-2 catastrophe with zero branches.
#[inline]
pub const fn ber_exp_strict_q64_64(s: u32, p_r: Q64_64) -> Q64_64 {
    let sh = s & 63;
    let shifted = p_r.0 >> sh;
    let lt64_bit = (((s as u64).wrapping_sub(64)) >> 63) as i128;
    let keep_mask = -lt64_bit;
    Q64_64(shifted & keep_mask)
}

/// Constant-time Bernoulli coin sampler returning `1` with probability `2^(-s) * exp(-r)` and
/// `0` otherwise, given uniform random `rand_u64` (`0 <= rand_u64 < 2^64`).
#[inline]
pub const fn ber_exp_coin_ct(s: u32, r: Q64_64, rand_u64: u64) -> u8 {
    let p_r = horner_exp_neg_q64_64(r);
    let scaled = ber_exp_strict_q64_64(s, p_r);
    let clamped_pos = scaled.0 & !((scaled.0) >> 127);
    let u = rand_u64 as u128;
    let p = clamped_pos as u128;
    (((u.wrapping_sub(p)) >> 127) & 1) as u8
}

/// Canonical 18-entry 72-bit Reverse Cumulative Distribution Table (RCDT) for the Falcon /
/// NIST FIPS 206 half-Gaussian `BaseSampler` (`sigma_0 = 1.8205`, `z in {0, ..., 18}`).
pub const FALCON_RCDT_72: [u128; 18] = [
    0x00c7_e684_2495_ed7c_2714,
    0x0067_69ce_2ec4_f075_9e0b,
    0x002a_0cc1_cf4e_ab32_f6a6,
    0x000d_305a_9a96_9433_702c,
    0x0003_267b_3e71_7024_650e,
    0x0000_916f_02f4_24dd_6233,
    0x0000_13ae_8927_bec2_ff66,
    0x0000_01fd_9970_d4a3_3838,
    0x0000_0026_682a_bbd4_398c,
    0x0000_0002_270a_2f69_9b61,
    0x0000_0000_16ee_5431_faf3,
    0x0000_0000_00b5_313c_efbf,
    0x0000_0000_0004_2518_caf2,
    0x0000_0000_0000_11fa_c6ca,
    0x0000_0000_0000_0039_beaa,
    0x0000_0000_0000_0000_8945,
    0x0000_0000_0000_0000_00f1,
    0x0000_0000_0000_0000_0001,
];

/// Constant-time 72-bit RCDT half-Gaussian `BaseSampler` (`z in 0..=18`):
/// scans all 18 entries of `FALCON_RCDT_72` unconditionally with zero secret-dependent branches
/// and zero secret-dependent memory indexing.
#[inline]
pub const fn base_sampler_rcdt_ct(u72_lo: u64, u72_hi: u8) -> u32 {
    let u: u128 = (u72_lo as u128) | ((u72_hi as u128) << 64);
    let mut z: u32 = 0;
    let mut k: usize = 0;
    while k < 18 {
        let t = FALCON_RCDT_72[k];
        let lt_bit = ((u.wrapping_sub(t)) >> 127) as u32;
        z = z.wrapping_add(lt_bit);
        k += 1;
    }
    z
}

/// Constant-time verification of the NIST FIPS 206 outer signature acceptance predicate
/// (`ArcheFN.fips206NormAccepted`): checks both `‖(s1, s2)‖_infinity <= 840` and
/// `‖(s1, s2)‖_2^2 <= 34_034_726` (`FN-DSA-512`) or `70_265_242` (`FN-DSA-1024`) with zero
/// coefficient-dependent branches.
pub fn check_fips206_sig_norm(s1: &[i16], s2: &[i16], is_1024: bool) -> bool {
    let expected_len = if is_1024 { N1024 } else { N512 };
    if s1.len() != expected_len || s2.len() != expected_len {
        return false;
    }

    let mut norm_sq: u64 = 0;
    let mut bad_linf: u64 = 0;
    for i in 0..expected_len {
        let v1 = s1[i] as i64;
        let v2 = s2[i] as i64;
        let sq1 = (v1 * v1) as u64;
        let sq2 = (v2 * v2) as u64;
        bad_linf |= (LINF_SQ_BOUND_FNDSA.wrapping_sub(sq1)) >> 63;
        bad_linf |= (LINF_SQ_BOUND_FNDSA.wrapping_sub(sq2)) >> 63;
        norm_sq = norm_sq.wrapping_add(sq1).wrapping_add(sq2);
    }

    let beta2_sq = if is_1024 {
        BETA2_SQ_FN1024
    } else {
        BETA2_SQ_FN512
    };
    let bad_l2 = (beta2_sq.wrapping_sub(norm_sq)) >> 63;
    (bad_linf | bad_l2) == 0
}
