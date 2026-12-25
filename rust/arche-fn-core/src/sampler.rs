// Copyright (c) 2026 Stella Tingjin Dong.
// Dual-licensed under Apache-2.0 OR MIT.

//! Constant-time fixed-point `BerExp` (defaulting to the Lean-certified degree-12 unsigned `u64`
//! `Q0.64` minimax polynomial with `< 2^(-61)` total error and 0 `Real.exp`), 18-entry 72-bit
//! `BaseSampler` RCDT scan, and outer NIST FIPS 206 (`FN-DSA-512` / `FN-DSA-1024`) signature norm
//! gates (signer `‖s‖_∞ <= 840` + decoupled verifier `‖s‖_∞ <= 2047`), matching
//! `ArcheFN/Sampling/BerExpAndSamplerZ.lean` bit-for-bit under `#![forbid(unsafe_code)]`.

use core::hint::black_box;

use crate::dyadic::{mul_round_nearest_q64_64, Q64_64};
use crate::{N1024, N512};

/// NIST FIPS 206 `FN-DSA-512` squared Euclidean signature norm bound `beta_2^2 = 34,034,726`
/// (`ArcheFN.beta2Sq_fn512`).
pub const BETA2_SQ_FN512: u64 = 34_034_726;

/// NIST FIPS 206 `FN-DSA-1024` squared Euclidean signature norm bound `beta_2^2 = 70,265,242`
/// (`ArcheFN.beta2Sq_fn1024`).
pub const BETA2_SQ_FN1024: u64 = 70_265_242;

/// Signer `L_infinity` rejection bound `840` (`ArcheFN.linfBound_fndsa`).
pub const LINF_BOUND_FNDSA: i16 = 840;

/// Decoupled verifier `L_infinity` Golomb-Rice range bound `2047` (`ArcheFN.linfBound_verify_max`),
/// enabling 100% third-party FIPS 206 `(840, 2047]` signature verification interoperability.
pub const LINF_BOUND_VERIFY_MAX: i16 = 2_047;

const LINF_SQ_BOUND_FNDSA: u64 = 840 * 840;
const LINF_SQ_BOUND_VERIFY_MAX: u64 = 2_047 * 2_047;

/// Certified 13-entry unsigned `u64` (`Q0.64`) minimax polynomial coefficients `u12[0..=12]` for
/// `exp(-r)` on `r in [0, ln 2]` (`(-1)^m * u12[m] / 2^64`), certified with `< 2^(-61)` total
/// evaluation error via 84-point pure-`ℚ` Bernstein hulls in
/// `ArcheFN.berExp_minimax12_q0_64_bernstein_cert`.
pub const BEREXP_MINIMAX12_U64: [u64; 13] = [
    18_446_744_073_709_551_615,
    18_446_744_073_709_551_355,
    9_223_372_036_854_754_624,
    3_074_457_345_617_583_493,
    768_614_336_393_383_637,
    153_722_867_170_663_712,
    25_620_477_181_904_061,
    3_660_065_302_155_508,
    457_499_892_308_195,
    50_816_946_316_084,
    5_059_813_407_685,
    441_126_035_563,
    27_298_737_588,
];

/// Certified upper domain bound `LN2_UPPER` (`>= ln 2`) for `horner_berexp_minimax12_u64`.
/// Inputs `r > BEREXP_MINIMAX12_MAX_R_U64` (including `r >= Q64_64::ONE`) saturate branchlessly
/// to this bound so `r` never truncates modulo `2^64` back to `0`.
pub const BEREXP_MINIMAX12_MAX_R_U64: u64 = 12_786_317_476_430_348_288;

#[inline(always)]
const fn horner_step_u64(r: u128, acc: u64, coeff: u64) -> u64 {
    let prod = r * (acc as u128) + (1_u128 << 63);
    coeff.wrapping_sub((prod >> 64) as u64)
}

/// Constant-time 12-step unrolled unsigned `u64 x u64 -> u128` alternating Horner evaluation of
/// `exp(-r)` in `Q0.64` on `r_u64 in [0, LN2_Q64]`, matching `ArcheFN.hornerBerExpMinimax12U64`
/// bit-for-bit with zero conditional branches in emitted ARM64 assembly.
#[inline(never)]
pub const fn horner_berexp_minimax12_u64(r_u64: u64) -> u64 {
    let r = r_u64 as u128;
    let mut acc = BEREXP_MINIMAX12_U64[12];
    acc = horner_step_u64(r, acc, BEREXP_MINIMAX12_U64[11]);
    acc = horner_step_u64(r, acc, BEREXP_MINIMAX12_U64[10]);
    acc = horner_step_u64(r, acc, BEREXP_MINIMAX12_U64[9]);
    acc = horner_step_u64(r, acc, BEREXP_MINIMAX12_U64[8]);
    acc = horner_step_u64(r, acc, BEREXP_MINIMAX12_U64[7]);
    acc = horner_step_u64(r, acc, BEREXP_MINIMAX12_U64[6]);
    acc = horner_step_u64(r, acc, BEREXP_MINIMAX12_U64[5]);
    acc = horner_step_u64(r, acc, BEREXP_MINIMAX12_U64[4]);
    acc = horner_step_u64(r, acc, BEREXP_MINIMAX12_U64[3]);
    acc = horner_step_u64(r, acc, BEREXP_MINIMAX12_U64[2]);
    acc = horner_step_u64(r, acc, BEREXP_MINIMAX12_U64[1]);
    horner_step_u64(r, acc, BEREXP_MINIMAX12_U64[0])
}

/// Branchless constant-time saturation clamp of a signed 128-bit `BerExp` dyadic shift `s`
/// to `[0, 64]`, eliminating `s as u32` modulo-`2^32` wraparound bypasses (`1 << 32 -> 0`).
#[inline]
pub const fn clamp_exp_shift_u32(s: i128) -> u32 {
    let nonneg = s & !(s >> 127);
    let hi = (nonneg as u128) >> 6;
    let ge64_bit = ((hi | hi.wrapping_neg()) >> 127) as u32;
    let ge64_mask = 0_u32.wrapping_sub(ge64_bit);
    let low = (nonneg as u32) & 63;
    (low & !ge64_mask) | (64 & ge64_mask)
}

/// Constant-time `u64` dyadic shift `⌊p_r / 2^s⌋` with strict bitwise zeroing whenever `s >= 64`,
/// matching `ArcheFN.berExpStrictBitVec64` (`ArcheFN.berExp_keep_mask_bitvec_exact`) bit-for-bit.
#[inline(never)]
pub const fn ber_exp_strict_u64(s: u32, p_r: u64) -> u64 {
    let s_opaque = black_box(s);
    let sh = s_opaque & 63;
    let shifted = p_r >> sh;
    let lt64_bit = ((s_opaque as u64).wrapping_sub(64)) >> 63;
    let keep_mask = black_box(0_u64.wrapping_sub(lt64_bit));
    shifted & keep_mask
}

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

/// Quantized `Q64.64` coefficients `(-1)^j / j!` (`j = 0..=12`, 13 terms) for degree-12 Maclaurin `exp(-r)`.
pub const EXP_NEG_COEFFS_DEG12: [Q64_64; 13] = build_exp_neg_coeffs_q64::<13>();

/// Quantized `Q64.64` coefficients `(-1)^j / j!` (`j = 0..=16`, 17 terms) for degree-16 Maclaurin `exp(-r)`.
pub const EXP_NEG_COEFFS_DEG16: [Q64_64; 17] = build_exp_neg_coeffs_q64::<17>();

/// Constant-time degree-12 Maclaurin `Q64.64` Horner evaluation of `exp(-r)` on `r in [0, ln 2]`
/// matching `ArcheFN.hornerFix` (`< 2^(-36)` truncation remainder certified in Lean 4).
#[inline]
pub const fn horner_exp_neg_deg12_q64_64(r: Q64_64) -> Q64_64 {
    let r_nonneg = Q64_64(r.0 & !(r.0 >> 127));
    let mut acc = EXP_NEG_COEFFS_DEG12[12];
    let mut j: usize = 12;
    while j > 0 {
        j -= 1;
        acc = EXP_NEG_COEFFS_DEG12[j].add(mul_round_nearest_q64_64(r_nonneg, acc));
    }
    acc
}

/// Constant-time degree-16 Maclaurin `Q64.64` Horner evaluation of `exp(-r)` on `r in [0, ln 2]`
/// matching `ArcheFN.hornerFix` (`< 2^(-52)` truncation remainder certified in Lean 4).
#[inline]
pub const fn horner_exp_neg_q64_64(r: Q64_64) -> Q64_64 {
    let r_nonneg = Q64_64(r.0 & !(r.0 >> 127));
    let mut acc = EXP_NEG_COEFFS_DEG16[16];
    let mut j: usize = 16;
    while j > 0 {
        j -= 1;
        acc = EXP_NEG_COEFFS_DEG16[j].add(mul_round_nearest_q64_64(r_nonneg, acc));
    }
    acc
}

/// Constant-time dyadic shift `2^(-s) * p_r` in `Q64.64` with strict bitwise zeroing whenever
/// `s >= 64`, matching `ArcheFN.berExpScale true s p_r`.
#[inline]
pub const fn ber_exp_strict_q64_64(s: u32, p_r: Q64_64) -> Q64_64 {
    let s_opaque = black_box(s);
    let sh = s_opaque & 63;
    let shifted = p_r.0 >> sh;
    let lt64_bit = (((s_opaque as u64).wrapping_sub(64)) >> 63) as i128;
    let keep_mask = black_box(-lt64_bit);
    Q64_64(shifted & keep_mask)
}

/// Default production constant-time `BerExp` coin sampler using the Lean-certified 12-step
/// unsigned `u64` `Q0.64` minimax polynomial (`< 2^(-61)` total error, 12 `u64x64->u128` multiplies).
/// Branchlessly saturates `r_nonneg > BEREXP_MINIMAX12_MAX_R_U64` (including `r >= Q64_64::ONE`)
/// so `r` never wraps modulo `2^64` to `0`.
#[inline]
pub const fn ber_exp_coin_ct(s: u32, r: Q64_64, rand_u64: u64) -> u8 {
    let r_nonneg = r.0 & !(r.0 >> 127);
    let diff = (BEREXP_MINIMAX12_MAX_R_U64 as i128).wrapping_sub(r_nonneg);
    let gt_max_mask = black_box(diff >> 127) as u64;
    let r_u64 = ((r_nonneg as u64) & !gt_max_mask) | (BEREXP_MINIMAX12_MAX_R_U64 & gt_max_mask);
    let p_r = horner_berexp_minimax12_u64(r_u64);
    let scaled = ber_exp_strict_u64(s, p_r);
    let u = black_box(rand_u64) as u128;
    let p = black_box(scaled) as u128;
    (((u.wrapping_sub(p)) >> 127) & 1) as u8
}

/// Legacy degree-16 `Q64.64` Maclaurin `BerExp` coin sampler retained for A/B microbenchmarking.
#[inline]
pub const fn ber_exp_coin_maclaurin16_ct(s: u32, r: Q64_64, rand_u64: u64) -> u8 {
    let p_r = horner_exp_neg_q64_64(r);
    let scaled = ber_exp_strict_q64_64(s, p_r);
    let clamped_pos = scaled.0 & !((scaled.0) >> 127);
    let u = black_box(rand_u64) as u128;
    let p = black_box(clamped_pos as u128);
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

/// Constant-time 72-bit RCDT half-Gaussian `BaseSampler` (`z in 0..=18`), matching
/// `ArcheFN.baseSamplerRcdtBitVec` (`ArcheFN.rcdt72_full_scan_bitvec128_exact`) bit-for-bit.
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

#[inline]
fn check_norm_param_ct(s1: &[i16], s2: &[i16], is_1024: bool, linf_sq_bound: u64) -> bool {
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
        bad_linf |= (linf_sq_bound.wrapping_sub(sq1)) >> 63;
        bad_linf |= (linf_sq_bound.wrapping_sub(sq2)) >> 63;
        norm_sq = norm_sq.wrapping_add(sq1).wrapping_add(sq2);
    }

    let beta2_sq = if is_1024 {
        BETA2_SQ_FN1024
    } else {
        BETA2_SQ_FN512
    };
    let bad_l2 = (beta2_sq.wrapping_sub(norm_sq)) >> 63;
    black_box(bad_linf | bad_l2) == 0
}

/// Constant-time signer outer acceptance predicate (`ArcheFN.fips206NormAccepted`):
/// enforces `‖(s1, s2)‖_infinity <= 840` and `‖(s1, s2)‖_2^2 <= beta_2^2`.
pub fn check_fips206_sig_norm(s1: &[i16], s2: &[i16], is_1024: bool) -> bool {
    check_norm_param_ct(s1, s2, is_1024, LINF_SQ_BOUND_FNDSA)
}

/// Decoupled constant-time verifier acceptance predicate (`ArcheFN.verify_decoupled_linf2047_interop`):
/// enforces `‖(s1, s2)‖_infinity <= 2047` (full Golomb-Rice range) and `‖(s1, s2)‖_2^2 <= beta_2^2`,
/// providing 100% interoperability with third-party FIPS 206 / Falcon signers emitting coefficients in `(840, 2047]`.
pub fn check_fips206_verify_norm(s1: &[i16], s2: &[i16], is_1024: bool) -> bool {
    check_norm_param_ct(s1, s2, is_1024, LINF_SQ_BOUND_VERIFY_MAX)
}
