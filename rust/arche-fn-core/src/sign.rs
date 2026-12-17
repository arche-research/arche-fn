// Copyright (c) 2026 Stella Tingjin Dong.
// Dual-licensed under Apache-2.0 OR MIT.

//! End-to-end `#![no_std]`, zero-float, constant-time NIST FIPS 206 (`FN-DSA-512` and
//! `FN-DSA-1024`) secret-key `ffLDL` expansion, negacyclic polynomial FFT, bimodal `SamplerZ`,
//! recursive `ffSampling`, deterministic signing, and signature verification.

use crate::codec::{
    decode_public_key_1024, decode_public_key_512, decode_signature_1024, decode_signature_512,
    encode_signature_1024, encode_signature_512, CodecError, NONCE_LEN, SIG_LEN_1024, SIG_LEN_512,
};
use crate::dyadic::{
    cmul_round_q64_64, in_signed_bits_96, mul_floor_q64_64, mul_q32_64, mul_round_nearest_q64_64,
    CFixQ64, Q64_64,
};
use crate::fft::{merge_step_q64_64, split_step_q64_64, TWIDDLES_1024};
use crate::ldl::{recip_pos_fused_q64_64, sqrt_pos_fused_q64_64, INVQ_WIDE_64};
use crate::ntt::{poly_mul_i16_u16_mod_q_1024, poly_mul_i16_u16_mod_q_512, Q_MOD};
use crate::sampler::{base_sampler_rcdt_ct, ber_exp_coin_ct, check_fips206_sig_norm};
use crate::sha3::{hash_to_point_1024, hash_to_point_512, Shake256};
use crate::{DEPTH1024, DEPTH512, N1024, N512};

/// Nearest-rounded `ln(2)` in `Q64.64` (`12_786_308_645_202_655_660 / 2^64`).
pub const LN2_Q64: Q64_64 = Q64_64(12_786_308_645_202_655_660);

/// Nearest-rounded `1 / ln(2)` in `Q64.64` (`26_613_026_195_688_644_983 / 2^64`).
pub const INV_LN2_Q64: Q64_64 = Q64_64(26_613_026_195_688_644_983);

/// Nearest-rounded `1 / (2 * sigma_max^2)` in `Q64.64` for `sigma_max = 1.8205 = 3641 / 2000`.
pub const INV_2SIGMA_MAX_SQ_Q64: Q64_64 = Q64_64(2_782_968_946_271_683_606);

/// Nearest-rounded `1 / (2 * sigma_512^2)` in `Q64.64` (`sigma_512 = 165.7366171829776...`).
pub const INV_2SIGMA_SQ_512_Q64: Q64_64 = Q64_64(335_778_423_880_010);

/// Nearest-rounded `1 / (2 * sigma_1024^2)` in `Q64.64` (`sigma_1024 = 168.38857144654395...`).
pub const INV_2SIGMA_SQ_1024_Q64: Q64_64 = Q64_64(325_285_348_133_825);

/// Nearest-rounded `sigma_min / sigma = 1 / (1.17 * sqrt(12289))` in `Q64.64`.
pub const SIGMA_MIN_OVER_SIGMA_Q64: Q64_64 = Q64_64(142_224_884_134_621_945);

const TREE_L10_LEN_512: usize = DEPTH512 * (N512 / 2); // 9 * 256 = 2,304
const TREE_L10_LEN_1024: usize = DEPTH1024 * (N1024 / 2); // 10 * 512 = 5,120
const MAX_SIGN_ATTEMPTS: u32 = 128;

/// Precomputed `Q64.64` leaf parameters `(dss, ccs)` for constant-time `SamplerZ`:
/// `dss = d_leaf / (2 * sigma^2) = 1 / (2 * sigma_leaf^2)` and
/// `ccs = (sigma_min / sigma) * sqrt(d_leaf) = sigma_min / sigma_leaf`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct LeafParam {
    pub dss: Q64_64,
    pub ccs: Q64_64,
}

impl LeafParam {
    pub const ZERO: Self = Self {
        dss: Q64_64::ZERO,
        ccs: Q64_64::ZERO,
    };
}

/// Stack-safe `#![no_std]` expanded `Q64.64` NTRU signing key and `ffLDL` tree for `FN-DSA-512`.
#[derive(Clone, Debug)]
pub struct ExpandedKey512 {
    pub fft_f: [CFixQ64; N512],
    pub fft_g: [CFixQ64; N512],
    pub fft_big_f: [CFixQ64; N512],
    pub fft_big_g: [CFixQ64; N512],
    pub root_l10: [CFixQ64; N512],
    pub left_l10: [CFixQ64; TREE_L10_LEN_512],
    pub right_l10: [CFixQ64; TREE_L10_LEN_512],
    pub left_leaves: [LeafParam; N512],
    pub right_leaves: [LeafParam; N512],
}

impl ExpandedKey512 {
    /// Zero-initialized `ExpandedKey512` suitable for static or caller-managed buffers.
    pub const fn zeroed() -> Self {
        Self {
            fft_f: [CFixQ64::ZERO; N512],
            fft_g: [CFixQ64::ZERO; N512],
            fft_big_f: [CFixQ64::ZERO; N512],
            fft_big_g: [CFixQ64::ZERO; N512],
            root_l10: [CFixQ64::ZERO; N512],
            left_l10: [CFixQ64::ZERO; TREE_L10_LEN_512],
            right_l10: [CFixQ64::ZERO; TREE_L10_LEN_512],
            left_leaves: [LeafParam::ZERO; N512],
            right_leaves: [LeafParam::ZERO; N512],
        }
    }
}

/// Stack-safe `#![no_std]` expanded `Q64.64` NTRU signing key and `ffLDL` tree for `FN-DSA-1024`.
#[derive(Clone, Debug)]
pub struct ExpandedKey1024 {
    pub fft_f: [CFixQ64; N1024],
    pub fft_g: [CFixQ64; N1024],
    pub fft_big_f: [CFixQ64; N1024],
    pub fft_big_g: [CFixQ64; N1024],
    pub root_l10: [CFixQ64; N1024],
    pub left_l10: [CFixQ64; TREE_L10_LEN_1024],
    pub right_l10: [CFixQ64; TREE_L10_LEN_1024],
    pub left_leaves: [LeafParam; N1024],
    pub right_leaves: [LeafParam; N1024],
}

impl ExpandedKey1024 {
    /// Zero-initialized `ExpandedKey1024` suitable for static or caller-managed buffers.
    pub const fn zeroed() -> Self {
        Self {
            fft_f: [CFixQ64::ZERO; N1024],
            fft_g: [CFixQ64::ZERO; N1024],
            fft_big_f: [CFixQ64::ZERO; N1024],
            fft_big_g: [CFixQ64::ZERO; N1024],
            root_l10: [CFixQ64::ZERO; N1024],
            left_l10: [CFixQ64::ZERO; TREE_L10_LEN_1024],
            right_l10: [CFixQ64::ZERO; TREE_L10_LEN_1024],
            left_leaves: [LeafParam::ZERO; N1024],
            right_leaves: [LeafParam::ZERO; N1024],
        }
    }
}

/// Errors that can occur during deterministic signing.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SignError {
    InvalidKeyBasis,
    RejectionBudgetExhausted,
    Codec(CodecError),
}

#[inline]
const fn bitrev(mut x: usize, bits: usize) -> usize {
    let mut r = 0_usize;
    let mut i = 0;
    while i < bits {
        r = (r << 1) | (x & 1);
        x >>= 1;
        i += 1;
    }
    r
}

/// Natural-order primitive `2^(level + 1)`-th root `exp(i * pi * (2 * j + 1) / 2^level)`
/// fetched directly from `TWIDDLES_1024`.
#[inline]
const fn natural_twiddle(level: usize, j: usize) -> CFixQ64 {
    let base = (1_usize << (level - 1)) - 1;
    let idx = if level == 1 {
        0
    } else {
        bitrev(j, level - 1)
    };
    TWIDDLES_1024[base + idx]
}

fn split_poly_step(x: &[CFixQ64], y0: &mut [CFixQ64], y1: &mut [CFixQ64], depth: usize) {
    let half = 1_usize << (depth - 1);
    for j in 0..half {
        let tw = natural_twiddle(depth, j);
        let (u0, u1) = split_step_q64_64(tw, x[j], x[j + half]);
        y0[j] = u0;
        y1[j] = u1;
    }
}

fn merge_poly_step(y0: &[CFixQ64], y1: &[CFixQ64], out: &mut [CFixQ64], depth: usize) {
    let half = 1_usize << (depth - 1);
    for j in 0..half {
        let tw = natural_twiddle(depth, j);
        let (x0, x1) = merge_step_q64_64(tw, y0[j], y1[j]);
        out[j] = x0;
        out[j + half] = x1;
    }
}

fn fft_forward_generic<const N: usize, const K: usize>(buf: &mut [CFixQ64; N]) {
    for i in 0..N {
        let rev = bitrev(i, K);
        if i < rev {
            buf.swap(i, rev);
        }
    }
    for level in 1..=K {
        let len = 1_usize << level;
        let half = len >> 1;
        let mut start = 0_usize;
        while start < N {
            for j in 0..half {
                let tw = natural_twiddle(level, j);
                let (x0, x1) = merge_step_q64_64(tw, buf[start + j], buf[start + j + half]);
                buf[start + j] = x0;
                buf[start + j + half] = x1;
            }
            start += len;
        }
    }
}

fn fft_inverse_generic<const N: usize, const K: usize>(buf: &mut [CFixQ64; N]) {
    let mut level = K;
    while level >= 1 {
        let len = 1_usize << level;
        let half = len >> 1;
        let mut start = 0_usize;
        while start < N {
            for j in 0..half {
                let tw = natural_twiddle(level, j);
                let (y0, y1) = split_step_q64_64(tw, buf[start + j], buf[start + j + half]);
                buf[start + j] = y0;
                buf[start + j + half] = y1;
            }
            start += len;
        }
        level -= 1;
    }
    for i in 0..N {
        let rev = bitrev(i, K);
        if i < rev {
            buf.swap(i, rev);
        }
    }
}

/// Forward negacyclic polynomial evaluation `Z[X]/(X^512 + 1) -> C^512` in `Q64.64`.
pub fn fft_forward_q64_64_512(buf: &mut [CFixQ64; N512]) {
    fft_forward_generic::<N512, DEPTH512>(buf);
}

/// Inverse negacyclic polynomial interpolation `C^512 -> Q[X]/(X^512 + 1)` in `Q64.64`.
pub fn fft_inverse_q64_64_512(buf: &mut [CFixQ64; N512]) {
    fft_inverse_generic::<N512, DEPTH512>(buf);
}

/// Forward negacyclic polynomial evaluation `Z[X]/(X^1024 + 1) -> C^1024` in `Q64.64`.
pub fn fft_forward_q64_64_1024(buf: &mut [CFixQ64; N1024]) {
    fft_forward_generic::<N1024, DEPTH1024>(buf);
}

/// Inverse negacyclic polynomial interpolation `C^1024 -> Q[X]/(X^1024 + 1)` in `Q64.64`.
pub fn fft_inverse_q64_64_1024(buf: &mut [CFixQ64; N1024]) {
    fft_inverse_generic::<N1024, DEPTH1024>(buf);
}

#[inline]
const fn cplx_sq_norm_q64_64(z: CFixQ64) -> Q64_64 {
    let re2 = mul_round_nearest_q64_64(z.re, z.re);
    let im2 = mul_round_nearest_q64_64(z.im, z.im);
    re2.add(im2)
}

#[inline]
const fn cplx_scale_real_q64_64(z: CFixQ64, s: Q64_64) -> CFixQ64 {
    CFixQ64 {
        re: mul_round_nearest_q64_64(z.re, s),
        im: mul_round_nearest_q64_64(z.im, s),
    }
}

#[inline]
const fn make_leaf_param(d_leaf: Q64_64, inv_2sigma_sq: Q64_64) -> LeafParam {
    let dss = mul_round_nearest_q64_64(d_leaf, inv_2sigma_sq);
    let sqrt_d = sqrt_pos_fused_q64_64(d_leaf);
    let ccs = mul_round_nearest_q64_64(sqrt_d, SIGMA_MIN_OVER_SIGMA_Q64);
    LeafParam { dss, ccs }
}

/// Builds a depth-`depth` `ffLDL` sub-tree from a real self-adjoint FFT diagonal `d` (`len = 2^depth`),
/// storing internal `l10` vectors into `tree_l10` and precomputed leaf `(dss, ccs)` into `leaves`.
fn build_ffldl_subtree(
    d: &[CFixQ64],
    depth: usize,
    top_k: usize,
    node_idx: usize,
    inv_2sigma_sq: Q64_64,
    tree_l10: &mut [CFixQ64],
    leaves: &mut [LeafParam],
    scratch: &mut [CFixQ64],
) {
    if depth == 0 {
        leaves[node_idx] = make_leaf_param(d[0].re, inv_2sigma_sq);
        return;
    }

    let half = 1_usize << (depth - 1);
    let top_half = 1_usize << (top_k - 1);
    let l10_offset = (top_k - depth) * top_half + node_idx * half;

    // Split d into (d_even, d_odd) = (g00, g01) with g11 = g00 (since d is real self-adjoint).
    // Scratch layout at this level: [g00 (half) | g01 (half) | d1 (half) | child_scratch...]
    let (level_buf, child_scratch) = scratch.split_at_mut(3 * half);
    let (g00, rest) = level_buf.split_at_mut(half);
    let (g01, d1) = rest.split_at_mut(half);
    split_poly_step(d, g00, g01, depth);

    for i in 0..half {
        let inv_g00 = recip_pos_fused_q64_64(g00[i].re);
        tree_l10[l10_offset + i] = cplx_scale_real_q64_64(g01[i].conj(), inv_g00);
        let norm_g01 = cplx_sq_norm_q64_64(g01[i]);
        let sub_term = mul_round_nearest_q64_64(norm_g01, inv_g00);
        d1[i] = CFixQ64::new(g00[i].re.sub(sub_term), Q64_64::ZERO);
    }

    build_ffldl_subtree(
        g00,
        depth - 1,
        top_k,
        2 * node_idx,
        inv_2sigma_sq,
        tree_l10,
        leaves,
        child_scratch,
    );
    build_ffldl_subtree(
        d1,
        depth - 1,
        top_k,
        2 * node_idx + 1,
        inv_2sigma_sq,
        tree_l10,
        leaves,
        child_scratch,
    );
}

fn expand_key_generic<const N: usize, const K: usize>(
    f: &[i8; N],
    g: &[i8; N],
    big_f: &[i8; N],
    big_g: &[i8; N],
    inv_2sigma_sq: Q64_64,
    fft_f: &mut [CFixQ64; N],
    fft_g: &mut [CFixQ64; N],
    fft_big_f: &mut [CFixQ64; N],
    fft_big_g: &mut [CFixQ64; N],
    root_l10: &mut [CFixQ64; N],
    left_l10: &mut [CFixQ64],
    right_l10: &mut [CFixQ64],
    left_leaves: &mut [LeafParam; N],
    right_leaves: &mut [LeafParam; N],
    d0_buf: &mut [CFixQ64; N],
    d1_buf: &mut [CFixQ64; N],
    scratch: &mut [CFixQ64],
) {
    for i in 0..N {
        fft_f[i] = CFixQ64::of_ints(f[i] as i64, 0);
        fft_g[i] = CFixQ64::of_ints(g[i] as i64, 0);
        fft_big_f[i] = CFixQ64::of_ints(big_f[i] as i64, 0);
        fft_big_g[i] = CFixQ64::of_ints(big_g[i] as i64, 0);
    }
    fft_forward_generic::<N, K>(fft_f);
    fft_forward_generic::<N, K>(fft_g);
    fft_forward_generic::<N, K>(fft_big_f);
    fft_forward_generic::<N, K>(fft_big_g);

    // Top-level 2x2 Hermitian Gram matrix G = B * B* for B = [[g, -f], [G, -F]]
    // matching ArcheFN.ffldl2x2 and ArcheFN.ntru_gram_2x2_det_eq_norm_sq.
    for i in 0..N {
        let g00_re = cplx_sq_norm_q64_64(fft_g[i]).add(cplx_sq_norm_q64_64(fft_f[i]));
        let g01 = cmul_round_q64_64(fft_g[i], fft_big_g[i].conj())
            .add(cmul_round_q64_64(fft_f[i], fft_big_f[i].conj()));
        let g11_re = cplx_sq_norm_q64_64(fft_big_g[i]).add(cplx_sq_norm_q64_64(fft_big_f[i]));

        let inv_g00 = recip_pos_fused_q64_64(g00_re);
        root_l10[i] = cplx_scale_real_q64_64(g01.conj(), inv_g00);
        let norm_g01 = cplx_sq_norm_q64_64(g01);
        let sub_term = mul_round_nearest_q64_64(norm_g01, inv_g00);
        d0_buf[i] = CFixQ64::new(g00_re, Q64_64::ZERO);
        d1_buf[i] = CFixQ64::new(g11_re.sub(sub_term), Q64_64::ZERO);
    }

    build_ffldl_subtree(
        d0_buf,
        K,
        K,
        0,
        inv_2sigma_sq,
        left_l10,
        left_leaves,
        scratch,
    );
    build_ffldl_subtree(
        d1_buf,
        K,
        K,
        0,
        inv_2sigma_sq,
        right_l10,
        right_leaves,
        scratch,
    );
}

/// Expands an `FN-DSA-512` NTRU secret basis `(f, g, F, G)` into its complete zero-float `Q64.64`
/// `ffLDL` tree using division-free `recip_pos_fused_q64_64` and `sqrt_pos_fused_q64_64`.
pub fn expand_secret_key_512(
    f: &[i8; N512],
    g: &[i8; N512],
    big_f: &[i8; N512],
    big_g: &[i8; N512],
    out: &mut ExpandedKey512,
) {
    let mut d0 = [CFixQ64::ZERO; N512];
    let mut d1 = [CFixQ64::ZERO; N512];
    let mut scratch = [CFixQ64::ZERO; 3 * N512];
    expand_key_generic::<N512, DEPTH512>(
        f,
        g,
        big_f,
        big_g,
        INV_2SIGMA_SQ_512_Q64,
        &mut out.fft_f,
        &mut out.fft_g,
        &mut out.fft_big_f,
        &mut out.fft_big_g,
        &mut out.root_l10,
        &mut out.left_l10,
        &mut out.right_l10,
        &mut out.left_leaves,
        &mut out.right_leaves,
        &mut d0,
        &mut d1,
        &mut scratch,
    );
}

/// Expands an `FN-DSA-1024` NTRU secret basis `(f, g, F, G)` into its complete zero-float `Q64.64`
/// `ffLDL` tree using division-free `recip_pos_fused_q64_64` and `sqrt_pos_fused_q64_64`.
pub fn expand_secret_key_1024(
    f: &[i8; N1024],
    g: &[i8; N1024],
    big_f: &[i8; N1024],
    big_g: &[i8; N1024],
    out: &mut ExpandedKey1024,
) {
    let mut d0 = [CFixQ64::ZERO; N1024];
    let mut d1 = [CFixQ64::ZERO; N1024];
    let mut scratch = [CFixQ64::ZERO; 3 * N1024];
    expand_key_generic::<N1024, DEPTH1024>(
        f,
        g,
        big_f,
        big_g,
        INV_2SIGMA_SQ_1024_Q64,
        &mut out.fft_f,
        &mut out.fft_g,
        &mut out.fft_big_f,
        &mut out.fft_big_g,
        &mut out.root_l10,
        &mut out.left_l10,
        &mut out.right_l10,
        &mut out.left_leaves,
        &mut out.right_leaves,
        &mut d0,
        &mut d1,
        &mut scratch,
    );
}

/// Constant-time zero-float bimodal discrete-Gaussian `SamplerZ(mu, sigma_leaf)` in `Q64.64`:
/// - Zero floating-point operations or hardware divisions;
/// - Zero secret-dependent branches or secret-dependent table indexing within each trial
///   (`base_sampler_rcdt_ct` scans all 18 entries of `FALCON_RCDT_72`; `ber_exp_coin_ct` evaluates
///   all 16 Horner steps and enforces strict `s >= 64 -> 0` bitwise masking);
/// - Uniform per-trial acceptance rate independent of both `mu` and `sigma_leaf` via `Ber(ccs)`.
pub fn sampler_z_q64_64_ct(mu: Q64_64, leaf: LeafParam, prng: &mut Shake256) -> i64 {
    let mu_floor = (mu.0 >> 64) as i64;
    let r_mu = Q64_64(((mu.0 as u128) & 0xFFFF_FFFF_FFFF_FFFF) as i128);

    let ccs_clamped = leaf.ccs.0 & !(leaf.ccs.0 >> 127);
    let ccs_u128 = ccs_clamped as u128;

    loop {
        let u72_lo = prng.next_u64_le();
        let u72_hi = prng.next_u8();
        let b_byte = prng.next_u8();
        let coin_ccs = prng.next_u64_le();
        let coin_ber = prng.next_u64_le();

        let z0_u32 = base_sampler_rcdt_ct(u72_lo, u72_hi);
        let b = (b_byte & 1) as i64;
        let z = b + ((2 * b - 1) * (z0_u32 as i64));

        // Constant-time Ber(ccs): 1 iff coin_ccs < ccs_u128.
        let pass_ccs = (((coin_ccs as u128).wrapping_sub(ccs_u128)) >> 127) as u8 & 1;

        // Bimodal rejection exponent x = (z - r_mu)^2 * dss - z0^2 / (2 * sigma_max^2) >= 0.
        let diff = Q64_64::of_int(z).sub(r_mu);
        let diff_sq = mul_round_nearest_q64_64(diff, diff);
        let term1 = mul_round_nearest_q64_64(diff_sq, leaf.dss);
        let z0_sq = (z0_u32 as i128) * (z0_u32 as i128);
        let term2_raw = z0_sq * INV_2SIGMA_MAX_SQ_Q64.0;
        let x_raw = term1.0 - term2_raw;
        let x_pos = x_raw & !(x_raw >> 127);

        // Branch-free decomposition x_pos = s * LN2_Q64 + r_exp with 0 <= r_exp < LN2_Q64.
        let s_est = mul_floor_q64_64(Q64_64(x_pos), INV_LN2_Q64).0 >> 64;
        let rem0 = x_pos - s_est * LN2_Q64.0;
        let neg_mask = rem0 >> 127;
        let s_1 = s_est + neg_mask;
        let rem1 = rem0 + (LN2_Q64.0 & neg_mask);
        let ge_mask = !((rem1 - LN2_Q64.0) >> 127);
        let s_2 = s_1 - ge_mask;
        let r_exp = Q64_64(rem1 - (LN2_Q64.0 & ge_mask));

        // Exact bimodal folded-RCDT weight compensation: +1 shift iff z0 != 0.
        let z0_nz = (((z0_u32 as u64).wrapping_neg()) >> 63) as u32;
        let s_total = (s_2 as u32).saturating_add(z0_nz);

        let pass_ber = ber_exp_coin_ct(s_total, r_exp, coin_ber);
        if (pass_ccs & pass_ber) == 1 {
            return mu_floor + z;
        }
    }
}

fn ff_sample_subtree(
    t: &[CFixQ64],
    z_out: &mut [CFixQ64],
    depth: usize,
    top_k: usize,
    node_idx: usize,
    tree_l10: &[CFixQ64],
    leaves: &[LeafParam],
    prng: &mut Shake256,
    scratch: &mut [CFixQ64],
) {
    if depth == 0 {
        let z_int = sampler_z_q64_64_ct(t[0].re, leaves[node_idx], prng);
        z_out[0] = CFixQ64::of_ints(z_int, 0);
        return;
    }

    let half = 1_usize << (depth - 1);
    let top_half = 1_usize << (top_k - 1);
    let l10_offset = (top_k - depth) * top_half + node_idx * half;

    // Scratch layout at this level: [t0 (half) | t1 (half) | z0 (half) | z1 (half) | child...]
    let (level_buf, child_scratch) = scratch.split_at_mut(4 * half);
    let (t0, r1) = level_buf.split_at_mut(half);
    let (t1, r2) = r1.split_at_mut(half);
    let (z0, z1) = r2.split_at_mut(half);

    split_poly_step(t, t0, t1, depth);

    // 1. Sample z1 from right sub-tree around t1.
    ff_sample_subtree(
        t1,
        z1,
        depth - 1,
        top_k,
        2 * node_idx + 1,
        tree_l10,
        leaves,
        prng,
        child_scratch,
    );

    // 2. Update t0' = t0 + (t1 - z1) * l10.
    for i in 0..half {
        let diff = t1[i].sub(z1[i]);
        let corr = cmul_round_q64_64(diff, tree_l10[l10_offset + i]);
        t0[i] = t0[i].add(corr);
    }

    // 3. Sample z0 from left sub-tree around t0'.
    ff_sample_subtree(
        t0,
        z0,
        depth - 1,
        top_k,
        2 * node_idx,
        tree_l10,
        leaves,
        prng,
        child_scratch,
    );

    // 4. Merge (z0, z1) back to degree-2^depth FFT representation.
    merge_poly_step(z0, z1, z_out, depth);
}

#[inline]
const fn round_q64_to_i64(x: Q64_64) -> i64 {
    ((x.0 + (1_i128 << 63)) >> 64) as i64
}

/// Computes `t = (t0, t1) = (-(c / q) * F, +(c / q) * f)` via safe `1/q`-first scaling in BOTH
/// 128-bit `Q64.64` and 96-bit `Q32.64`, returning `true` iff every intermediate satisfies
/// `in_signed_bits_96` and `Q32.64` produces bit-identical raw `t0, t1` to `Q64.64`
/// (`ArcheFN.q32_64_scale_invq_first_no_overflow_and_kat_equiv`).
fn compute_target_1_over_q_first_generic<const N: usize, const K: usize>(
    c: &[u16; N],
    fft_f: &[CFixQ64; N],
    fft_big_f: &[CFixQ64; N],
    t0_out: &mut [CFixQ64; N],
    t1_out: &mut [CFixQ64; N],
) -> bool {
    let mut c_scaled64 = [CFixQ64::ZERO; N];
    let mut all_q32_64_parity = true;
    for i in 0..N {
        let ci = Q64_64::of_int(c[i] as i64);
        let s64 = mul_round_nearest_q64_64(ci, INVQ_WIDE_64);
        let s32_64 = mul_q32_64(ci, INVQ_WIDE_64);
        if !in_signed_bits_96(s64) || s32_64.0 != s64.0 {
            all_q32_64_parity = false;
        }
        c_scaled64[i] = CFixQ64::new(s64, Q64_64::ZERO);
    }
    fft_forward_generic::<N, K>(&mut c_scaled64);

    for i in 0..N {
        let cq = c_scaled64[i];
        let bf = fft_big_f[i];
        let sf = fft_f[i];

        if !in_signed_bits_96(cq.re)
            || !in_signed_bits_96(cq.im)
            || !in_signed_bits_96(bf.re)
            || !in_signed_bits_96(bf.im)
            || !in_signed_bits_96(sf.re)
            || !in_signed_bits_96(sf.im)
        {
            all_q32_64_parity = false;
        }

        // Q64.64 target
        let prod_big_f = cmul_round_q64_64(cq, bf);
        let prod_f = cmul_round_q64_64(cq, sf);
        t0_out[i] = prod_big_f.neg();
        t1_out[i] = prod_f;

        // 96-bit Q32.64 target bit-exact differential check
        let rr_bf_q32 = mul_q32_64(cq.re, bf.re);
        let ii_bf_q32 = mul_q32_64(cq.im, bf.im);
        let ri_bf_q32 = mul_q32_64(cq.re, bf.im);
        let ir_bf_q32 = mul_q32_64(cq.im, bf.re);
        let re_t0_32 = Q64_64(crate::dyadic::wrap_signed_96(ii_bf_q32.0 - rr_bf_q32.0));
        let im_t0_32 = Q64_64(crate::dyadic::wrap_signed_96(-(ri_bf_q32.0 + ir_bf_q32.0)));

        let rr_sf_q32 = mul_q32_64(cq.re, sf.re);
        let ii_sf_q32 = mul_q32_64(cq.im, sf.im);
        let ri_sf_q32 = mul_q32_64(cq.re, sf.im);
        let ir_sf_q32 = mul_q32_64(cq.im, sf.re);
        let re_t1_32 = Q64_64(crate::dyadic::wrap_signed_96(rr_sf_q32.0 - ii_sf_q32.0));
        let im_t1_32 = Q64_64(crate::dyadic::wrap_signed_96(ri_sf_q32.0 + ir_sf_q32.0));

        if re_t0_32.0 != t0_out[i].re.0
            || im_t0_32.0 != t0_out[i].im.0
            || re_t1_32.0 != t1_out[i].re.0
            || im_t1_32.0 != t1_out[i].im.0
        {
            all_q32_64_parity = false;
        }
    }
    all_q32_64_parity
}

/// Checks bit-exact `Q32.64 == Q64.64` `1/q`-first target equivalence on an `FN-DSA-512` key/point.
pub fn verify_q32_64_target_parity_512(sk: &ExpandedKey512, c: &[u16; N512]) -> bool {
    let mut t0 = [CFixQ64::ZERO; N512];
    let mut t1 = [CFixQ64::ZERO; N512];
    compute_target_1_over_q_first_generic::<N512, DEPTH512>(
        c,
        &sk.fft_f,
        &sk.fft_big_f,
        &mut t0,
        &mut t1,
    )
}

/// Checks bit-exact `Q32.64 == Q64.64` `1/q`-first target equivalence on an `FN-DSA-1024` key/point.
pub fn verify_q32_64_target_parity_1024(sk: &ExpandedKey1024, c: &[u16; N1024]) -> bool {
    let mut t0 = [CFixQ64::ZERO; N1024];
    let mut t1 = [CFixQ64::ZERO; N1024];
    compute_target_1_over_q_first_generic::<N1024, DEPTH1024>(
        c,
        &sk.fft_f,
        &sk.fft_big_f,
        &mut t0,
        &mut t1,
    )
}

fn derive_deterministic_nonce(param_tag: u8, seed: &[u8], msg: &[u8], nonce: &mut [u8; NONCE_LEN]) {
    let mut xof = Shake256::new();
    xof.absorb(b"ArcheFN-v1.0.0-Nonce");
    xof.absorb(&[param_tag]);
    xof.absorb(&(seed.len() as u64).to_le_bytes());
    xof.absorb(seed);
    xof.absorb(&(msg.len() as u64).to_le_bytes());
    xof.absorb(msg);
    xof.squeeze(nonce);
}

fn init_sampling_prng(param_tag: u8, nonce: &[u8; NONCE_LEN], seed: &[u8], msg: &[u8]) -> Shake256 {
    let mut prng = Shake256::new();
    prng.absorb(b"ArcheFN-v1.0.0-Sample");
    prng.absorb(&[param_tag]);
    prng.absorb(nonce);
    prng.absorb(&(seed.len() as u64).to_le_bytes());
    prng.absorb(seed);
    prng.absorb(&(msg.len() as u64).to_le_bytes());
    prng.absorb(msg);
    prng.finalize();
    prng
}

/// Deterministic zero-float `FN-DSA-512` signing (`666`-byte output signature).
/// Returns `Ok(attempts)` with the number of GPV sampling attempts taken (`>= 1`).
pub fn sign_fndsa_512_deterministic(
    sk: &ExpandedKey512,
    seed: &[u8],
    msg: &[u8],
    out_sig: &mut [u8; SIG_LEN_512],
) -> Result<u32, SignError> {
    let mut nonce = [0_u8; NONCE_LEN];
    derive_deterministic_nonce(0x09, seed, msg, &mut nonce);

    let mut c = [0_u16; N512];
    hash_to_point_512(&nonce, msg, &mut c);

    let mut t0 = [CFixQ64::ZERO; N512];
    let mut t1 = [CFixQ64::ZERO; N512];
    compute_target_1_over_q_first_generic::<N512, DEPTH512>(
        &c,
        &sk.fft_f,
        &sk.fft_big_f,
        &mut t0,
        &mut t1,
    );

    let mut prng = init_sampling_prng(0x09, &nonce, seed, msg);
    let mut z0_fft = [CFixQ64::ZERO; N512];
    let mut z1_fft = [CFixQ64::ZERO; N512];
    let mut t0_prime = [CFixQ64::ZERO; N512];
    let mut scratch = [CFixQ64::ZERO; 4 * N512];

    for attempt in 1..=MAX_SIGN_ATTEMPTS {
        ff_sample_subtree(
            &t1,
            &mut z1_fft,
            DEPTH512,
            DEPTH512,
            0,
            &sk.right_l10,
            &sk.right_leaves,
            &mut prng,
            &mut scratch,
        );

        for i in 0..N512 {
            let diff = t1[i].sub(z1_fft[i]);
            t0_prime[i] = t0[i].add(cmul_round_q64_64(diff, sk.root_l10[i]));
        }

        ff_sample_subtree(
            &t0_prime,
            &mut z0_fft,
            DEPTH512,
            DEPTH512,
            0,
            &sk.left_l10,
            &sk.left_leaves,
            &mut prng,
            &mut scratch,
        );

        // Compute u1 = z0 * g + z1 * G and u2 = z0 * f + z1 * F in FFT domain, then invert.
        let mut u1_fft = [CFixQ64::ZERO; N512];
        let mut u2_fft = [CFixQ64::ZERO; N512];
        for i in 0..N512 {
            u1_fft[i] = cmul_round_q64_64(z0_fft[i], sk.fft_g[i])
                .add(cmul_round_q64_64(z1_fft[i], sk.fft_big_g[i]));
            u2_fft[i] = cmul_round_q64_64(z0_fft[i], sk.fft_f[i])
                .add(cmul_round_q64_64(z1_fft[i], sk.fft_big_f[i]));
        }
        fft_inverse_q64_64_512(&mut u1_fft);
        fft_inverse_q64_64_512(&mut u2_fft);

        let mut s1 = [0_i16; N512];
        let mut s2 = [0_i16; N512];
        let mut fits_i16 = true;
        for i in 0..N512 {
            let v1 = (c[i] as i64) - round_q64_to_i64(u1_fft[i].re);
            let v2 = round_q64_to_i64(u2_fft[i].re);
            if v1 < (i16::MIN as i64)
                || v1 > (i16::MAX as i64)
                || v2 < (i16::MIN as i64)
                || v2 > (i16::MAX as i64)
            {
                fits_i16 = false;
            } else {
                s1[i] = v1 as i16;
                s2[i] = v2 as i16;
            }
        }
        if !fits_i16 || !check_fips206_sig_norm(&s1, &s2, false) {
            continue;
        }
        match encode_signature_512(&nonce, &s2, out_sig) {
            Ok(()) => return Ok(attempt),
            Err(CodecError::BufferOverflow) => continue,
            Err(e) => return Err(SignError::Codec(e)),
        }
    }
    Err(SignError::RejectionBudgetExhausted)
}

/// Deterministic zero-float `FN-DSA-1024` signing (`1,280`-byte output signature).
/// Returns `Ok(attempts)` with the number of GPV sampling attempts taken (`>= 1`).
pub fn sign_fndsa_1024_deterministic(
    sk: &ExpandedKey1024,
    seed: &[u8],
    msg: &[u8],
    out_sig: &mut [u8; SIG_LEN_1024],
) -> Result<u32, SignError> {
    let mut nonce = [0_u8; NONCE_LEN];
    derive_deterministic_nonce(0x0A, seed, msg, &mut nonce);

    let mut c = [0_u16; N1024];
    hash_to_point_1024(&nonce, msg, &mut c);

    let mut t0 = [CFixQ64::ZERO; N1024];
    let mut t1 = [CFixQ64::ZERO; N1024];
    compute_target_1_over_q_first_generic::<N1024, DEPTH1024>(
        &c,
        &sk.fft_f,
        &sk.fft_big_f,
        &mut t0,
        &mut t1,
    );

    let mut prng = init_sampling_prng(0x0A, &nonce, seed, msg);
    let mut z0_fft = [CFixQ64::ZERO; N1024];
    let mut z1_fft = [CFixQ64::ZERO; N1024];
    let mut t0_prime = [CFixQ64::ZERO; N1024];
    let mut scratch = [CFixQ64::ZERO; 4 * N1024];

    for attempt in 1..=MAX_SIGN_ATTEMPTS {
        ff_sample_subtree(
            &t1,
            &mut z1_fft,
            DEPTH1024,
            DEPTH1024,
            0,
            &sk.right_l10,
            &sk.right_leaves,
            &mut prng,
            &mut scratch,
        );

        for i in 0..N1024 {
            let diff = t1[i].sub(z1_fft[i]);
            t0_prime[i] = t0[i].add(cmul_round_q64_64(diff, sk.root_l10[i]));
        }

        ff_sample_subtree(
            &t0_prime,
            &mut z0_fft,
            DEPTH1024,
            DEPTH1024,
            0,
            &sk.left_l10,
            &sk.left_leaves,
            &mut prng,
            &mut scratch,
        );

        let mut u1_fft = [CFixQ64::ZERO; N1024];
        let mut u2_fft = [CFixQ64::ZERO; N1024];
        for i in 0..N1024 {
            u1_fft[i] = cmul_round_q64_64(z0_fft[i], sk.fft_g[i])
                .add(cmul_round_q64_64(z1_fft[i], sk.fft_big_g[i]));
            u2_fft[i] = cmul_round_q64_64(z0_fft[i], sk.fft_f[i])
                .add(cmul_round_q64_64(z1_fft[i], sk.fft_big_f[i]));
        }
        fft_inverse_q64_64_1024(&mut u1_fft);
        fft_inverse_q64_64_1024(&mut u2_fft);

        let mut s1 = [0_i16; N1024];
        let mut s2 = [0_i16; N1024];
        let mut fits_i16 = true;
        for i in 0..N1024 {
            let v1 = (c[i] as i64) - round_q64_to_i64(u1_fft[i].re);
            let v2 = round_q64_to_i64(u2_fft[i].re);
            if v1 < (i16::MIN as i64)
                || v1 > (i16::MAX as i64)
                || v2 < (i16::MIN as i64)
                || v2 > (i16::MAX as i64)
            {
                fits_i16 = false;
            } else {
                s1[i] = v1 as i16;
                s2[i] = v2 as i16;
            }
        }
        if !fits_i16 || !check_fips206_sig_norm(&s1, &s2, true) {
            continue;
        }
        match encode_signature_1024(&nonce, &s2, out_sig) {
            Ok(()) => return Ok(attempt),
            Err(CodecError::BufferOverflow) => continue,
            Err(e) => return Err(SignError::Codec(e)),
        }
    }
    Err(SignError::RejectionBudgetExhausted)
}

#[inline]
const fn center_diff_mod_q(c_i: u16, s2h_i: u16) -> i16 {
    let q = Q_MOD as i32;
    let raw = ((c_i as i32) - (s2h_i as i32)).rem_euclid(q);
    if raw > (q / 2) {
        (raw - q) as i16
    } else {
        raw as i16
    }
}

/// Pure-integer NIST FIPS 206 `FN-DSA-512` signature verification on decoded public key `h`
/// (`512` coefficients in `[0, 12289)`) and `666`-byte compressed signature `sig`.
pub fn verify_fndsa_512_h(h: &[u16; N512], msg: &[u8], sig: &[u8]) -> bool {
    for &hi in h {
        if hi >= (Q_MOD as u16) {
            return false;
        }
    }
    let mut nonce = [0_u8; NONCE_LEN];
    let mut s2 = [0_i16; N512];
    if decode_signature_512(sig, &mut nonce, &mut s2).is_err() {
        return false;
    }

    let mut c = [0_u16; N512];
    hash_to_point_512(&nonce, msg, &mut c);

    let mut s2h = [0_u16; N512];
    poly_mul_i16_u16_mod_q_512(&s2, h, &mut s2h);

    let mut s1 = [0_i16; N512];
    for i in 0..N512 {
        s1[i] = center_diff_mod_q(c[i], s2h[i]);
    }
    check_fips206_sig_norm(&s1, &s2, false)
}

/// Pure-integer NIST FIPS 206 `FN-DSA-512` signature verification on `897`-byte encoded `pk`
/// and `666`-byte encoded `sig`.
pub fn verify_fndsa_512(pk: &[u8], msg: &[u8], sig: &[u8]) -> bool {
    let mut h = [0_u16; N512];
    if decode_public_key_512(pk, &mut h).is_err() {
        return false;
    }
    verify_fndsa_512_h(&h, msg, sig)
}

/// Pure-integer NIST FIPS 206 `FN-DSA-1024` signature verification on decoded public key `h`
/// (`1024` coefficients in `[0, 12289)`) and `1,280`-byte compressed signature `sig`.
pub fn verify_fndsa_1024_h(h: &[u16; N1024], msg: &[u8], sig: &[u8]) -> bool {
    for &hi in h {
        if hi >= (Q_MOD as u16) {
            return false;
        }
    }
    let mut nonce = [0_u8; NONCE_LEN];
    let mut s2 = [0_i16; N1024];
    if decode_signature_1024(sig, &mut nonce, &mut s2).is_err() {
        return false;
    }

    let mut c = [0_u16; N1024];
    hash_to_point_1024(&nonce, msg, &mut c);

    let mut s2h = [0_u16; N1024];
    poly_mul_i16_u16_mod_q_1024(&s2, h, &mut s2h);

    let mut s1 = [0_i16; N1024];
    for i in 0..N1024 {
        s1[i] = center_diff_mod_q(c[i], s2h[i]);
    }
    check_fips206_sig_norm(&s1, &s2, true)
}

/// Pure-integer NIST FIPS 206 `FN-DSA-1024` signature verification on `1,793`-byte encoded `pk`
/// and `1,280`-byte encoded `sig`.
pub fn verify_fndsa_1024(pk: &[u8], msg: &[u8], sig: &[u8]) -> bool {
    let mut h = [0_u16; N1024];
    if decode_public_key_1024(pk, &mut h).is_err() {
        return false;
    }
    verify_fndsa_1024_h(&h, msg, sig)
}
