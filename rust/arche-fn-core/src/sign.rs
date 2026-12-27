// Copyright (c) 2026 Stella Tingjin Dong.
// Dual-licensed under Apache-2.0 OR MIT.

//! End-to-end `#![no_std]`, zero-float, constant-time NIST FIPS 206 (`FN-DSA-512` and
//! `FN-DSA-1024`) secret-key `ffLDL` expansion, Option A compact-twiddle negacyclic FFT,
//! bimodal `SamplerZ`, unified `3n`-workspace `ffSampling`, Mode C1 `CompactExpandedKey`
//! (`Q32.64` + `Q2.62 (i64)` + `Q0.64 (u64)`), Mode S1 Cortex-M4 streaming `sign_dyn`,
//! dual-profile (`FalconRound3` / `DraftFips206`) deterministic signing, and decoupled
//! `[-2047, 2047]` signature verification.

use core::hint::black_box;

use crate::codec::{
    decode_public_key_1024, decode_public_key_512, decode_signature_1024, decode_signature_512,
    encode_sig_generic, encoded_sig_fits_ct, CodecError, NONCE_LEN, SIG_HEADER_1024,
    SIG_HEADER_512, SIG_LEN_1024, SIG_LEN_512,
};
use crate::zeroize_ct::{
    zeroize_slice_cfixq2_62, zeroize_slice_cfixq32_64, zeroize_slice_cfixq64,
    zeroize_slice_compact_leaf, zeroize_slice_i16, zeroize_slice_leaf_param, ZeroizeArrayCFixQ64,
    ZeroizeArrayI16, ZeroizeArrayU16, ZeroizeArrayU8,
};
use crate::dyadic::{
    cmul_round_q64_64, in_signed_bits_96, mul_floor_q64_64, mul_q32_64, mul_round_nearest_q64_64,
    CFixQ2_62, CFixQ32_64, CFixQ64, Q64_64,
};
use crate::fft::{
    merge_step_compact_q0_64, merge_step_level1_q64_64, natural_compact_twiddle,
    split_step_compact_q0_64, split_step_level1_q64_64,
};
use crate::ldl::{recip_pos_fused_q64_64, sqrt_pos_fused_q64_64, INVQ_WIDE_64};
use crate::ntt::{poly_mul_i16_u16_mod_q_1024, poly_mul_i16_u16_mod_q_512, Q_MOD};
use crate::sampler::{
    base_sampler_rcdt_ct, ber_exp_coin_ct, check_fips206_sig_norm, check_fips206_verify_norm,
    clamp_exp_shift_u32,
};
use crate::sha3::{
    compute_hpk_shake256, compute_mu_shake256, hash_to_point_1024_with_context,
    hash_to_point_512_with_context, hash_to_point_from_mu, Shake256, SigningProfile, HPK_LEN,
    MAX_CONTEXT_LEN, MU_LEN,
};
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

/// Certified lower `Q64.64` bound on `dss = 1 / (2 * sigma_i^2)` (`sigma_i <= 1.8205`),
/// matching `ArcheFN.leafDssMinQ64`.
pub const LEAF_DSS_MIN_Q64: i128 = 2_782_968_946_270_635_008;

/// Certified upper `Q64.64` bound on `dss = 1 / (2 * sigma_i^2)` (`sigma_i >= 1.2778`),
/// matching `ArcheFN.leafDssMaxQ64`.
pub const LEAF_DSS_MAX_Q64: i128 = 5_648_900_943_781_308_800;

/// Certified lower `Q64.64` bound on `ccs` (`sigma_i <= 1.8205`) for `FN-DSA-512`,
/// matching `ArcheFN.leafCcsMin512Q64`.
pub const LEAF_CCS_MIN_512_Q64: i128 = 12_948_020_420_604_925_696;

/// Certified upper `Q64.64` bound on `ccs` (`sigma_i >= 1.2778`) for `FN-DSA-512`,
/// matching `ArcheFN.leafCcsMax512Q64`.
pub const LEAF_CCS_MAX_512_Q64: i128 = 18_447_230_533_506_429_824;

/// Certified lower `Q64.64` bound on `ccs` (`sigma_i <= 1.8205`) for `FN-DSA-1024`,
/// matching `ArcheFN.leafCcsMin1024Q64`.
pub const LEAF_CCS_MIN_1024_Q64: i128 = 13_155_201_902_541_780_736;

/// Certified upper `Q64.64` bound on `ccs` (`sigma_i >= 1.2778`) for `FN-DSA-1024`,
/// matching `ArcheFN.leafCcsMax1024Q64`.
pub const LEAF_CCS_MAX_1024_Q64: i128 = 18_742_404_964_454_969_344;

/// Lossless non-saturated `Q0.64` (`u64`) upper bound (`u64::MAX - 1`), reserving `u64::MAX`
/// strictly as an out-of-range saturation sentinel so Mode C1 never accepts clamped leaves.
pub const LEAF_CCS_MAX_COMPACT_Q0_64: i128 = (u64::MAX - 1) as i128;

/// Internal `l10` tree length `9 * 256 = 2,304` for `FN-DSA-512`.
pub const TREE_L10_LEN_512: usize = DEPTH512 * (N512 / 2);
/// Internal `l10` tree length `10 * 512 = 5,120` for `FN-DSA-1024`.
pub const TREE_L10_LEN_1024: usize = DEPTH1024 * (N1024 / 2);
const MAX_SIGN_ATTEMPTS: u32 = 128;

/// Precomputed `Q64.64` leaf parameters `(dss, ccs)` for constant-time `SamplerZ`.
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

/// Lossless `Q0.64 (u64)` compact leaf parameters (`16 B/leaf`) for Mode C1 `CompactExpandedKey`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
#[repr(C)]
pub struct CompactLeafQ0_64 {
    pub dss_u64: u64,
    pub ccs_u64: u64,
}

/// Branchless constant-time saturation clamp of a signed 128-bit `Q64.64` scalar to `[0, u64::MAX]`.
#[inline]
const fn clamp_q0_64_u64_ct(x: i128) -> u64 {
    let nonneg = x & !(x >> 127);
    let hi = (nonneg as u128) >> 64;
    let ovf_bit = ((hi | hi.wrapping_neg()) >> 127) as u64;
    let ovf_mask = 0_u64.wrapping_sub(ovf_bit);
    (nonneg as u64) | ovf_mask
}

impl CompactLeafQ0_64 {
    pub const ZERO: Self = Self {
        dss_u64: 0,
        ccs_u64: 0,
    };

    /// Branchless constant-time saturation clamp to `[0, u64::MAX]` (`Q0.64`),
    /// bit-identical for all in-range `0 <= raw < 2^64` and eliminating silent `as u64` wraparound.
    #[inline]
    pub const fn from_leaf_param(lp: LeafParam) -> Self {
        Self {
            dss_u64: clamp_q0_64_u64_ct(lp.dss.0),
            ccs_u64: clamp_q0_64_u64_ct(lp.ccs.0),
        }
    }

    /// Validated lossless `Q64.64 -> Q0.64` leaf compaction: enforces the two-sided certified
    /// `[1.2778, 1.8205]` `Q64.64` band BEFORE compacting (`Err(SignError::DegenerateLeafParam)`
    /// on out-of-band leaves, matching Fast Mode) and rejects the `[u64::MAX, LEAF_CCS_MAX]`
    /// `Q0.64` representation tail with `Err(SignError::CompactNodeOutOfRange)` (`0`-ULP roundtrip).
    #[inline]
    pub const fn try_from_leaf_param(is_1024: bool, lp: LeafParam) -> Result<Self, SignError> {
        if !leaf_in_certified_band_ct(is_1024, lp) {
            return Err(SignError::DegenerateLeafParam);
        }
        if lp.dss.0 > LEAF_CCS_MAX_COMPACT_Q0_64 || lp.ccs.0 > LEAF_CCS_MAX_COMPACT_Q0_64 {
            return Err(SignError::CompactNodeOutOfRange);
        }
        Ok(Self::from_leaf_param(lp))
    }

    #[inline]
    pub const fn to_leaf_param(self) -> LeafParam {
        LeafParam {
            dss: Q64_64(self.dss_u64 as i128),
            ccs: Q64_64(self.ccs_u64 as i128),
        }
    }
}

/// Fast-mode `#![no_std]` expanded `Q64.64` NTRU signing key and `ffLDL` tree for `FN-DSA-512`
/// (`262,144 B = 256.0 KiB`).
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

impl Drop for ExpandedKey512 {
    fn drop(&mut self) {
        zeroize_slice_cfixq64(&mut self.fft_f);
        zeroize_slice_cfixq64(&mut self.fft_g);
        zeroize_slice_cfixq64(&mut self.fft_big_f);
        zeroize_slice_cfixq64(&mut self.fft_big_g);
        zeroize_slice_cfixq64(&mut self.root_l10);
        zeroize_slice_cfixq64(&mut self.left_l10);
        zeroize_slice_cfixq64(&mut self.right_l10);
        zeroize_slice_leaf_param(&mut self.left_leaves);
        zeroize_slice_leaf_param(&mut self.right_leaves);
    }
}

/// Fast-mode `#![no_std]` expanded `Q64.64` NTRU signing key and `ffLDL` tree for `FN-DSA-1024`
/// (`557,056 B = 544.0 KiB`).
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

impl Drop for ExpandedKey1024 {
    fn drop(&mut self) {
        zeroize_slice_cfixq64(&mut self.fft_f);
        zeroize_slice_cfixq64(&mut self.fft_g);
        zeroize_slice_cfixq64(&mut self.fft_big_f);
        zeroize_slice_cfixq64(&mut self.fft_big_g);
        zeroize_slice_cfixq64(&mut self.root_l10);
        zeroize_slice_cfixq64(&mut self.left_l10);
        zeroize_slice_cfixq64(&mut self.right_l10);
        zeroize_slice_leaf_param(&mut self.left_leaves);
        zeroize_slice_leaf_param(&mut self.right_leaves);
    }
}

/// Mode C1 domain-typed compact expanded key for `FN-DSA-512` (`151,552 B = 148.0 KiB`):
/// - `fft_f, fft_g, fft_big_f, fft_big_g, root_l10`: 96-bit `Q32.64` (`24 B/complex`, 0-ULP);
/// - `left_l10, right_l10` (`|l10| < 1`): 64-bit `Q2.62 (i64)` (`16 B/complex`);
/// - `left_leaves, right_leaves` (`0 < dss, ccs < 1`): 64-bit `Q0.64 (u64)` (`16 B/leaf`, 0-ULP).
/// Certified non-overflowing and `< 256 KiB` total RAM (`151,552 + 52,224 = 203,776 B`) in
/// `ArcheFN.compact_mode_c1_sram_and_q32_64_safe`.
#[derive(Clone, Debug)]
#[repr(C)]
pub struct CompactExpandedKey512 {
    pub fft_f: [CFixQ32_64; N512],
    pub fft_g: [CFixQ32_64; N512],
    pub fft_big_f: [CFixQ32_64; N512],
    pub fft_big_g: [CFixQ32_64; N512],
    pub root_l10: [CFixQ32_64; N512],
    pub left_l10: [CFixQ2_62; TREE_L10_LEN_512],
    pub right_l10: [CFixQ2_62; TREE_L10_LEN_512],
    pub left_leaves: [CompactLeafQ0_64; N512],
    pub right_leaves: [CompactLeafQ0_64; N512],
}

#[inline(always)]
const fn cfixq64_in_q32_64(z: CFixQ64) -> bool {
    in_signed_bits_96(z.re) && in_signed_bits_96(z.im)
}

#[allow(clippy::too_many_arguments)]
#[inline(always)]
fn try_pack_compact_expanded_generic<const N: usize, const L10_LEN: usize>(
    src_fft_f: &[CFixQ64; N],
    src_fft_g: &[CFixQ64; N],
    src_fft_big_f: &[CFixQ64; N],
    src_fft_big_g: &[CFixQ64; N],
    src_root_l10: &[CFixQ64; N],
    src_left_l10: &[CFixQ64; L10_LEN],
    src_right_l10: &[CFixQ64; L10_LEN],
    src_left_leaves: &[LeafParam; N],
    src_right_leaves: &[LeafParam; N],
    dst_fft_f: &mut [CFixQ32_64; N],
    dst_fft_g: &mut [CFixQ32_64; N],
    dst_fft_big_f: &mut [CFixQ32_64; N],
    dst_fft_big_g: &mut [CFixQ32_64; N],
    dst_root_l10: &mut [CFixQ32_64; N],
    dst_left_l10: &mut [CFixQ2_62; L10_LEN],
    dst_right_l10: &mut [CFixQ2_62; L10_LEN],
    dst_left_leaves: &mut [CompactLeafQ0_64; N],
    dst_right_leaves: &mut [CompactLeafQ0_64; N],
) -> Result<(), SignError> {
    for i in 0..L10_LEN {
        let Some(l) = CFixQ2_62::try_from_cfixq64_round(src_left_l10[i]) else {
            return Err(SignError::CompactNodeOutOfRange);
        };
        let Some(r) = CFixQ2_62::try_from_cfixq64_round(src_right_l10[i]) else {
            return Err(SignError::CompactNodeOutOfRange);
        };
        dst_left_l10[i] = l;
        dst_right_l10[i] = r;
    }
    for i in 0..N {
        if !cfixq64_in_q32_64(src_fft_f[i])
            || !cfixq64_in_q32_64(src_fft_g[i])
            || !cfixq64_in_q32_64(src_fft_big_f[i])
            || !cfixq64_in_q32_64(src_fft_big_g[i])
            || !cfixq64_in_q32_64(src_root_l10[i])
        {
            return Err(SignError::CompactNodeOutOfRange);
        }
    }
    validate_leaves_q64_ct(src_left_leaves)?;
    validate_leaves_q64_ct(src_right_leaves)?;
    let is_1024 = N >= N1024;
    for i in 0..N {
        CompactLeafQ0_64::try_from_leaf_param(is_1024, src_left_leaves[i])?;
        CompactLeafQ0_64::try_from_leaf_param(is_1024, src_right_leaves[i])?;
    }
    for i in 0..N {
        dst_fft_f[i] = CFixQ32_64::from_cfixq64(src_fft_f[i]);
        dst_fft_g[i] = CFixQ32_64::from_cfixq64(src_fft_g[i]);
        dst_fft_big_f[i] = CFixQ32_64::from_cfixq64(src_fft_big_f[i]);
        dst_fft_big_g[i] = CFixQ32_64::from_cfixq64(src_fft_big_g[i]);
        dst_root_l10[i] = CFixQ32_64::from_cfixq64(src_root_l10[i]);
        dst_left_leaves[i] = CompactLeafQ0_64::from_leaf_param(src_left_leaves[i]);
        dst_right_leaves[i] = CompactLeafQ0_64::from_leaf_param(src_right_leaves[i]);
    }
    Ok(())
}

impl CompactExpandedKey512 {
    pub const fn zeroed() -> Self {
        Self {
            fft_f: [CFixQ32_64::ZERO; N512],
            fft_g: [CFixQ32_64::ZERO; N512],
            fft_big_f: [CFixQ32_64::ZERO; N512],
            fft_big_g: [CFixQ32_64::ZERO; N512],
            root_l10: [CFixQ32_64::ZERO; N512],
            left_l10: [CFixQ2_62::ZERO; TREE_L10_LEN_512],
            right_l10: [CFixQ2_62::ZERO; TREE_L10_LEN_512],
            left_leaves: [CompactLeafQ0_64::ZERO; N512],
            right_leaves: [CompactLeafQ0_64::ZERO; N512],
        }
    }

    /// Zeroizes all secret key material in place.
    pub fn zeroize_in_place(&mut self) {
        zeroize_slice_cfixq32_64(&mut self.fft_f);
        zeroize_slice_cfixq32_64(&mut self.fft_g);
        zeroize_slice_cfixq32_64(&mut self.fft_big_f);
        zeroize_slice_cfixq32_64(&mut self.fft_big_g);
        zeroize_slice_cfixq32_64(&mut self.root_l10);
        zeroize_slice_cfixq2_62(&mut self.left_l10);
        zeroize_slice_cfixq2_62(&mut self.right_l10);
        zeroize_slice_compact_leaf(&mut self.left_leaves);
        zeroize_slice_compact_leaf(&mut self.right_leaves);
    }

    /// Checked conversion from `ExpandedKey512` to Mode C1 `CompactExpandedKey512`, rejecting
    /// any internal `ffLDL` `l10` node outside `Q2.62` (`[-2, 2)`) or `fft_*`/`root_l10` node
    /// outside signed 96-bit `Q32.64` with `SignError::CompactNodeOutOfRange`, rejecting any
    /// out-of-band leaf with `SignError::DegenerateLeafParam`, and scrubbing `dst` on failure.
    pub fn try_from_expanded(src: &ExpandedKey512, dst: &mut Self) -> Result<(), SignError> {
        let res = try_pack_compact_expanded_generic(
            &src.fft_f,
            &src.fft_g,
            &src.fft_big_f,
            &src.fft_big_g,
            &src.root_l10,
            &src.left_l10,
            &src.right_l10,
            &src.left_leaves,
            &src.right_leaves,
            &mut dst.fft_f,
            &mut dst.fft_g,
            &mut dst.fft_big_f,
            &mut dst.fft_big_g,
            &mut dst.root_l10,
            &mut dst.left_l10,
            &mut dst.right_l10,
            &mut dst.left_leaves,
            &mut dst.right_leaves,
        );
        if res.is_err() {
            dst.zeroize_in_place();
        }
        res
    }

    /// Panic-free conversion from `ExpandedKey512` to Mode C1 `CompactExpandedKey512`.
    pub fn from_expanded(src: &ExpandedKey512, dst: &mut Self) -> Result<(), SignError> {
        Self::try_from_expanded(src, dst)
    }
}

impl Drop for CompactExpandedKey512 {
    fn drop(&mut self) {
        self.zeroize_in_place();
    }
}

/// Mode C1 domain-typed compact expanded key for `FN-DSA-1024` (`319,488 B = 312.0 KiB`).
#[derive(Clone, Debug)]
#[repr(C)]
pub struct CompactExpandedKey1024 {
    pub fft_f: [CFixQ32_64; N1024],
    pub fft_g: [CFixQ32_64; N1024],
    pub fft_big_f: [CFixQ32_64; N1024],
    pub fft_big_g: [CFixQ32_64; N1024],
    pub root_l10: [CFixQ32_64; N1024],
    pub left_l10: [CFixQ2_62; TREE_L10_LEN_1024],
    pub right_l10: [CFixQ2_62; TREE_L10_LEN_1024],
    pub left_leaves: [CompactLeafQ0_64; N1024],
    pub right_leaves: [CompactLeafQ0_64; N1024],
}

impl CompactExpandedKey1024 {
    pub const fn zeroed() -> Self {
        Self {
            fft_f: [CFixQ32_64::ZERO; N1024],
            fft_g: [CFixQ32_64::ZERO; N1024],
            fft_big_f: [CFixQ32_64::ZERO; N1024],
            fft_big_g: [CFixQ32_64::ZERO; N1024],
            root_l10: [CFixQ32_64::ZERO; N1024],
            left_l10: [CFixQ2_62::ZERO; TREE_L10_LEN_1024],
            right_l10: [CFixQ2_62::ZERO; TREE_L10_LEN_1024],
            left_leaves: [CompactLeafQ0_64::ZERO; N1024],
            right_leaves: [CompactLeafQ0_64::ZERO; N1024],
        }
    }

    /// Zeroizes all secret key material in place.
    pub fn zeroize_in_place(&mut self) {
        zeroize_slice_cfixq32_64(&mut self.fft_f);
        zeroize_slice_cfixq32_64(&mut self.fft_g);
        zeroize_slice_cfixq32_64(&mut self.fft_big_f);
        zeroize_slice_cfixq32_64(&mut self.fft_big_g);
        zeroize_slice_cfixq32_64(&mut self.root_l10);
        zeroize_slice_cfixq2_62(&mut self.left_l10);
        zeroize_slice_cfixq2_62(&mut self.right_l10);
        zeroize_slice_compact_leaf(&mut self.left_leaves);
        zeroize_slice_compact_leaf(&mut self.right_leaves);
    }

    /// Checked conversion from `ExpandedKey1024` to Mode C1 `CompactExpandedKey1024`, rejecting
    /// any internal `ffLDL` `l10` node outside `Q2.62` (`[-2, 2)`) or `fft_*`/`root_l10` node
    /// outside signed 96-bit `Q32.64` with `SignError::CompactNodeOutOfRange`, rejecting any
    /// out-of-band leaf with `SignError::DegenerateLeafParam`, and scrubbing `dst` on failure.
    pub fn try_from_expanded(src: &ExpandedKey1024, dst: &mut Self) -> Result<(), SignError> {
        let res = try_pack_compact_expanded_generic(
            &src.fft_f,
            &src.fft_g,
            &src.fft_big_f,
            &src.fft_big_g,
            &src.root_l10,
            &src.left_l10,
            &src.right_l10,
            &src.left_leaves,
            &src.right_leaves,
            &mut dst.fft_f,
            &mut dst.fft_g,
            &mut dst.fft_big_f,
            &mut dst.fft_big_g,
            &mut dst.root_l10,
            &mut dst.left_l10,
            &mut dst.right_l10,
            &mut dst.left_leaves,
            &mut dst.right_leaves,
        );
        if res.is_err() {
            dst.zeroize_in_place();
        }
        res
    }

    /// Panic-free conversion from `ExpandedKey1024` to Mode C1 `CompactExpandedKey1024`.
    pub fn from_expanded(src: &ExpandedKey1024, dst: &mut Self) -> Result<(), SignError> {
        Self::try_from_expanded(src, dst)
    }
}

impl Drop for CompactExpandedKey1024 {
    fn drop(&mut self) {
        self.zeroize_in_place();
    }
}

/// Verifier `L_infinity` bound policy (`ArcheFN.VerifyBoundsPolicy`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VerifyBoundsPolicy {
    /// Opt-in strict FIPS 206 signer/verifier parity: `‖(s1, s2)‖_infinity <= 840` and `‖s‖_2^2 <= beta_2^2`.
    Strict840,
    /// Decoupled Golomb-Rice verifier bound: `‖(s1, s2)‖_infinity <= 2047` and `‖s‖_2^2 <= beta_2^2`.
    /// Default for both `SigningProfile::FalconRound3` and `SigningProfile::DraftFips206` to
    /// ensure full third-party FIPS 206 interoperability.
    Decoupled2047,
}

impl VerifyBoundsPolicy {
    /// Returns the default `VerifyBoundsPolicy` bound to `profile` (`Decoupled2047` for both
    /// `FalconRound3` and `DraftFips206`; `Strict840` is opt-in via `*_with_policy`).
    #[inline]
    pub const fn default_for_profile(profile: SigningProfile) -> Self {
        match profile {
            SigningProfile::FalconRound3 | SigningProfile::DraftFips206 => Self::Decoupled2047,
        }
    }
}

/// Errors that can occur during deterministic signing or checked key expansion.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SignError {
    InvalidKeyBasis,
    CompactNodeOutOfRange,
    InvalidPublicKey,
    DegenerateLeafParam,
    InvalidContextLength,
    RejectionBudgetExhausted,
    Codec(CodecError),
}

impl From<CodecError> for SignError {
    #[inline]
    fn from(err: CodecError) -> Self {
        Self::Codec(err)
    }
}

/// Constant-time exact integer NTRU trapdoor basis determinant check in `Z[X]/(X^N + 1)`:
/// verifies `N in {512, 1024}`, `(f * G - g * F)[0] == 12289`, and `(f * G - g * F)[k] == 0`
/// for all `1 <= k < N` via fixed-bound integer negacyclic convolution and a single
/// declassified accumulator barrier, returning `Err(SignError::InvalidKeyBasis)` on mismatch.
#[inline(never)]
pub fn validate_ntru_basis_ct<const N: usize>(
    f: &[i8; N],
    g: &[i8; N],
    big_f: &[i8; N],
    big_g: &[i8; N],
) -> Result<(), SignError> {
    if N != N512 && N != N1024 {
        return Err(SignError::InvalidKeyBasis);
    }
    let mut diff: u64 = 0;
    for k in 0..N {
        let mut acc: i64 = 0;
        let mut i = 0_usize;
        while i <= k {
            let j = k - i;
            let term = (f[i] as i64) * (big_g[j] as i64) - (g[i] as i64) * (big_f[j] as i64);
            acc = acc.wrapping_add(term);
            i += 1;
        }
        while i < N {
            let j = N + k - i;
            let term = (f[i] as i64) * (big_g[j] as i64) - (g[i] as i64) * (big_f[j] as i64);
            acc = acc.wrapping_sub(term);
            i += 1;
        }
        let expected = ((k == 0) as i64) * (Q_MOD as i64);
        diff |= black_box((acc ^ expected) as u64);
    }
    let declassified = black_box(diff);
    core::sync::atomic::compiler_fence(core::sync::atomic::Ordering::SeqCst);
    if declassified == 0 {
        Ok(())
    } else {
        Err(SignError::InvalidKeyBasis)
    }
}

#[inline]
const fn bitrev_const(mut x: usize, bits: usize) -> usize {
    let mut r = 0_usize;
    let mut i = 0;
    while i < bits {
        r = (r << 1) | (x & 1);
        x >>= 1;
        i += 1;
    }
    r
}

const fn build_fft_bitrev<const N: usize, const K: usize>() -> [u16; N] {
    let mut out = [0_u16; N];
    let mut i = 0_usize;
    while i < N {
        out[i] = bitrev_const(i, K) as u16;
        i += 1;
    }
    out
}

static FFT_BITREV_512: [u16; N512] = build_fft_bitrev::<N512, DEPTH512>();
static FFT_BITREV_1024: [u16; N1024] = build_fft_bitrev::<N1024, DEPTH1024>();

#[inline]
fn fft_bitrev_swap<const N: usize>(buf: &mut [CFixQ64; N]) {
    if N == N512 {
        for i in 0..N512 {
            let rev = FFT_BITREV_512[i] as usize;
            if i < rev {
                buf.swap(i, rev);
            }
        }
    } else {
        for i in 0..N1024 {
            let rev = FFT_BITREV_1024[i] as usize;
            if i < rev {
                buf.swap(i, rev);
            }
        }
    }
}

fn split_poly_step(x: &[CFixQ64], y0: &mut [CFixQ64], y1: &mut [CFixQ64], depth: usize) {
    if depth == 1 {
        let (u0, u1) = split_step_level1_q64_64(x[0], x[1]);
        y0[0] = u0;
        y1[0] = u1;
        return;
    }
    let half = 1_usize << (depth - 1);
    for j in 0..half {
        let (mag, re_neg) = natural_compact_twiddle(depth, j);
        let (u0, u1) = split_step_compact_q0_64(mag, re_neg, x[j], x[j + half]);
        y0[j] = u0;
        y1[j] = u1;
    }
}

#[inline]
fn split_poly_step_inplace(buf: &mut [CFixQ64], depth: usize) {
    if depth == 1 {
        let (u0, u1) = split_step_level1_q64_64(buf[0], buf[1]);
        buf[0] = u0;
        buf[1] = u1;
        return;
    }
    let half = 1_usize << (depth - 1);
    for j in 0..half {
        let (mag, re_neg) = natural_compact_twiddle(depth, j);
        let (u0, u1) = split_step_compact_q0_64(mag, re_neg, buf[j], buf[j + half]);
        buf[j] = u0;
        buf[j + half] = u1;
    }
}

#[inline]
fn merge_poly_step_inplace(buf: &mut [CFixQ64], depth: usize) {
    if depth == 1 {
        let (x0, x1) = merge_step_level1_q64_64(buf[0], buf[1]);
        buf[0] = x0;
        buf[1] = x1;
        return;
    }
    let half = 1_usize << (depth - 1);
    for j in 0..half {
        let (mag, re_neg) = natural_compact_twiddle(depth, j);
        let (x0, x1) = merge_step_compact_q0_64(mag, re_neg, buf[j], buf[j + half]);
        buf[j] = x0;
        buf[j + half] = x1;
    }
}

fn fft_forward_generic<const N: usize, const K: usize>(buf: &mut [CFixQ64; N]) {
    fft_bitrev_swap(buf);

    // Level 1 fast path: zeta = +i (0 multiplications across all N/2 pairs).
    let mut start = 0_usize;
    while start < N {
        let (x0, x1) = merge_step_level1_q64_64(buf[start], buf[start + 1]);
        buf[start] = x0;
        buf[start + 1] = x1;
        start += 2;
    }

    // Levels 2..=K: hoist natural-order Option A compact twiddle load outside block loop.
    for level in 2..=K {
        let len = 1_usize << level;
        let half = len >> 1;
        for j in 0..half {
            let (mag, re_neg) = natural_compact_twiddle(level, j);
            let mut blk = 0_usize;
            while blk < N {
                let (x0, x1) =
                    merge_step_compact_q0_64(mag, re_neg, buf[blk + j], buf[blk + j + half]);
                buf[blk + j] = x0;
                buf[blk + j + half] = x1;
                blk += len;
            }
        }
    }
}

fn fft_inverse_generic<const N: usize, const K: usize>(buf: &mut [CFixQ64; N]) {
    let mut level = K;
    while level >= 2 {
        let len = 1_usize << level;
        let half = len >> 1;
        for j in 0..half {
            let (mag, re_neg) = natural_compact_twiddle(level, j);
            let mut blk = 0_usize;
            while blk < N {
                let (y0, y1) =
                    split_step_compact_q0_64(mag, re_neg, buf[blk + j], buf[blk + j + half]);
                buf[blk + j] = y0;
                buf[blk + j + half] = y1;
                blk += len;
            }
        }
        level -= 1;
    }

    // Level 1 fast path: conj(zeta) = -i (0 multiplications across all N/2 pairs).
    let mut start = 0_usize;
    while start < N {
        let (y0, y1) = split_step_level1_q64_64(buf[start], buf[start + 1]);
        buf[start] = y0;
        buf[start + 1] = y1;
        start += 2;
    }

    fft_bitrev_swap(buf);
}

#[inline]
fn load_i8_poly_fft<const N: usize, const K: usize>(poly: &[i8; N], out: &mut [CFixQ64; N]) {
    for i in 0..N {
        out[i] = CFixQ64::of_ints(poly[i] as i64, 0);
    }
    fft_forward_generic::<N, K>(out);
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

#[inline]
const fn i128_in_pos_band_mask_ct(x: i128, lo: i128, hi: i128) -> i128 {
    let nonneg_mask = !(x >> 127);
    let xu = x as u128;
    let lou = lo as u128;
    let hiu = hi as u128;
    let ge_lo_bad = ((xu.wrapping_sub(lou)) >> 127) as i128;
    let le_hi_bad = ((hiu.wrapping_sub(xu)) >> 127) as i128;
    nonneg_mask & (ge_lo_bad.wrapping_sub(1)) & (le_hi_bad.wrapping_sub(1))
}

/// Branchless two-sided certified leaf band predicate (`sigma_i in [1.2778, 1.8205]`),
/// matching `ArcheFN.certifiedLeafInBand`.
#[inline]
pub const fn leaf_in_certified_band_ct(is_1024: bool, leaf: LeafParam) -> bool {
    let (ccs_min, ccs_max) = if is_1024 {
        (LEAF_CCS_MIN_1024_Q64, LEAF_CCS_MAX_1024_Q64)
    } else {
        (LEAF_CCS_MIN_512_Q64, LEAF_CCS_MAX_512_Q64)
    };
    let d_ok = i128_in_pos_band_mask_ct(leaf.dss.0, LEAF_DSS_MIN_Q64, LEAF_DSS_MAX_Q64);
    let c_ok = i128_in_pos_band_mask_ct(leaf.ccs.0, ccs_min, ccs_max);
    (d_ok & c_ok) == -1
}

/// Degree-agnostic union of certified leaf bands (`sigma_i in [1.2778, 1.8205]` across 512/1024)
/// enforced by standalone `try_sampler_z_q64_64_ct`.
#[inline]
pub const fn leaf_in_universal_band_ct(leaf: LeafParam) -> bool {
    let d_ok = i128_in_pos_band_mask_ct(leaf.dss.0, LEAF_DSS_MIN_Q64, LEAF_DSS_MAX_Q64);
    let c_ok =
        i128_in_pos_band_mask_ct(leaf.ccs.0, LEAF_CCS_MIN_512_Q64, LEAF_CCS_MAX_1024_Q64);
    (d_ok & c_ok) == -1
}

/// Branchless two-sided certified leaf band predicate for Mode C1 `CompactLeafQ0_64`.
#[inline]
pub const fn compact_leaf_in_certified_band_ct(is_1024: bool, leaf: CompactLeafQ0_64) -> bool {
    let ccs_min = if is_1024 {
        LEAF_CCS_MIN_1024_Q64
    } else {
        LEAF_CCS_MIN_512_Q64
    };
    let d_ok =
        i128_in_pos_band_mask_ct(leaf.dss_u64 as i128, LEAF_DSS_MIN_Q64, LEAF_DSS_MAX_Q64);
    let c_ok =
        i128_in_pos_band_mask_ct(leaf.ccs_u64 as i128, ccs_min, LEAF_CCS_MAX_COMPACT_Q0_64);
    (d_ok & c_ok) == -1
}

#[inline]
fn validate_leaves_q64_ct(leaves: &[LeafParam]) -> Result<(), SignError> {
    let is_1024 = leaves.len() >= N1024;
    let (ccs_min, ccs_max) = if is_1024 {
        (LEAF_CCS_MIN_1024_Q64, LEAF_CCS_MAX_1024_Q64)
    } else {
        (LEAF_CCS_MIN_512_Q64, LEAF_CCS_MAX_512_Q64)
    };
    let mut all_ok: i128 = -1;
    for lp in leaves {
        let d_ok = i128_in_pos_band_mask_ct(lp.dss.0, LEAF_DSS_MIN_Q64, LEAF_DSS_MAX_Q64);
        let c_ok = i128_in_pos_band_mask_ct(lp.ccs.0, ccs_min, ccs_max);
        all_ok &= d_ok & c_ok;
    }
    if black_box(all_ok) == -1 && !leaves.is_empty() {
        Ok(())
    } else {
        Err(SignError::DegenerateLeafParam)
    }
}

#[inline]
fn validate_compact_leaves_ct(leaves: &[CompactLeafQ0_64]) -> Result<(), SignError> {
    let is_1024 = leaves.len() >= N1024;
    let ccs_min = if is_1024 {
        LEAF_CCS_MIN_1024_Q64
    } else {
        LEAF_CCS_MIN_512_Q64
    };
    let mut all_ok: i128 = -1;
    for lp in leaves {
        let d_ok =
            i128_in_pos_band_mask_ct(lp.dss_u64 as i128, LEAF_DSS_MIN_Q64, LEAF_DSS_MAX_Q64);
        let c_ok =
            i128_in_pos_band_mask_ct(lp.ccs_u64 as i128, ccs_min, LEAF_CCS_MAX_COMPACT_Q0_64);
        all_ok &= d_ok & c_ok;
    }
    if black_box(all_ok) == -1 && !leaves.is_empty() {
        Ok(())
    } else {
        Err(SignError::DegenerateLeafParam)
    }
}

const FFLDL_ERR_NODE_OUT_OF_RANGE: u8 = 1;
const FFLDL_ERR_DEGENERATE_LEAF: u8 = 2;

/// Single-exit constant-time `.ct_declassify` status boundary for `build_ffldl_subtree_compact`.
///
/// Architectural side-channel contract (`#![forbid(unsafe_code)]`, ARM64 `PSTATE.DIT`, Apple Silicon DMP):
/// - Under `#![forbid(unsafe_code)]`, hardware `PSTATE.DIT` (`msr dit, #1`) is governed at the outer
///   OS/caller execution boundary, while `core::hint::black_box` paired with
///   `core::sync::atomic::compiler_fence(Ordering::SeqCst)` enforces a strict compiler barrier
///   preventing status branches from hoisting into the fixed-shape `ffLDL` tree traversal.
/// - Every read/write address across `arche-fn-core` (`l10_offset`, `node_idx`, FFT stages, and
///   full-table `FALCON_RCDT_72` scans) is determined solely by public degree parameters `(N, K)`,
///   exposing zero secret-dependent pointer or index addressing to data-memory-dependent
///   prefetchers (Apple Silicon DMP).
#[inline(never)]
fn ct_declassify_ffldl_status(status_err_mask: u8) -> Result<(), SignError> {
    let declassified = black_box(status_err_mask);
    core::sync::atomic::compiler_fence(core::sync::atomic::Ordering::SeqCst);
    if (declassified & FFLDL_ERR_NODE_OUT_OF_RANGE) != 0 {
        Err(SignError::CompactNodeOutOfRange)
    } else if (declassified & FFLDL_ERR_DEGENERATE_LEAF) != 0 {
        Err(SignError::DegenerateLeafParam)
    } else {
        Ok(())
    }
}

fn build_ffldl_subtree_compact(
    d: &mut [CFixQ64],
    depth: usize,
    top_k: usize,
    node_idx: usize,
    inv_2sigma_sq: Q64_64,
    tree_l10: &mut [CFixQ2_62],
    leaves: &mut [CompactLeafQ0_64],
) -> u8 {
    if depth == 0 {
        let is_1024 = top_k >= DEPTH1024;
        let lp = make_leaf_param(d[0].re, inv_2sigma_sq);
        let cl = CompactLeafQ0_64::from_leaf_param(lp);
        let leaf_ok = leaf_in_certified_band_ct(is_1024, lp) as u8;
        let compact_ok = compact_leaf_in_certified_band_ct(is_1024, cl) as u8;
        leaves[node_idx] = cl;
        let err = ((leaf_ok ^ 1) * FFLDL_ERR_DEGENERATE_LEAF)
            | ((leaf_ok & (compact_ok ^ 1)) * FFLDL_ERR_NODE_OUT_OF_RANGE);
        return black_box(err);
    }

    let half = 1_usize << (depth - 1);
    let top_half = 1_usize << (top_k - 1);
    let l10_offset = (top_k - depth) * top_half + node_idx * half;

    split_poly_step_inplace(d, depth);
    let (g00, g01_to_d1) = d.split_at_mut(half);

    let mut err_mask: u8 = 0;
    for i in 0..half {
        let g00_re = g00[i].re;
        let g01_i = g01_to_d1[i];
        let inv_g00 = recip_pos_fused_q64_64(g00_re);
        let l10_q64 = cplx_scale_real_q64_64(g01_i.conj(), inv_g00);
        let opt_l10 = CFixQ2_62::try_from_cfixq64_round(l10_q64);
        let node_ok = opt_l10.is_some() as u8;
        tree_l10[l10_offset + i] = opt_l10.unwrap_or(CFixQ2_62::ZERO);
        err_mask |= black_box((node_ok ^ 1) * FFLDL_ERR_NODE_OUT_OF_RANGE);
        let norm_g01 = cplx_sq_norm_q64_64(g01_i);
        let sub_term = mul_round_nearest_q64_64(norm_g01, inv_g00);
        g01_to_d1[i] = CFixQ64::new(g00_re.sub(sub_term), Q64_64::ZERO);
    }

    let err_left = build_ffldl_subtree_compact(
        g00,
        depth - 1,
        top_k,
        2 * node_idx,
        inv_2sigma_sq,
        tree_l10,
        leaves,
    );
    let err_right = build_ffldl_subtree_compact(
        g01_to_d1,
        depth - 1,
        top_k,
        2 * node_idx + 1,
        inv_2sigma_sq,
        tree_l10,
        leaves,
    );
    black_box(err_mask | err_left | err_right)
}

#[allow(clippy::too_many_arguments)]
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
    load_i8_poly_fft::<N, K>(f, fft_f);
    load_i8_poly_fft::<N, K>(g, fft_g);
    load_i8_poly_fft::<N, K>(big_f, fft_big_f);
    load_i8_poly_fft::<N, K>(big_g, fft_big_g);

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

#[allow(clippy::too_many_arguments)]
fn expand_key_compact_generic<const N: usize, const K: usize>(
    f: &[i8; N],
    g: &[i8; N],
    big_f: &[i8; N],
    big_g: &[i8; N],
    inv_2sigma_sq: Q64_64,
    fft_f: &mut [CFixQ32_64; N],
    fft_g: &mut [CFixQ32_64; N],
    fft_big_f: &mut [CFixQ32_64; N],
    fft_big_g: &mut [CFixQ32_64; N],
    root_l10: &mut [CFixQ32_64; N],
    left_l10: &mut [CFixQ2_62],
    right_l10: &mut [CFixQ2_62],
    left_leaves: &mut [CompactLeafQ0_64; N],
    right_leaves: &mut [CompactLeafQ0_64; N],
) -> Result<(), SignError> {
    // Uses only 3 * N CFixQ64 RAII-scrubbed stack buffers (`48 KiB` for FN-DSA-512) with in-place subtree LDL.
    let mut b0 = ZeroizeArrayCFixQ64::<N>::zeroed();
    let mut b1 = ZeroizeArrayCFixQ64::<N>::zeroed();
    let mut d0 = ZeroizeArrayCFixQ64::<N>::zeroed();

    let mut root_err_mask: u8 = 0;
    load_i8_poly_fft::<N, K>(f, &mut b0);
    load_i8_poly_fft::<N, K>(big_f, &mut b1);
    for i in 0..N {
        let ok_fb = (cfixq64_in_q32_64(b0[i]) as u8) & (cfixq64_in_q32_64(b1[i]) as u8);
        root_err_mask |= black_box((ok_fb ^ 1) * FFLDL_ERR_NODE_OUT_OF_RANGE);
        fft_f[i] = CFixQ32_64::from_cfixq64(b0[i]);
        fft_big_f[i] = CFixQ32_64::from_cfixq64(b1[i]);
        d0[i] = cmul_round_q64_64(b0[i], b1[i].conj());
    }

    load_i8_poly_fft::<N, K>(g, &mut b0);
    load_i8_poly_fft::<N, K>(big_g, &mut b1);
    for i in 0..N {
        fft_g[i] = CFixQ32_64::from_cfixq64(b0[i]);
        fft_big_g[i] = CFixQ32_64::from_cfixq64(b1[i]);
        let ff_i = fft_f[i].to_cfixq64();
        let fbf_i = fft_big_f[i].to_cfixq64();
        let g00_re = cplx_sq_norm_q64_64(b0[i]).add(cplx_sq_norm_q64_64(ff_i));
        let g01 = cmul_round_q64_64(b0[i], b1[i].conj()).add(d0[i]);
        let g11_re = cplx_sq_norm_q64_64(b1[i]).add(cplx_sq_norm_q64_64(fbf_i));

        let inv_g00 = recip_pos_fused_q64_64(g00_re);
        let root_l10_q64 = cplx_scale_real_q64_64(g01.conj(), inv_g00);
        let ok_gb = (cfixq64_in_q32_64(b0[i]) as u8)
            & (cfixq64_in_q32_64(b1[i]) as u8)
            & (cfixq64_in_q32_64(root_l10_q64) as u8);
        root_err_mask |= black_box((ok_gb ^ 1) * FFLDL_ERR_NODE_OUT_OF_RANGE);
        root_l10[i] = CFixQ32_64::from_cfixq64(root_l10_q64);
        let norm_g01 = cplx_sq_norm_q64_64(g01);
        let sub_term = mul_round_nearest_q64_64(norm_g01, inv_g00);
        d0[i] = CFixQ64::new(g00_re, Q64_64::ZERO);
        b0[i] = CFixQ64::new(g11_re.sub(sub_term), Q64_64::ZERO);
    }

    let err_l = build_ffldl_subtree_compact(&mut *d0, K, K, 0, inv_2sigma_sq, left_l10, left_leaves);
    let err_r =
        build_ffldl_subtree_compact(&mut *b0, K, K, 0, inv_2sigma_sq, right_l10, right_leaves);
    ct_declassify_ffldl_status(root_err_mask | err_l | err_r)
}

/// Expands an `FN-DSA-512` NTRU secret basis `(f, g, F, G)` into `ExpandedKey512`.
pub fn expand_secret_key_512(
    f: &[i8; N512],
    g: &[i8; N512],
    big_f: &[i8; N512],
    big_g: &[i8; N512],
    out: &mut ExpandedKey512,
) {
    let mut d0 = ZeroizeArrayCFixQ64::<N512>::zeroed();
    let mut d1 = ZeroizeArrayCFixQ64::<N512>::zeroed();
    let mut scratch = ZeroizeArrayCFixQ64::<{ 3 * N512 }>::zeroed();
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
        &mut *scratch,
    );
}

/// Expands an `FN-DSA-1024` NTRU secret basis `(f, g, F, G)` into `ExpandedKey1024`.
pub fn expand_secret_key_1024(
    f: &[i8; N1024],
    g: &[i8; N1024],
    big_f: &[i8; N1024],
    big_g: &[i8; N1024],
    out: &mut ExpandedKey1024,
) {
    let mut d0 = ZeroizeArrayCFixQ64::<N1024>::zeroed();
    let mut d1 = ZeroizeArrayCFixQ64::<N1024>::zeroed();
    let mut scratch = ZeroizeArrayCFixQ64::<{ 3 * N1024 }>::zeroed();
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
        &mut *scratch,
    );
}

/// Checked expansion of an `FN-DSA-512` NTRU secret basis into Mode C1 `CompactExpandedKey512`
/// (`151,552 B`), rejecting any internal `l10` node outside `Q2.62` (`[-2, 2)`) with
/// `SignError::CompactNodeOutOfRange` and scrubbing `out` on error.
pub fn try_expand_secret_key_compact_512(
    f: &[i8; N512],
    g: &[i8; N512],
    big_f: &[i8; N512],
    big_g: &[i8; N512],
    out: &mut CompactExpandedKey512,
) -> Result<(), SignError> {
    let res = expand_key_compact_generic::<N512, DEPTH512>(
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
    );
    if res.is_err() {
        out.zeroize_in_place();
    }
    res
}

/// Panic-free direct expansion of an `FN-DSA-512` NTRU secret basis into Mode C1
/// `CompactExpandedKey512` (`151,552 B`) using only `3 * N` (`48 KiB`) stack scratch.
pub fn expand_secret_key_compact_512(
    f: &[i8; N512],
    g: &[i8; N512],
    big_f: &[i8; N512],
    big_g: &[i8; N512],
    out: &mut CompactExpandedKey512,
) -> Result<(), SignError> {
    try_expand_secret_key_compact_512(f, g, big_f, big_g, out)
}

/// Checked expansion of an `FN-DSA-1024` NTRU secret basis into Mode C1 `CompactExpandedKey1024`
/// (`319,488 B`), rejecting any internal `l10` node outside `Q2.62` (`[-2, 2)`) with
/// `SignError::CompactNodeOutOfRange` and scrubbing `out` on error.
pub fn try_expand_secret_key_compact_1024(
    f: &[i8; N1024],
    g: &[i8; N1024],
    big_f: &[i8; N1024],
    big_g: &[i8; N1024],
    out: &mut CompactExpandedKey1024,
) -> Result<(), SignError> {
    let res = expand_key_compact_generic::<N1024, DEPTH1024>(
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
    );
    if res.is_err() {
        out.zeroize_in_place();
    }
    res
}

/// Panic-free direct expansion of an `FN-DSA-1024` NTRU secret basis into Mode C1
/// `CompactExpandedKey1024` (`319,488 B`) using only `3 * N` (`96 KiB`) stack scratch.
pub fn expand_secret_key_compact_1024(
    f: &[i8; N1024],
    g: &[i8; N1024],
    big_f: &[i8; N1024],
    big_g: &[i8; N1024],
    out: &mut CompactExpandedKey1024,
) -> Result<(), SignError> {
    try_expand_secret_key_compact_1024(f, g, big_f, big_g, out)
}

fn zeroize_expanded_512_in_place(out: &mut ExpandedKey512) {
    zeroize_slice_cfixq64(&mut out.fft_f);
    zeroize_slice_cfixq64(&mut out.fft_g);
    zeroize_slice_cfixq64(&mut out.fft_big_f);
    zeroize_slice_cfixq64(&mut out.fft_big_g);
    zeroize_slice_cfixq64(&mut out.root_l10);
    zeroize_slice_cfixq64(&mut out.left_l10);
    zeroize_slice_cfixq64(&mut out.right_l10);
    zeroize_slice_leaf_param(&mut out.left_leaves);
    zeroize_slice_leaf_param(&mut out.right_leaves);
}

fn zeroize_expanded_1024_in_place(out: &mut ExpandedKey1024) {
    zeroize_slice_cfixq64(&mut out.fft_f);
    zeroize_slice_cfixq64(&mut out.fft_g);
    zeroize_slice_cfixq64(&mut out.fft_big_f);
    zeroize_slice_cfixq64(&mut out.fft_big_g);
    zeroize_slice_cfixq64(&mut out.root_l10);
    zeroize_slice_cfixq64(&mut out.left_l10);
    zeroize_slice_cfixq64(&mut out.right_l10);
    zeroize_slice_leaf_param(&mut out.left_leaves);
    zeroize_slice_leaf_param(&mut out.right_leaves);
}

/// NTRU-basis-validated expansion of an `FN-DSA-512` secret basis `(f, g, F, G)` into
/// `ExpandedKey512`, enforcing `f * G - g * F == 12289` (`SignError::InvalidKeyBasis`) and
/// two-sided certified leaf bounds (`SignError::DegenerateLeafParam`), scrubbing `out` on error.
pub fn try_expand_validated_secret_key_512(
    f: &[i8; N512],
    g: &[i8; N512],
    big_f: &[i8; N512],
    big_g: &[i8; N512],
    out: &mut ExpandedKey512,
) -> Result<(), SignError> {
    if let Err(err) = validate_ntru_basis_ct(f, g, big_f, big_g) {
        zeroize_expanded_512_in_place(out);
        return Err(err);
    }
    expand_secret_key_512(f, g, big_f, big_g, out);
    let res = validate_leaves_q64_ct(&out.left_leaves)
        .and_then(|()| validate_leaves_q64_ct(&out.right_leaves));
    if res.is_err() {
        zeroize_expanded_512_in_place(out);
    }
    res
}

/// NTRU-basis-validated expansion of an `FN-DSA-1024` secret basis `(f, g, F, G)` into
/// `ExpandedKey1024`, enforcing `f * G - g * F == 12289` (`SignError::InvalidKeyBasis`) and
/// two-sided certified leaf bounds (`SignError::DegenerateLeafParam`), scrubbing `out` on error.
pub fn try_expand_validated_secret_key_1024(
    f: &[i8; N1024],
    g: &[i8; N1024],
    big_f: &[i8; N1024],
    big_g: &[i8; N1024],
    out: &mut ExpandedKey1024,
) -> Result<(), SignError> {
    if let Err(err) = validate_ntru_basis_ct(f, g, big_f, big_g) {
        zeroize_expanded_1024_in_place(out);
        return Err(err);
    }
    expand_secret_key_1024(f, g, big_f, big_g, out);
    let res = validate_leaves_q64_ct(&out.left_leaves)
        .and_then(|()| validate_leaves_q64_ct(&out.right_leaves));
    if res.is_err() {
        zeroize_expanded_1024_in_place(out);
    }
    res
}

/// NTRU-basis-validated expansion of an `FN-DSA-512` secret basis `(f, g, F, G)` into Mode C1
/// `CompactExpandedKey512`, enforcing `f * G - g * F == 12289` (`SignError::InvalidKeyBasis`),
/// internal `Q2.62`/`Q32.64` range (`SignError::CompactNodeOutOfRange`), and two-sided leaf
/// bounds (`SignError::DegenerateLeafParam`), scrubbing `out` on error.
pub fn try_expand_validated_compact_key_512(
    f: &[i8; N512],
    g: &[i8; N512],
    big_f: &[i8; N512],
    big_g: &[i8; N512],
    out: &mut CompactExpandedKey512,
) -> Result<(), SignError> {
    if let Err(err) = validate_ntru_basis_ct(f, g, big_f, big_g) {
        out.zeroize_in_place();
        return Err(err);
    }
    try_expand_secret_key_compact_512(f, g, big_f, big_g, out)
}

/// NTRU-basis-validated expansion of an `FN-DSA-1024` secret basis `(f, g, F, G)` into Mode C1
/// `CompactExpandedKey1024`, enforcing `f * G - g * F == 12289` (`SignError::InvalidKeyBasis`),
/// internal `Q2.62`/`Q32.64` range (`SignError::CompactNodeOutOfRange`), and two-sided leaf
/// bounds (`SignError::DegenerateLeafParam`), scrubbing `out` on error.
pub fn try_expand_validated_compact_key_1024(
    f: &[i8; N1024],
    g: &[i8; N1024],
    big_f: &[i8; N1024],
    big_g: &[i8; N1024],
    out: &mut CompactExpandedKey1024,
) -> Result<(), SignError> {
    if let Err(err) = validate_ntru_basis_ct(f, g, big_f, big_g) {
        out.zeroize_in_place();
        return Err(err);
    }
    try_expand_secret_key_compact_1024(f, g, big_f, big_g, out)
}

/// Single fixed-work trial of constant-time bimodal `SamplerZ(mu, sigma_leaf)` in `Q64.64`,
/// evaluating all 18 entries of `FALCON_RCDT_72` and all 12 steps of `horner_berexp_minimax12_u64`
/// with zero secret-dependent branches.
#[inline(never)]
pub fn sampler_z_trial_q64_64_ct(mu: Q64_64, leaf: LeafParam, prng: &mut Shake256) -> (u8, i64) {
    let mu_floor = (mu.0 >> 64) as i64;
    let r_mu = Q64_64(((mu.0 as u128) & 0xFFFF_FFFF_FFFF_FFFF) as i128);

    let ccs_clamped = leaf.ccs.0 & !(leaf.ccs.0 >> 127);
    let ccs_u128 = black_box(ccs_clamped as u128);

    let u72_lo = prng.next_u64_le();
    let u72_hi = prng.next_u8();
    let b_byte = prng.next_u8();
    let coin_ccs = prng.next_u64_le();
    let coin_ber = prng.next_u64_le();

    let z0_u32 = base_sampler_rcdt_ct(u72_lo, u72_hi);
    let b = (b_byte & 1) as i64;
    let z = b + ((2 * b - 1) * (z0_u32 as i64));

    let pass_ccs = (((black_box(coin_ccs) as u128).wrapping_sub(ccs_u128)) >> 127) as u8 & 1;

    let diff = Q64_64::of_int(z).sub(r_mu);
    let diff_sq = mul_round_nearest_q64_64(diff, diff);
    let term1 = mul_round_nearest_q64_64(diff_sq, leaf.dss);
    let z0_sq = (z0_u32 as i128) * (z0_u32 as i128);
    let term2_raw = z0_sq * INV_2SIGMA_MAX_SQ_Q64.0;
    let x_raw = term1.0 - term2_raw;
    let x_pos = x_raw & !(x_raw >> 127);

    let s_est = mul_floor_q64_64(Q64_64(x_pos), INV_LN2_Q64).0 >> 64;
    let rem0 = x_pos - s_est * LN2_Q64.0;
    let neg_mask = rem0 >> 127;
    let s_1 = s_est + neg_mask;
    let rem1 = rem0 + (LN2_Q64.0 & neg_mask);
    let ge_mask = !((rem1 - LN2_Q64.0) >> 127);
    let s_2 = s_1 - ge_mask;
    let r_raw = rem1 - (LN2_Q64.0 & ge_mask);
    let r_exp = Q64_64(r_raw & !(r_raw >> 127));

    let z0_nz = (((z0_u32 as u64).wrapping_neg()) >> 63) as u32;
    let s_total = clamp_exp_shift_u32(s_2).saturating_add(z0_nz);

    let pass_ber = ber_exp_coin_ct(s_total, r_exp, coin_ber);
    let accept = black_box(pass_ccs) & black_box(pass_ber);
    (accept, mu_floor.wrapping_add(z))
}

const MAX_SAMPLER_Z_TRIALS: u32 = 4_096;

/// Checked constant-time zero-float bimodal discrete-Gaussian `SamplerZ(mu, sigma_leaf)` in `Q64.64`.
/// Rejects degenerate or out-of-band leaves (`sigma_i not in [1.2778, 1.8205]`) immediately and
/// enforces a bounded retry cap (`4096` trials).
pub fn try_sampler_z_q64_64_ct(
    mu: Q64_64,
    leaf: LeafParam,
    prng: &mut Shake256,
) -> Result<i64, SignError> {
    if !leaf_in_universal_band_ct(leaf) {
        return Err(SignError::DegenerateLeafParam);
    }
    for _ in 0..MAX_SAMPLER_Z_TRIALS {
        let (accept, candidate) = sampler_z_trial_q64_64_ct(mu, leaf, prng);
        if black_box(accept) == 1 {
            return Ok(candidate);
        }
    }
    Err(SignError::DegenerateLeafParam)
}

/// Constant-time zero-float bimodal discrete-Gaussian `SamplerZ(mu, sigma_leaf)` in `Q64.64`.
/// Terminates cleanly on degenerate `LeafParam` (`ccs <= 0`, `dss <= 0`, or exhausted trial cap).
pub fn sampler_z_q64_64_ct(mu: Q64_64, leaf: LeafParam, prng: &mut Shake256) -> i64 {
    match try_sampler_z_q64_64_ct(mu, leaf, prng) {
        Ok(v) => v,
        Err(_) => 0,
    }
}

/// In-place `ffSampling` requiring only `N - 1 < N` complex `Q64.64` scratch elements across the
/// entire recursion tree (`t_to_z` holds target `t` on entry and sampled `z` on exit).
fn ff_sample_inplace_q64(
    t_to_z: &mut [CFixQ64],
    scratch: &mut [CFixQ64],
    depth: usize,
    top_k: usize,
    node_idx: usize,
    tree_l10: &[CFixQ64],
    leaves: &[LeafParam],
    prng: &mut Shake256,
) -> Result<(), SignError> {
    if depth == 0 {
        let z_int = try_sampler_z_q64_64_ct(t_to_z[0].re, leaves[node_idx], prng)?;
        t_to_z[0] = CFixQ64::of_ints(z_int, 0);
        return Ok(());
    }

    let half = 1_usize << (depth - 1);
    let top_half = 1_usize << (top_k - 1);
    let l10_offset = (top_k - depth) * top_half + node_idx * half;

    split_poly_step_inplace(t_to_z, depth);
    let (low_t0_to_z0, high_t1_to_z1) = t_to_z.split_at_mut(half);
    let (saved_t1, child_scratch) = scratch.split_at_mut(half);
    saved_t1.copy_from_slice(high_t1_to_z1);

    ff_sample_inplace_q64(
        high_t1_to_z1,
        child_scratch,
        depth - 1,
        top_k,
        2 * node_idx + 1,
        tree_l10,
        leaves,
        prng,
    )?;

    for i in 0..half {
        let diff = saved_t1[i].sub(high_t1_to_z1[i]);
        let corr = cmul_round_q64_64(diff, tree_l10[l10_offset + i]);
        low_t0_to_z0[i] = low_t0_to_z0[i].add(corr);
    }

    ff_sample_inplace_q64(
        low_t0_to_z0,
        child_scratch,
        depth - 1,
        top_k,
        2 * node_idx,
        tree_l10,
        leaves,
        prng,
    )?;

    merge_poly_step_inplace(t_to_z, depth);
    Ok(())
}

/// Mode C1 in-place `ffSampling` reading internal `Q2.62 (i64)` `tree_l10` and `Q0.64 (u64)` leaves.
fn ff_sample_inplace_compact(
    t_to_z: &mut [CFixQ64],
    scratch: &mut [CFixQ64],
    depth: usize,
    top_k: usize,
    node_idx: usize,
    tree_l10: &[CFixQ2_62],
    leaves: &[CompactLeafQ0_64],
    prng: &mut Shake256,
) -> Result<(), SignError> {
    if depth == 0 {
        let z_int = try_sampler_z_q64_64_ct(t_to_z[0].re, leaves[node_idx].to_leaf_param(), prng)?;
        t_to_z[0] = CFixQ64::of_ints(z_int, 0);
        return Ok(());
    }

    let half = 1_usize << (depth - 1);
    let top_half = 1_usize << (top_k - 1);
    let l10_offset = (top_k - depth) * top_half + node_idx * half;

    split_poly_step_inplace(t_to_z, depth);
    let (low_t0_to_z0, high_t1_to_z1) = t_to_z.split_at_mut(half);
    let (saved_t1, child_scratch) = scratch.split_at_mut(half);
    saved_t1.copy_from_slice(high_t1_to_z1);

    ff_sample_inplace_compact(
        high_t1_to_z1,
        child_scratch,
        depth - 1,
        top_k,
        2 * node_idx + 1,
        tree_l10,
        leaves,
        prng,
    )?;

    for i in 0..half {
        let diff = saved_t1[i].sub(high_t1_to_z1[i]);
        let corr = cmul_round_q64_64(diff, tree_l10[l10_offset + i].to_cfixq64());
        low_t0_to_z0[i] = low_t0_to_z0[i].add(corr);
    }

    ff_sample_inplace_compact(
        low_t0_to_z0,
        child_scratch,
        depth - 1,
        top_k,
        2 * node_idx,
        tree_l10,
        leaves,
        prng,
    )?;

    merge_poly_step_inplace(t_to_z, depth);
    Ok(())
}

/// Mode S1 Cortex-M4 streaming `ffLDL` + `ffSampling` (`0` stored `ffLDL` tree, `< 2 * N` scratch,
/// 0-ULP bit-identical to Fast Mode `ExpandedKey`).
fn ff_sample_dyn_inplace(
    d: &mut [CFixQ64],
    t_to_z: &mut [CFixQ64],
    scratch: &mut [CFixQ64],
    depth: usize,
    inv_2sigma_sq: Q64_64,
    prng: &mut Shake256,
) -> Result<(), SignError> {
    if depth == 0 {
        let leaf = make_leaf_param(d[0].re, inv_2sigma_sq);
        let is_1024 = inv_2sigma_sq.0 == INV_2SIGMA_SQ_1024_Q64.0;
        if !leaf_in_certified_band_ct(is_1024, leaf) {
            return Err(SignError::DegenerateLeafParam);
        }
        let z_int = try_sampler_z_q64_64_ct(t_to_z[0].re, leaf, prng)?;
        t_to_z[0] = CFixQ64::of_ints(z_int, 0);
        return Ok(());
    }

    let half = 1_usize << (depth - 1);
    split_poly_step_inplace(d, depth);
    split_poly_step_inplace(t_to_z, depth);

    let (d_g00, d_g01_to_d1) = d.split_at_mut(half);
    let (low_t0_to_z0, high_t1_to_z1) = t_to_z.split_at_mut(half);
    let (level_scratch, child_scratch) = scratch.split_at_mut(2 * half);
    let (saved_t1, l10_buf) = level_scratch.split_at_mut(half);

    for i in 0..half {
        let g00_re = d_g00[i].re;
        let g01_i = d_g01_to_d1[i];
        let inv_g00 = recip_pos_fused_q64_64(g00_re);
        l10_buf[i] = cplx_scale_real_q64_64(g01_i.conj(), inv_g00);
        let norm_g01 = cplx_sq_norm_q64_64(g01_i);
        let sub_term = mul_round_nearest_q64_64(norm_g01, inv_g00);
        d_g01_to_d1[i] = CFixQ64::new(g00_re.sub(sub_term), Q64_64::ZERO);
        saved_t1[i] = high_t1_to_z1[i];
    }

    ff_sample_dyn_inplace(
        d_g01_to_d1,
        high_t1_to_z1,
        child_scratch,
        depth - 1,
        inv_2sigma_sq,
        prng,
    )?;

    for i in 0..half {
        let diff = saved_t1[i].sub(high_t1_to_z1[i]);
        let corr = cmul_round_q64_64(diff, l10_buf[i]);
        low_t0_to_z0[i] = low_t0_to_z0[i].add(corr);
    }

    ff_sample_dyn_inplace(
        d_g00,
        low_t0_to_z0,
        child_scratch,
        depth - 1,
        inv_2sigma_sq,
        prng,
    )?;

    merge_poly_step_inplace(t_to_z, depth);
    Ok(())
}

#[inline]
const fn round_q64_to_i64(x: Q64_64) -> i64 {
    ((x.0 + (1_i128 << 63)) >> 64) as i64
}

#[inline]
fn compute_cq_fft<const N: usize, const K: usize>(c: &[u16; N], cq_out: &mut [CFixQ64; N]) {
    for i in 0..N {
        let ci = Q64_64::of_int(c[i] as i64);
        let s64 = mul_round_nearest_q64_64(ci, INVQ_WIDE_64);
        cq_out[i] = CFixQ64::new(s64, Q64_64::ZERO);
    }
    fft_forward_generic::<N, K>(cq_out);
}

/// Branch-free constant-time target computation `t = (-(c / q) * F, +(c / q) * f)`.
pub fn compute_target_q64_64_ct<const N: usize, const K: usize>(
    c: &[u16; N],
    fft_f: &[CFixQ64; N],
    fft_big_f: &[CFixQ64; N],
    t0_out: &mut [CFixQ64; N],
    t1_out: &mut [CFixQ64; N],
) {
    compute_cq_fft::<N, K>(c, t0_out);
    for i in 0..N {
        let cq = t0_out[i];
        t0_out[i] = cmul_round_q64_64(cq, fft_big_f[i]).neg();
        t1_out[i] = cmul_round_q64_64(cq, fft_f[i]);
    }
}

fn compute_target_1_over_q_first_generic<const N: usize, const K: usize>(
    c: &[u16; N],
    fft_f: &[CFixQ64; N],
    fft_big_f: &[CFixQ64; N],
    t0_out: &mut [CFixQ64; N],
    t1_out: &mut [CFixQ64; N],
) -> bool {
    let mut c_scaled64 = ZeroizeArrayCFixQ64::<N>::zeroed();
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

        let prod_big_f = cmul_round_q64_64(cq, bf);
        let prod_f = cmul_round_q64_64(cq, sf);
        t0_out[i] = prod_big_f.neg();
        t1_out[i] = prod_f;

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
    let mut t0 = ZeroizeArrayCFixQ64::<N512>::zeroed();
    let mut t1 = ZeroizeArrayCFixQ64::<N512>::zeroed();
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
    let mut t0 = ZeroizeArrayCFixQ64::<N1024>::zeroed();
    let mut t1 = ZeroizeArrayCFixQ64::<N1024>::zeroed();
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

fn derive_draft_fips206_nonce(
    param_tag: u8,
    attempt: u32,
    hpk: &[u8; HPK_LEN],
    mu: &[u8; MU_LEN],
    seed: &[u8],
    nonce: &mut [u8; NONCE_LEN],
) {
    let mut xof = Shake256::new();
    xof.absorb(b"ArcheFN-v1.0.0-FIPS206-Nonce");
    xof.absorb(&[param_tag]);
    xof.absorb(&attempt.to_le_bytes());
    xof.absorb(hpk);
    xof.absorb(mu);
    xof.absorb(&(seed.len() as u64).to_le_bytes());
    xof.absorb(seed);
    xof.squeeze(nonce);
}

fn init_draft_fips206_prng(
    param_tag: u8,
    attempt: u32,
    nonce: &[u8; NONCE_LEN],
    hpk: &[u8; HPK_LEN],
    mu: &[u8; MU_LEN],
    seed: &[u8],
) -> Shake256 {
    let mut prng = Shake256::new();
    prng.absorb(b"ArcheFN-v1.0.0-FIPS206-Sample");
    prng.absorb(&[param_tag]);
    prng.absorb(&attempt.to_le_bytes());
    prng.absorb(nonce);
    prng.absorb(hpk);
    prng.absorb(mu);
    prng.absorb(&(seed.len() as u64).to_le_bytes());
    prng.absorb(seed);
    prng.finalize();
    prng
}

#[inline]
fn finalize_lattice_short_vector_ct<const N: usize>(
    c: &[u16; N],
    u1_fft: &mut [CFixQ64; N],
    s1_out: &mut [i16; N],
    u2_fft: &mut [CFixQ64; N],
    s2_out: &mut [i16; N],
    is_1024: bool,
    sig_len: usize,
) -> bool {
    let mut bad_i16: u64 = 0;
    for i in 0..N {
        let v1 = (c[i] as i64).wrapping_sub(round_q64_to_i64(u1_fft[i].re));
        let v2 = round_q64_to_i64(u2_fft[i].re);
        bad_i16 |= ((v1.wrapping_add(32_768) as u64) >> 16)
            | ((v2.wrapping_add(32_768) as u64) >> 16);
        s1_out[i] = v1 as i16;
        s2_out[i] = v2 as i16;
    }
    let ok_i16 = (black_box(bad_i16) == 0) as u8;
    let ok_norm = check_fips206_sig_norm(s1_out, s2_out, is_1024) as u8;
    let ok_len = encoded_sig_fits_ct(s2_out, sig_len) as u8;
    black_box(ok_i16 & ok_norm & ok_len) == 1
}

/// Unified `3 * N`-workspace single GPV attempt for `ExpandedKey{512,1024}` given `c` (`cq` computed
/// in-place inside `[ws0, ws1, ws2]`, `0` extra `CFixQ64` arrays allocated!).
#[allow(clippy::too_many_arguments)]
fn single_attempt_from_c_expanded_3n<const N: usize, const K: usize>(
    c: &[u16; N],
    fft_f: &[CFixQ64; N],
    fft_g: &[CFixQ64; N],
    fft_big_f: &[CFixQ64; N],
    fft_big_g: &[CFixQ64; N],
    root_l10: &[CFixQ64; N],
    left_l10: &[CFixQ64],
    right_l10: &[CFixQ64],
    left_leaves: &[LeafParam; N],
    right_leaves: &[LeafParam; N],
    prng: &mut Shake256,
    ws0: &mut [CFixQ64; N],
    ws1: &mut [CFixQ64; N],
    ws2: &mut [CFixQ64; N],
    s1_out: &mut [i16; N],
    s2_out: &mut [i16; N],
) -> Result<bool, SignError> {
    // 1. ws0 = cq = FFT(c * INVQ_WIDE_64); ws1 = t1 = cq * fft_f.
    compute_cq_fft::<N, K>(c, ws0);
    for i in 0..N {
        ws1[i] = cmul_round_q64_64(ws0[i], fft_f[i]);
    }

    // 2. Sample z1_fft in-place inside ws1 using ws2 as < N scratch (ws0 preserves cq!).
    ff_sample_inplace_q64(ws1, ws2, K, K, 0, right_l10, right_leaves, prng)?;

    // 3. Reconstruct t0_prime in-place inside ws0 from cq and ws1 = z1_fft (0-ULP bit-identical).
    for i in 0..N {
        let cq_i = ws0[i];
        let t0_i = cmul_round_q64_64(cq_i, fft_big_f[i]).neg();
        let t1_i = cmul_round_q64_64(cq_i, fft_f[i]);
        let diff = t1_i.sub(ws1[i]);
        ws0[i] = t0_i.add(cmul_round_q64_64(diff, root_l10[i]));
    }

    // 4. Sample z0_fft in-place inside ws0 using ws2 as < N scratch.
    ff_sample_inplace_q64(ws0, ws2, K, K, 0, left_l10, left_leaves, prng)?;

    // 5. Compute u1 = IFFT(z0*g + z1*G) in ws2 -> s1_out, then u2 = IFFT(z0*f + z1*F) in ws2 -> s2_out.
    for i in 0..N {
        ws2[i] = cmul_round_q64_64(ws0[i], fft_g[i]).add(cmul_round_q64_64(ws1[i], fft_big_g[i]));
    }
    fft_inverse_generic::<N, K>(ws2);
    let mut bad_i16: u64 = 0;
    for i in 0..N {
        let v1 = (c[i] as i64).wrapping_sub(round_q64_to_i64(ws2[i].re));
        bad_i16 |= (v1.wrapping_add(32_768) as u64) >> 16;
        s1_out[i] = v1 as i16;
    }

    for i in 0..N {
        ws2[i] = cmul_round_q64_64(ws0[i], fft_f[i]).add(cmul_round_q64_64(ws1[i], fft_big_f[i]));
    }
    fft_inverse_generic::<N, K>(ws2);
    for i in 0..N {
        let v2 = round_q64_to_i64(ws2[i].re);
        bad_i16 |= (v2.wrapping_add(32_768) as u64) >> 16;
        s2_out[i] = v2 as i16;
    }

    let is_1024 = N == N1024;
    let sig_len = if is_1024 { SIG_LEN_1024 } else { SIG_LEN_512 };
    let ok_i16 = (black_box(bad_i16) == 0) as u8;
    let ok_norm = check_fips206_sig_norm(s1_out, s2_out, is_1024) as u8;
    let ok_len = encoded_sig_fits_ct(s2_out, sig_len) as u8;
    Ok(black_box(ok_i16 & ok_norm & ok_len) == 1)
}

/// Unified `3 * N`-workspace single GPV attempt for Mode C1 `CompactExpandedKey{512,1024}`.
#[allow(clippy::too_many_arguments)]
fn single_attempt_from_c_compact_3n<const N: usize, const K: usize>(
    c: &[u16; N],
    fft_f: &[CFixQ32_64; N],
    fft_g: &[CFixQ32_64; N],
    fft_big_f: &[CFixQ32_64; N],
    fft_big_g: &[CFixQ32_64; N],
    root_l10: &[CFixQ32_64; N],
    left_l10: &[CFixQ2_62],
    right_l10: &[CFixQ2_62],
    left_leaves: &[CompactLeafQ0_64; N],
    right_leaves: &[CompactLeafQ0_64; N],
    prng: &mut Shake256,
    ws0: &mut [CFixQ64; N],
    ws1: &mut [CFixQ64; N],
    ws2: &mut [CFixQ64; N],
    s1_out: &mut [i16; N],
    s2_out: &mut [i16; N],
) -> Result<bool, SignError> {
    compute_cq_fft::<N, K>(c, ws0);
    for i in 0..N {
        ws1[i] = cmul_round_q64_64(ws0[i], fft_f[i].to_cfixq64());
    }

    ff_sample_inplace_compact(ws1, ws2, K, K, 0, right_l10, right_leaves, prng)?;

    for i in 0..N {
        let cq_i = ws0[i];
        let t0_i = cmul_round_q64_64(cq_i, fft_big_f[i].to_cfixq64()).neg();
        let t1_i = cmul_round_q64_64(cq_i, fft_f[i].to_cfixq64());
        let diff = t1_i.sub(ws1[i]);
        ws0[i] = t0_i.add(cmul_round_q64_64(diff, root_l10[i].to_cfixq64()));
    }

    ff_sample_inplace_compact(ws0, ws2, K, K, 0, left_l10, left_leaves, prng)?;

    for i in 0..N {
        ws2[i] = cmul_round_q64_64(ws0[i], fft_g[i].to_cfixq64())
            .add(cmul_round_q64_64(ws1[i], fft_big_g[i].to_cfixq64()));
    }
    fft_inverse_generic::<N, K>(ws2);
    let mut bad_i16: u64 = 0;
    for i in 0..N {
        let v1 = (c[i] as i64).wrapping_sub(round_q64_to_i64(ws2[i].re));
        bad_i16 |= (v1.wrapping_add(32_768) as u64) >> 16;
        s1_out[i] = v1 as i16;
    }

    for i in 0..N {
        ws2[i] = cmul_round_q64_64(ws0[i], fft_f[i].to_cfixq64())
            .add(cmul_round_q64_64(ws1[i], fft_big_f[i].to_cfixq64()));
    }
    fft_inverse_generic::<N, K>(ws2);
    for i in 0..N {
        let v2 = round_q64_to_i64(ws2[i].re);
        bad_i16 |= (v2.wrapping_add(32_768) as u64) >> 16;
        s2_out[i] = v2 as i16;
    }

    let is_1024 = N == N1024;
    let sig_len = if is_1024 { SIG_LEN_1024 } else { SIG_LEN_512 };
    let ok_i16 = (black_box(bad_i16) == 0) as u8;
    let ok_norm = check_fips206_sig_norm(s1_out, s2_out, is_1024) as u8;
    let ok_len = encoded_sig_fits_ct(s2_out, sig_len) as u8;
    Ok(black_box(ok_i16 & ok_norm & ok_len) == 1)
}

/// Mode S1 Cortex-M4 streaming single attempt (`0` expanded key, `5 * N` `CFixQ64` total workspace,
/// `< 128 KiB` live stack for `FN-DSA-512` and `< 256 KiB` for `FN-DSA-1024`, 0-ULP bit-identical
/// to `ExpandedKey`).
#[allow(clippy::too_many_arguments)]
fn single_attempt_from_c_dyn_5n<const N: usize, const K: usize, const N2: usize>(
    c: &[u16; N],
    f: &[i8; N],
    g: &[i8; N],
    big_f: &[i8; N],
    big_g: &[i8; N],
    inv_2sigma_sq: Q64_64,
    prng: &mut Shake256,
    buf0: &mut [CFixQ64; N],
    buf1: &mut [CFixQ64; N],
    scratch2n: &mut [CFixQ64; N2],
    buf4: &mut [CFixQ64; N],
    s1_out: &mut [i16; N],
    s2_out: &mut [i16; N],
) -> Result<bool, SignError> {
    // Step 1: Compute d1 (root right diagonal) into buf0 using scratch2n = (s_lo, s_hi) and buf4.
    {
        let (s_lo, s_hi) = scratch2n.split_at_mut(N);
        let b2: &mut [CFixQ64; N] = s_lo.try_into().unwrap();
        let b3: &mut [CFixQ64; N] = s_hi.try_into().unwrap();
        load_i8_poly_fft::<N, K>(f, b2);
        load_i8_poly_fft::<N, K>(big_f, b3);
        for i in 0..N {
            buf0[i].re = cplx_sq_norm_q64_64(b2[i]);
            buf0[i].im = cplx_sq_norm_q64_64(b3[i]);
            buf4[i] = cmul_round_q64_64(b2[i], b3[i].conj());
        }
        load_i8_poly_fft::<N, K>(g, b2);
        load_i8_poly_fft::<N, K>(big_g, b3);
        for i in 0..N {
            let g00_re = cplx_sq_norm_q64_64(b2[i]).add(buf0[i].re);
            let g11_re = cplx_sq_norm_q64_64(b3[i]).add(buf0[i].im);
            let g01 = cmul_round_q64_64(b2[i], b3[i].conj()).add(buf4[i]);
            let inv_g00 = recip_pos_fused_q64_64(g00_re);
            let sub_term = mul_round_nearest_q64_64(cplx_sq_norm_q64_64(g01), inv_g00);
            buf0[i] = CFixQ64::new(g11_re.sub(sub_term), Q64_64::ZERO);
        }
        // Compute t1 = cq * FFT(f) into buf1.
        load_i8_poly_fft::<N, K>(f, b2);
        compute_cq_fft::<N, K>(c, b3);
        for i in 0..N {
            buf1[i] = cmul_round_q64_64(b3[i], b2[i]);
        }
    }

    // Step 2: Stream right subtree ffLDL + ffSampling -> buf1 holds z1_fft.
    ff_sample_dyn_inplace(buf0, buf1, scratch2n, K, inv_2sigma_sq, prng)?;

    // Step 3: Reconstruct d0 into buf0 and t0_prime into buf4.
    {
        let (s_lo, s_hi) = scratch2n.split_at_mut(N);
        let b2: &mut [CFixQ64; N] = s_lo.try_into().unwrap();
        let b3: &mut [CFixQ64; N] = s_hi.try_into().unwrap();
        load_i8_poly_fft::<N, K>(f, b2);
        load_i8_poly_fft::<N, K>(big_f, b3);
        for i in 0..N {
            buf0[i].re = cplx_sq_norm_q64_64(b2[i]);
            buf4[i] = cmul_round_q64_64(b2[i], b3[i].conj());
        }
        load_i8_poly_fft::<N, K>(g, b2);
        load_i8_poly_fft::<N, K>(big_g, b3);
        for i in 0..N {
            let g00_re = cplx_sq_norm_q64_64(b2[i]).add(buf0[i].re);
            let g01 = cmul_round_q64_64(b2[i], b3[i].conj()).add(buf4[i]);
            let inv_g00 = recip_pos_fused_q64_64(g00_re);
            buf0[i] = CFixQ64::new(g00_re, Q64_64::ZERO);
            buf4[i] = cplx_scale_real_q64_64(g01.conj(), inv_g00);
        }
        compute_cq_fft::<N, K>(c, b2);
        load_i8_poly_fft::<N, K>(f, b3);
        for i in 0..N {
            let t1_i = cmul_round_q64_64(b2[i], b3[i]);
            let diff = t1_i.sub(buf1[i]);
            buf4[i] = cmul_round_q64_64(diff, buf4[i]);
        }
        load_i8_poly_fft::<N, K>(big_f, b3);
        for i in 0..N {
            let t0_i = cmul_round_q64_64(b2[i], b3[i]).neg();
            buf4[i] = t0_i.add(buf4[i]);
        }
    }

    // Step 4: Stream left subtree ffLDL + ffSampling -> buf4 holds z0_fft, buf1 holds z1_fft.
    ff_sample_dyn_inplace(buf0, buf4, scratch2n, K, inv_2sigma_sq, prng)?;

    // Step 5: Compute s1 and s2 via IFFT using buf0 and scratch2n[0..N].
    let (s_lo, s_hi) = scratch2n.split_at_mut(N);
    let b2: &mut [CFixQ64; N] = s_lo.try_into().unwrap();
    let b3: &mut [CFixQ64; N] = s_hi.try_into().unwrap();

    load_i8_poly_fft::<N, K>(g, buf0);
    load_i8_poly_fft::<N, K>(big_g, b2);
    for i in 0..N {
        buf0[i] = cmul_round_q64_64(buf4[i], buf0[i]).add(cmul_round_q64_64(buf1[i], b2[i]));
    }
    fft_inverse_generic::<N, K>(buf0);

    load_i8_poly_fft::<N, K>(f, b2);
    load_i8_poly_fft::<N, K>(big_f, b3);
    for i in 0..N {
        b2[i] = cmul_round_q64_64(buf4[i], b2[i]).add(cmul_round_q64_64(buf1[i], b3[i]));
    }
    fft_inverse_generic::<N, K>(b2);

    let is_1024 = N == N1024;
    let sig_len = if is_1024 { SIG_LEN_1024 } else { SIG_LEN_512 };
    Ok(finalize_lattice_short_vector_ct(c, buf0, s1_out, b2, s2_out, is_1024, sig_len))
}

/// Executes a single constant-time `FN-DSA-512` GPV lattice sampling attempt using `3 * N512`
/// RAII-zeroized stack workspace (`48 KiB`), zero variable-time unary encoding.
pub fn sign_fndsa_512_single_attempt_ct(
    sk: &ExpandedKey512,
    c: &[u16; N512],
    t0: &[CFixQ64; N512],
    t1: &[CFixQ64; N512],
    prng: &mut Shake256,
    s1_out: &mut [i16; N512],
    s2_out: &mut [i16; N512],
) -> bool {
    if validate_leaves_q64_ct(&sk.left_leaves).is_err()
        || validate_leaves_q64_ct(&sk.right_leaves).is_err()
    {
        zeroize_slice_i16(s1_out);
        zeroize_slice_i16(s2_out);
        return false;
    }
    let mut ws0 = ZeroizeArrayCFixQ64::<N512>::zeroed();
    let mut ws1 = ZeroizeArrayCFixQ64::from_array(*t1);
    let mut ws2 = ZeroizeArrayCFixQ64::<N512>::zeroed();

    if ff_sample_inplace_q64(
        &mut *ws1,
        &mut *ws2,
        DEPTH512,
        DEPTH512,
        0,
        &sk.right_l10,
        &sk.right_leaves,
        prng,
    )
    .is_err()
    {
        zeroize_slice_i16(s1_out);
        zeroize_slice_i16(s2_out);
        return false;
    }
    for i in 0..N512 {
        let diff = t1[i].sub(ws1[i]);
        ws0[i] = t0[i].add(cmul_round_q64_64(diff, sk.root_l10[i]));
    }
    if ff_sample_inplace_q64(
        &mut *ws0,
        &mut *ws2,
        DEPTH512,
        DEPTH512,
        0,
        &sk.left_l10,
        &sk.left_leaves,
        prng,
    )
    .is_err()
    {
        zeroize_slice_i16(s1_out);
        zeroize_slice_i16(s2_out);
        return false;
    }

    let mut bad_i16: u64 = 0;
    for i in 0..N512 {
        ws2[i] = cmul_round_q64_64(ws0[i], sk.fft_g[i])
            .add(cmul_round_q64_64(ws1[i], sk.fft_big_g[i]));
    }
    fft_inverse_generic::<N512, DEPTH512>(&mut ws2);
    for i in 0..N512 {
        let v1 = (c[i] as i64).wrapping_sub(round_q64_to_i64(ws2[i].re));
        bad_i16 |= (v1.wrapping_add(32_768) as u64) >> 16;
        s1_out[i] = v1 as i16;
    }
    for i in 0..N512 {
        ws2[i] = cmul_round_q64_64(ws0[i], sk.fft_f[i])
            .add(cmul_round_q64_64(ws1[i], sk.fft_big_f[i]));
    }
    fft_inverse_generic::<N512, DEPTH512>(&mut ws2);
    for i in 0..N512 {
        let v2 = round_q64_to_i64(ws2[i].re);
        bad_i16 |= (v2.wrapping_add(32_768) as u64) >> 16;
        s2_out[i] = v2 as i16;
    }

    let ok_i16 = (black_box(bad_i16) == 0) as u8;
    let ok_norm = check_fips206_sig_norm(s1_out, s2_out, false) as u8;
    let ok_len = encoded_sig_fits_ct(s2_out, SIG_LEN_512) as u8;
    black_box(ok_i16 & ok_norm & ok_len) == 1
}

/// Executes a single constant-time Mode C1 `CompactExpandedKey512` GPV sampling attempt
/// (`dudect`-ready).
pub fn sign_fndsa_512_compact_single_attempt_ct(
    sk: &CompactExpandedKey512,
    c: &[u16; N512],
    prng: &mut Shake256,
    s1_out: &mut [i16; N512],
    s2_out: &mut [i16; N512],
) -> bool {
    if validate_compact_leaves_ct(&sk.left_leaves).is_err()
        || validate_compact_leaves_ct(&sk.right_leaves).is_err()
    {
        zeroize_slice_i16(s1_out);
        zeroize_slice_i16(s2_out);
        return false;
    }
    let mut ws0 = ZeroizeArrayCFixQ64::<N512>::zeroed();
    let mut ws1 = ZeroizeArrayCFixQ64::<N512>::zeroed();
    let mut ws2 = ZeroizeArrayCFixQ64::<N512>::zeroed();
    match single_attempt_from_c_compact_3n::<N512, DEPTH512>(
        c,
        &sk.fft_f,
        &sk.fft_g,
        &sk.fft_big_f,
        &sk.fft_big_g,
        &sk.root_l10,
        &sk.left_l10,
        &sk.right_l10,
        &sk.left_leaves,
        &sk.right_leaves,
        prng,
        &mut ws0,
        &mut ws1,
        &mut ws2,
        s1_out,
        s2_out,
    ) {
        Ok(ok) => ok,
        Err(_) => {
            zeroize_slice_i16(s1_out);
            zeroize_slice_i16(s2_out);
            false
        }
    }
}

/// Executes a single constant-time Mode S1 streaming `sign_dyn` `FN-DSA-512` GPV sampling attempt
/// (`< 128 KiB` live stack, `0` expanded key, `dudect`-ready).
#[allow(clippy::too_many_arguments)]
pub fn sign_fndsa_512_dyn_single_attempt_ct(
    f: &[i8; N512],
    g: &[i8; N512],
    big_f: &[i8; N512],
    big_g: &[i8; N512],
    c: &[u16; N512],
    prng: &mut Shake256,
    s1_out: &mut [i16; N512],
    s2_out: &mut [i16; N512],
) -> bool {
    let mut buf0 = ZeroizeArrayCFixQ64::<N512>::zeroed();
    let mut buf1 = ZeroizeArrayCFixQ64::<N512>::zeroed();
    let mut scratch2n = ZeroizeArrayCFixQ64::<{ 2 * N512 }>::zeroed();
    let mut buf4 = ZeroizeArrayCFixQ64::<N512>::zeroed();
    match single_attempt_from_c_dyn_5n::<N512, DEPTH512, { 2 * N512 }>(
        c,
        f,
        g,
        big_f,
        big_g,
        INV_2SIGMA_SQ_512_Q64,
        prng,
        &mut buf0,
        &mut buf1,
        &mut scratch2n,
        &mut buf4,
        s1_out,
        s2_out,
    ) {
        Ok(ok) => ok,
        Err(_) => {
            zeroize_slice_i16(s1_out);
            zeroize_slice_i16(s2_out);
            false
        }
    }
}

/// Executes a single constant-time `FN-DSA-1024` GPV sampling attempt (`96 KiB` RAII-zeroized
/// stack workspace, zero variable-time unary encoding, `dudect`-ready).
pub fn sign_fndsa_1024_single_attempt_ct(
    sk: &ExpandedKey1024,
    c: &[u16; N1024],
    t0: &[CFixQ64; N1024],
    t1: &[CFixQ64; N1024],
    prng: &mut Shake256,
    s1_out: &mut [i16; N1024],
    s2_out: &mut [i16; N1024],
) -> bool {
    if validate_leaves_q64_ct(&sk.left_leaves).is_err()
        || validate_leaves_q64_ct(&sk.right_leaves).is_err()
    {
        zeroize_slice_i16(s1_out);
        zeroize_slice_i16(s2_out);
        return false;
    }
    let mut ws0 = ZeroizeArrayCFixQ64::<N1024>::zeroed();
    let mut ws1 = ZeroizeArrayCFixQ64::from_array(*t1);
    let mut ws2 = ZeroizeArrayCFixQ64::<N1024>::zeroed();

    if ff_sample_inplace_q64(
        &mut *ws1,
        &mut *ws2,
        DEPTH1024,
        DEPTH1024,
        0,
        &sk.right_l10,
        &sk.right_leaves,
        prng,
    )
    .is_err()
    {
        zeroize_slice_i16(s1_out);
        zeroize_slice_i16(s2_out);
        return false;
    }
    for i in 0..N1024 {
        let diff = t1[i].sub(ws1[i]);
        ws0[i] = t0[i].add(cmul_round_q64_64(diff, sk.root_l10[i]));
    }
    if ff_sample_inplace_q64(
        &mut *ws0,
        &mut *ws2,
        DEPTH1024,
        DEPTH1024,
        0,
        &sk.left_l10,
        &sk.left_leaves,
        prng,
    )
    .is_err()
    {
        zeroize_slice_i16(s1_out);
        zeroize_slice_i16(s2_out);
        return false;
    }

    let mut bad_i16: u64 = 0;
    for i in 0..N1024 {
        ws2[i] = cmul_round_q64_64(ws0[i], sk.fft_g[i])
            .add(cmul_round_q64_64(ws1[i], sk.fft_big_g[i]));
    }
    fft_inverse_generic::<N1024, DEPTH1024>(&mut ws2);
    for i in 0..N1024 {
        let v1 = (c[i] as i64).wrapping_sub(round_q64_to_i64(ws2[i].re));
        bad_i16 |= (v1.wrapping_add(32_768) as u64) >> 16;
        s1_out[i] = v1 as i16;
    }
    for i in 0..N1024 {
        ws2[i] = cmul_round_q64_64(ws0[i], sk.fft_f[i])
            .add(cmul_round_q64_64(ws1[i], sk.fft_big_f[i]));
    }
    fft_inverse_generic::<N1024, DEPTH1024>(&mut ws2);
    for i in 0..N1024 {
        let v2 = round_q64_to_i64(ws2[i].re);
        bad_i16 |= (v2.wrapping_add(32_768) as u64) >> 16;
        s2_out[i] = v2 as i16;
    }

    let ok_i16 = (black_box(bad_i16) == 0) as u8;
    let ok_norm = check_fips206_sig_norm(s1_out, s2_out, true) as u8;
    let ok_len = encoded_sig_fits_ct(s2_out, SIG_LEN_1024) as u8;
    black_box(ok_i16 & ok_norm & ok_len) == 1
}

/// Executes a single constant-time Mode C1 `CompactExpandedKey1024` GPV sampling attempt
/// (`dudect`-ready).
pub fn sign_fndsa_1024_compact_single_attempt_ct(
    sk: &CompactExpandedKey1024,
    c: &[u16; N1024],
    prng: &mut Shake256,
    s1_out: &mut [i16; N1024],
    s2_out: &mut [i16; N1024],
) -> bool {
    if validate_compact_leaves_ct(&sk.left_leaves).is_err()
        || validate_compact_leaves_ct(&sk.right_leaves).is_err()
    {
        zeroize_slice_i16(s1_out);
        zeroize_slice_i16(s2_out);
        return false;
    }
    let mut ws0 = ZeroizeArrayCFixQ64::<N1024>::zeroed();
    let mut ws1 = ZeroizeArrayCFixQ64::<N1024>::zeroed();
    let mut ws2 = ZeroizeArrayCFixQ64::<N1024>::zeroed();
    match single_attempt_from_c_compact_3n::<N1024, DEPTH1024>(
        c,
        &sk.fft_f,
        &sk.fft_g,
        &sk.fft_big_f,
        &sk.fft_big_g,
        &sk.root_l10,
        &sk.left_l10,
        &sk.right_l10,
        &sk.left_leaves,
        &sk.right_leaves,
        prng,
        &mut ws0,
        &mut ws1,
        &mut ws2,
        s1_out,
        s2_out,
    ) {
        Ok(ok) => ok,
        Err(_) => {
            zeroize_slice_i16(s1_out);
            zeroize_slice_i16(s2_out);
            false
        }
    }
}

/// Executes a single constant-time Mode S1 streaming `sign_dyn` `FN-DSA-1024` GPV sampling attempt
/// (`< 256 KiB` live stack, `0` expanded key, `dudect`-ready).
#[allow(clippy::too_many_arguments)]
pub fn sign_fndsa_1024_dyn_single_attempt_ct(
    f: &[i8; N1024],
    g: &[i8; N1024],
    big_f: &[i8; N1024],
    big_g: &[i8; N1024],
    c: &[u16; N1024],
    prng: &mut Shake256,
    s1_out: &mut [i16; N1024],
    s2_out: &mut [i16; N1024],
) -> bool {
    let mut buf0 = ZeroizeArrayCFixQ64::<N1024>::zeroed();
    let mut buf1 = ZeroizeArrayCFixQ64::<N1024>::zeroed();
    let mut scratch2n = ZeroizeArrayCFixQ64::<{ 2 * N1024 }>::zeroed();
    let mut buf4 = ZeroizeArrayCFixQ64::<N1024>::zeroed();
    match single_attempt_from_c_dyn_5n::<N1024, DEPTH1024, { 2 * N1024 }>(
        c,
        f,
        g,
        big_f,
        big_g,
        INV_2SIGMA_SQ_1024_Q64,
        prng,
        &mut buf0,
        &mut buf1,
        &mut scratch2n,
        &mut buf4,
        s1_out,
        s2_out,
    ) {
        Ok(ok) => ok,
        Err(_) => {
            zeroize_slice_i16(s1_out);
            zeroize_slice_i16(s2_out);
            false
        }
    }
}

#[inline]
fn hash_to_point_round3_dispatch<const N: usize>(
    nonce: &[u8; NONCE_LEN],
    msg: &[u8],
    c_out: &mut [u16; N],
) {
    let zero_hpk = [0_u8; HPK_LEN];
    if N == N512 {
        let c512: &mut [u16; N512] = c_out.as_mut_slice().try_into().unwrap();
        let _ = hash_to_point_512_with_context(
            SigningProfile::FalconRound3,
            nonce,
            &zero_hpk,
            &[],
            msg,
            c512,
        );
    } else {
        let c1024: &mut [u16; N1024] = c_out.as_mut_slice().try_into().unwrap();
        let _ = hash_to_point_1024_with_context(
            SigningProfile::FalconRound3,
            nonce,
            &zero_hpk,
            &[],
            msg,
            c1024,
        );
    }
}

/// Validates encoded FIPS 206 public key length, header byte (`0x09`/`0x0A`), and canonical
/// `h[i] < 12289` coefficients before hashing `hpk = SHAKE256(pk, 64)` in `DraftFips206` signing.
fn validate_draft_pk<const N: usize>(pk: &[u8]) -> Result<(), SignError> {
    if N == N512 {
        let mut h = ZeroizeArrayU16::<N512>::zeroed();
        decode_public_key_512(pk, &mut h).map_err(|_| SignError::InvalidPublicKey)
    } else {
        let mut h = ZeroizeArrayU16::<N1024>::zeroed();
        decode_public_key_1024(pk, &mut h).map_err(|_| SignError::InvalidPublicKey)
    }
}

#[allow(clippy::too_many_arguments)]
fn sign_expanded_generic<const N: usize, const K: usize, const SIG_LEN: usize>(
    profile: SigningProfile,
    param_tag: u8,
    sig_header: u8,
    fft_f: &[CFixQ64; N],
    fft_g: &[CFixQ64; N],
    fft_big_f: &[CFixQ64; N],
    fft_big_g: &[CFixQ64; N],
    root_l10: &[CFixQ64; N],
    left_l10: &[CFixQ64],
    right_l10: &[CFixQ64],
    left_leaves: &[LeafParam; N],
    right_leaves: &[LeafParam; N],
    pk: &[u8],
    seed: &[u8],
    ctx: &[u8],
    msg: &[u8],
    out_sig: &mut [u8; SIG_LEN],
) -> Result<u32, SignError> {
    if ctx.len() > MAX_CONTEXT_LEN {
        return Err(SignError::InvalidContextLength);
    }
    if profile == SigningProfile::FalconRound3 && !ctx.is_empty() {
        return Err(SignError::InvalidContextLength);
    }
    let mut nonce = ZeroizeArrayU8::<NONCE_LEN>::zeroed();
    let mut hpk = ZeroizeArrayU8::<HPK_LEN>::zeroed();
    let mut mu = ZeroizeArrayU8::<MU_LEN>::zeroed();
    let mut c = ZeroizeArrayU16::<N>::zeroed();
    let mut ws0 = ZeroizeArrayCFixQ64::<N>::zeroed();
    let mut ws1 = ZeroizeArrayCFixQ64::<N>::zeroed();
    let mut ws2 = ZeroizeArrayCFixQ64::<N>::zeroed();
    let mut s1 = ZeroizeArrayI16::<N>::zeroed();
    let mut s2 = ZeroizeArrayI16::<N>::zeroed();

    if profile == SigningProfile::DraftFips206 {
        validate_draft_pk::<N>(pk)?;
        validate_leaves_q64_ct(left_leaves)?;
        validate_leaves_q64_ct(right_leaves)?;
        compute_hpk_shake256(pk, &mut hpk);
        if !compute_mu_shake256(&hpk, ctx, msg, &mut mu) {
            return Err(SignError::InvalidContextLength);
        }
    } else {
        validate_leaves_q64_ct(left_leaves)?;
        validate_leaves_q64_ct(right_leaves)?;
        derive_deterministic_nonce(param_tag, seed, msg, &mut nonce);
        hash_to_point_round3_dispatch::<N>(&nonce, msg, &mut c);
    }

    let mut round3_prng = if profile == SigningProfile::FalconRound3 {
        init_sampling_prng(param_tag, &nonce, seed, msg)
    } else {
        Shake256::new()
    };

    for attempt in 1..=MAX_SIGN_ATTEMPTS {
        let mut draft_prng;
        let prng_ref: &mut Shake256 = if profile == SigningProfile::DraftFips206 {
            derive_draft_fips206_nonce(param_tag, attempt, &hpk, &mu, seed, &mut nonce);
            hash_to_point_from_mu(&nonce, &mu, &mut *c);
            draft_prng = init_draft_fips206_prng(param_tag, attempt, &nonce, &hpk, &mu, seed);
            &mut draft_prng
        } else {
            &mut round3_prng
        };

        if !single_attempt_from_c_expanded_3n::<N, K>(
            &c,
            fft_f,
            fft_g,
            fft_big_f,
            fft_big_g,
            root_l10,
            left_l10,
            right_l10,
            left_leaves,
            right_leaves,
            prng_ref,
            &mut ws0,
            &mut ws1,
            &mut ws2,
            &mut s1,
            &mut s2,
        )? {
            continue;
        }
        match encode_sig_generic(sig_header, &nonce, &s2, out_sig) {
            Ok(()) => return Ok(attempt),
            Err(CodecError::BufferOverflow) => continue,
            Err(e) => return Err(SignError::Codec(e)),
        }
    }
    Err(SignError::RejectionBudgetExhausted)
}

#[allow(clippy::too_many_arguments)]
fn sign_compact_generic<const N: usize, const K: usize, const SIG_LEN: usize>(
    profile: SigningProfile,
    param_tag: u8,
    sig_header: u8,
    fft_f: &[CFixQ32_64; N],
    fft_g: &[CFixQ32_64; N],
    fft_big_f: &[CFixQ32_64; N],
    fft_big_g: &[CFixQ32_64; N],
    root_l10: &[CFixQ32_64; N],
    left_l10: &[CFixQ2_62],
    right_l10: &[CFixQ2_62],
    left_leaves: &[CompactLeafQ0_64; N],
    right_leaves: &[CompactLeafQ0_64; N],
    pk: &[u8],
    seed: &[u8],
    ctx: &[u8],
    msg: &[u8],
    out_sig: &mut [u8; SIG_LEN],
) -> Result<u32, SignError> {
    if ctx.len() > MAX_CONTEXT_LEN {
        return Err(SignError::InvalidContextLength);
    }
    if profile == SigningProfile::FalconRound3 && !ctx.is_empty() {
        return Err(SignError::InvalidContextLength);
    }
    let mut nonce = ZeroizeArrayU8::<NONCE_LEN>::zeroed();
    let mut hpk = ZeroizeArrayU8::<HPK_LEN>::zeroed();
    let mut mu = ZeroizeArrayU8::<MU_LEN>::zeroed();
    let mut c = ZeroizeArrayU16::<N>::zeroed();
    let mut ws0 = ZeroizeArrayCFixQ64::<N>::zeroed();
    let mut ws1 = ZeroizeArrayCFixQ64::<N>::zeroed();
    let mut ws2 = ZeroizeArrayCFixQ64::<N>::zeroed();
    let mut s1 = ZeroizeArrayI16::<N>::zeroed();
    let mut s2 = ZeroizeArrayI16::<N>::zeroed();

    if profile == SigningProfile::DraftFips206 {
        validate_draft_pk::<N>(pk)?;
        validate_compact_leaves_ct(left_leaves)?;
        validate_compact_leaves_ct(right_leaves)?;
        compute_hpk_shake256(pk, &mut hpk);
        if !compute_mu_shake256(&hpk, ctx, msg, &mut mu) {
            return Err(SignError::InvalidContextLength);
        }
    } else {
        validate_compact_leaves_ct(left_leaves)?;
        validate_compact_leaves_ct(right_leaves)?;
        derive_deterministic_nonce(param_tag, seed, msg, &mut nonce);
        hash_to_point_round3_dispatch::<N>(&nonce, msg, &mut c);
    }

    let mut round3_prng = if profile == SigningProfile::FalconRound3 {
        init_sampling_prng(param_tag, &nonce, seed, msg)
    } else {
        Shake256::new()
    };

    for attempt in 1..=MAX_SIGN_ATTEMPTS {
        let mut draft_prng;
        let prng_ref: &mut Shake256 = if profile == SigningProfile::DraftFips206 {
            derive_draft_fips206_nonce(param_tag, attempt, &hpk, &mu, seed, &mut nonce);
            hash_to_point_from_mu(&nonce, &mu, &mut *c);
            draft_prng = init_draft_fips206_prng(param_tag, attempt, &nonce, &hpk, &mu, seed);
            &mut draft_prng
        } else {
            &mut round3_prng
        };

        if !single_attempt_from_c_compact_3n::<N, K>(
            &c,
            fft_f,
            fft_g,
            fft_big_f,
            fft_big_g,
            root_l10,
            left_l10,
            right_l10,
            left_leaves,
            right_leaves,
            prng_ref,
            &mut ws0,
            &mut ws1,
            &mut ws2,
            &mut s1,
            &mut s2,
        )? {
            continue;
        }
        match encode_sig_generic(sig_header, &nonce, &s2, out_sig) {
            Ok(()) => return Ok(attempt),
            Err(CodecError::BufferOverflow) => continue,
            Err(e) => return Err(SignError::Codec(e)),
        }
    }
    Err(SignError::RejectionBudgetExhausted)
}

#[allow(clippy::too_many_arguments)]
fn sign_dyn_generic<const N: usize, const K: usize, const N2: usize, const SIG_LEN: usize>(
    profile: SigningProfile,
    param_tag: u8,
    sig_header: u8,
    inv_2sigma_sq: Q64_64,
    f: &[i8; N],
    g: &[i8; N],
    big_f: &[i8; N],
    big_g: &[i8; N],
    pk: &[u8],
    seed: &[u8],
    ctx: &[u8],
    msg: &[u8],
    out_sig: &mut [u8; SIG_LEN],
) -> Result<u32, SignError> {
    if ctx.len() > MAX_CONTEXT_LEN {
        return Err(SignError::InvalidContextLength);
    }
    if profile == SigningProfile::FalconRound3 && !ctx.is_empty() {
        return Err(SignError::InvalidContextLength);
    }
    let mut nonce = ZeroizeArrayU8::<NONCE_LEN>::zeroed();
    let mut hpk = ZeroizeArrayU8::<HPK_LEN>::zeroed();
    let mut mu = ZeroizeArrayU8::<MU_LEN>::zeroed();
    let mut c = ZeroizeArrayU16::<N>::zeroed();
    let mut buf0 = ZeroizeArrayCFixQ64::<N>::zeroed();
    let mut buf1 = ZeroizeArrayCFixQ64::<N>::zeroed();
    let mut scratch2n = ZeroizeArrayCFixQ64::<N2>::zeroed();
    let mut buf4 = ZeroizeArrayCFixQ64::<N>::zeroed();
    let mut s1 = ZeroizeArrayI16::<N>::zeroed();
    let mut s2 = ZeroizeArrayI16::<N>::zeroed();

    if profile == SigningProfile::DraftFips206 {
        validate_draft_pk::<N>(pk)?;
        compute_hpk_shake256(pk, &mut hpk);
        if !compute_mu_shake256(&hpk, ctx, msg, &mut mu) {
            return Err(SignError::InvalidContextLength);
        }
    } else {
        derive_deterministic_nonce(param_tag, seed, msg, &mut nonce);
        hash_to_point_round3_dispatch::<N>(&nonce, msg, &mut c);
    }

    let mut round3_prng = if profile == SigningProfile::FalconRound3 {
        init_sampling_prng(param_tag, &nonce, seed, msg)
    } else {
        Shake256::new()
    };

    for attempt in 1..=MAX_SIGN_ATTEMPTS {
        let mut draft_prng;
        let prng_ref: &mut Shake256 = if profile == SigningProfile::DraftFips206 {
            derive_draft_fips206_nonce(param_tag, attempt, &hpk, &mu, seed, &mut nonce);
            hash_to_point_from_mu(&nonce, &mu, &mut *c);
            draft_prng = init_draft_fips206_prng(param_tag, attempt, &nonce, &hpk, &mu, seed);
            &mut draft_prng
        } else {
            &mut round3_prng
        };

        if !single_attempt_from_c_dyn_5n::<N, K, N2>(
            &c,
            f,
            g,
            big_f,
            big_g,
            inv_2sigma_sq,
            prng_ref,
            &mut buf0,
            &mut buf1,
            &mut scratch2n,
            &mut buf4,
            &mut s1,
            &mut s2,
        )? {
            continue;
        }
        match encode_sig_generic(sig_header, &nonce, &s2, out_sig) {
            Ok(()) => return Ok(attempt),
            Err(CodecError::BufferOverflow) => continue,
            Err(e) => return Err(SignError::Codec(e)),
        }
    }
    Err(SignError::RejectionBudgetExhausted)
}

/// Deterministic zero-float `FN-DSA-512` signing (`FalconRound3` profile, `666`-byte signature).
pub fn sign_fndsa_512_deterministic(
    sk: &ExpandedKey512,
    seed: &[u8],
    msg: &[u8],
    out_sig: &mut [u8; SIG_LEN_512],
) -> Result<u32, SignError> {
    sign_fndsa_512_with_context(
        SigningProfile::FalconRound3,
        sk,
        &[],
        seed,
        &[],
        msg,
        out_sig,
    )
}

/// Dual-profile deterministic zero-float `FN-DSA-512` signing with explicit FIPS 206 `ctx`.
/// Rejects `ctx.len() > 255` with `SignError::InvalidContextLength`.
pub fn sign_fndsa_512_with_context(
    profile: SigningProfile,
    sk: &ExpandedKey512,
    pk: &[u8],
    seed: &[u8],
    ctx: &[u8],
    msg: &[u8],
    out_sig: &mut [u8; SIG_LEN_512],
) -> Result<u32, SignError> {
    sign_expanded_generic::<N512, DEPTH512, SIG_LEN_512>(
        profile,
        0x09,
        SIG_HEADER_512,
        &sk.fft_f,
        &sk.fft_g,
        &sk.fft_big_f,
        &sk.fft_big_g,
        &sk.root_l10,
        &sk.left_l10,
        &sk.right_l10,
        &sk.left_leaves,
        &sk.right_leaves,
        pk,
        seed,
        ctx,
        msg,
        out_sig,
    )
}

/// Dual-profile deterministic zero-float `FN-DSA-512` signing (`ctx = &[]` pure-mode default).
pub fn sign_fndsa_512_with_profile(
    profile: SigningProfile,
    sk: &ExpandedKey512,
    pk: &[u8],
    seed: &[u8],
    msg: &[u8],
    out_sig: &mut [u8; SIG_LEN_512],
) -> Result<u32, SignError> {
    sign_fndsa_512_with_context(profile, sk, pk, seed, &[], msg, out_sig)
}

/// Deterministic zero-float `FN-DSA-1024` signing (`FalconRound3` profile, `1,280`-byte signature).
pub fn sign_fndsa_1024_deterministic(
    sk: &ExpandedKey1024,
    seed: &[u8],
    msg: &[u8],
    out_sig: &mut [u8; SIG_LEN_1024],
) -> Result<u32, SignError> {
    sign_fndsa_1024_with_context(
        SigningProfile::FalconRound3,
        sk,
        &[],
        seed,
        &[],
        msg,
        out_sig,
    )
}

/// Dual-profile deterministic zero-float `FN-DSA-1024` signing with explicit FIPS 206 `ctx`.
/// Rejects `ctx.len() > 255` with `SignError::InvalidContextLength`.
pub fn sign_fndsa_1024_with_context(
    profile: SigningProfile,
    sk: &ExpandedKey1024,
    pk: &[u8],
    seed: &[u8],
    ctx: &[u8],
    msg: &[u8],
    out_sig: &mut [u8; SIG_LEN_1024],
) -> Result<u32, SignError> {
    sign_expanded_generic::<N1024, DEPTH1024, SIG_LEN_1024>(
        profile,
        0x0A,
        SIG_HEADER_1024,
        &sk.fft_f,
        &sk.fft_g,
        &sk.fft_big_f,
        &sk.fft_big_g,
        &sk.root_l10,
        &sk.left_l10,
        &sk.right_l10,
        &sk.left_leaves,
        &sk.right_leaves,
        pk,
        seed,
        ctx,
        msg,
        out_sig,
    )
}

/// Dual-profile deterministic zero-float `FN-DSA-1024` signing (`ctx = &[]` pure-mode default).
pub fn sign_fndsa_1024_with_profile(
    profile: SigningProfile,
    sk: &ExpandedKey1024,
    pk: &[u8],
    seed: &[u8],
    msg: &[u8],
    out_sig: &mut [u8; SIG_LEN_1024],
) -> Result<u32, SignError> {
    sign_fndsa_1024_with_context(profile, sk, pk, seed, &[], msg, out_sig)
}

/// Mode C1 compact `FN-DSA-512` signing with explicit FIPS 206 `ctx`.
pub fn sign_fndsa_512_compact_with_context(
    profile: SigningProfile,
    sk: &CompactExpandedKey512,
    pk: &[u8],
    seed: &[u8],
    ctx: &[u8],
    msg: &[u8],
    out_sig: &mut [u8; SIG_LEN_512],
) -> Result<u32, SignError> {
    sign_compact_generic::<N512, DEPTH512, SIG_LEN_512>(
        profile,
        0x09,
        SIG_HEADER_512,
        &sk.fft_f,
        &sk.fft_g,
        &sk.fft_big_f,
        &sk.fft_big_g,
        &sk.root_l10,
        &sk.left_l10,
        &sk.right_l10,
        &sk.left_leaves,
        &sk.right_leaves,
        pk,
        seed,
        ctx,
        msg,
        out_sig,
    )
}

/// Mode C1 compact `FN-DSA-512` signing (`151,552 B` key + `52,224 B` stack `< 256 KiB` total RAM).
pub fn sign_fndsa_512_compact(
    profile: SigningProfile,
    sk: &CompactExpandedKey512,
    pk: &[u8],
    seed: &[u8],
    msg: &[u8],
    out_sig: &mut [u8; SIG_LEN_512],
) -> Result<u32, SignError> {
    sign_fndsa_512_compact_with_context(profile, sk, pk, seed, &[], msg, out_sig)
}

/// Deterministic Mode C1 compact `FN-DSA-512` signing (`FalconRound3` profile, `666`-byte signature).
pub fn sign_fndsa_512_compact_deterministic(
    sk: &CompactExpandedKey512,
    seed: &[u8],
    msg: &[u8],
    out_sig: &mut [u8; SIG_LEN_512],
) -> Result<u32, SignError> {
    sign_fndsa_512_compact(SigningProfile::FalconRound3, sk, &[], seed, msg, out_sig)
}

/// Mode C1 compact `FN-DSA-1024` signing with explicit FIPS 206 `ctx`.
pub fn sign_fndsa_1024_compact_with_context(
    profile: SigningProfile,
    sk: &CompactExpandedKey1024,
    pk: &[u8],
    seed: &[u8],
    ctx: &[u8],
    msg: &[u8],
    out_sig: &mut [u8; SIG_LEN_1024],
) -> Result<u32, SignError> {
    sign_compact_generic::<N1024, DEPTH1024, SIG_LEN_1024>(
        profile,
        0x0A,
        SIG_HEADER_1024,
        &sk.fft_f,
        &sk.fft_g,
        &sk.fft_big_f,
        &sk.fft_big_g,
        &sk.root_l10,
        &sk.left_l10,
        &sk.right_l10,
        &sk.left_leaves,
        &sk.right_leaves,
        pk,
        seed,
        ctx,
        msg,
        out_sig,
    )
}

/// Mode C1 compact `FN-DSA-1024` signing (`319,488 B` key + `104,448 B` stack).
pub fn sign_fndsa_1024_compact(
    profile: SigningProfile,
    sk: &CompactExpandedKey1024,
    pk: &[u8],
    seed: &[u8],
    msg: &[u8],
    out_sig: &mut [u8; SIG_LEN_1024],
) -> Result<u32, SignError> {
    sign_fndsa_1024_compact_with_context(profile, sk, pk, seed, &[], msg, out_sig)
}

/// Deterministic Mode C1 compact `FN-DSA-1024` signing (`FalconRound3` profile, `1,280`-byte signature).
pub fn sign_fndsa_1024_compact_deterministic(
    sk: &CompactExpandedKey1024,
    seed: &[u8],
    msg: &[u8],
    out_sig: &mut [u8; SIG_LEN_1024],
) -> Result<u32, SignError> {
    sign_fndsa_1024_compact(SigningProfile::FalconRound3, sk, &[], seed, msg, out_sig)
}

/// Mode S1 Cortex-M4 streaming `FN-DSA-512` signing with explicit FIPS 206 `ctx`.
#[allow(clippy::too_many_arguments)]
pub fn sign_fndsa_512_dyn_with_context(
    profile: SigningProfile,
    f: &[i8; N512],
    g: &[i8; N512],
    big_f: &[i8; N512],
    big_g: &[i8; N512],
    pk: &[u8],
    seed: &[u8],
    ctx: &[u8],
    msg: &[u8],
    out_sig: &mut [u8; SIG_LEN_512],
) -> Result<u32, SignError> {
    sign_dyn_generic::<N512, DEPTH512, { 2 * N512 }, SIG_LEN_512>(
        profile,
        0x09,
        SIG_HEADER_512,
        INV_2SIGMA_SQ_512_Q64,
        f,
        g,
        big_f,
        big_g,
        pk,
        seed,
        ctx,
        msg,
        out_sig,
    )
}

/// Mode S1 Cortex-M4 streaming `FN-DSA-512` signing directly from the 2 KiB NTRU `[i8; 512]` basis
/// (`< 128 KiB` total live stack RAM, `0` expanded key, 0-ULP bit-identical to Fast Mode!).
#[allow(clippy::too_many_arguments)]
pub fn sign_fndsa_512_dyn(
    profile: SigningProfile,
    f: &[i8; N512],
    g: &[i8; N512],
    big_f: &[i8; N512],
    big_g: &[i8; N512],
    pk: &[u8],
    seed: &[u8],
    msg: &[u8],
    out_sig: &mut [u8; SIG_LEN_512],
) -> Result<u32, SignError> {
    sign_fndsa_512_dyn_with_context(profile, f, g, big_f, big_g, pk, seed, &[], msg, out_sig)
}

/// Mode S1 Cortex-M4 streaming `FN-DSA-1024` signing with explicit FIPS 206 `ctx`.
#[allow(clippy::too_many_arguments)]
pub fn sign_fndsa_1024_dyn_with_context(
    profile: SigningProfile,
    f: &[i8; N1024],
    g: &[i8; N1024],
    big_f: &[i8; N1024],
    big_g: &[i8; N1024],
    pk: &[u8],
    seed: &[u8],
    ctx: &[u8],
    msg: &[u8],
    out_sig: &mut [u8; SIG_LEN_1024],
) -> Result<u32, SignError> {
    sign_dyn_generic::<N1024, DEPTH1024, { 2 * N1024 }, SIG_LEN_1024>(
        profile,
        0x0A,
        SIG_HEADER_1024,
        INV_2SIGMA_SQ_1024_Q64,
        f,
        g,
        big_f,
        big_g,
        pk,
        seed,
        ctx,
        msg,
        out_sig,
    )
}

/// Mode S1 Cortex-M4 streaming `FN-DSA-1024` signing directly from the 4 KiB NTRU `[i8; 1024]` basis
/// (`< 256 KiB` total live stack RAM, `0` expanded key, 0-ULP bit-identical to Fast Mode!).
#[allow(clippy::too_many_arguments)]
pub fn sign_fndsa_1024_dyn(
    profile: SigningProfile,
    f: &[i8; N1024],
    g: &[i8; N1024],
    big_f: &[i8; N1024],
    big_g: &[i8; N1024],
    pk: &[u8],
    seed: &[u8],
    msg: &[u8],
    out_sig: &mut [u8; SIG_LEN_1024],
) -> Result<u32, SignError> {
    sign_fndsa_1024_dyn_with_context(profile, f, g, big_f, big_g, pk, seed, &[], msg, out_sig)
}

/// NTRU-basis-validated Mode S1 streaming `FN-DSA-512` signing with explicit FIPS 206 `ctx`,
/// enforcing `f * G - g * F == 12289` (`SignError::InvalidKeyBasis`) before GPV sampling and
/// scrubbing `out_sig` on failure.
#[allow(clippy::too_many_arguments)]
pub fn sign_fndsa_512_dyn_validated(
    profile: SigningProfile,
    f: &[i8; N512],
    g: &[i8; N512],
    big_f: &[i8; N512],
    big_g: &[i8; N512],
    pk: &[u8],
    seed: &[u8],
    ctx: &[u8],
    msg: &[u8],
    out_sig: &mut [u8; SIG_LEN_512],
) -> Result<u32, SignError> {
    if let Err(err) = validate_ntru_basis_ct(f, g, big_f, big_g) {
        crate::zeroize_ct::zeroize_slice_u8(out_sig);
        return Err(err);
    }
    let res = sign_fndsa_512_dyn_with_context(profile, f, g, big_f, big_g, pk, seed, ctx, msg, out_sig);
    if res.is_err() {
        crate::zeroize_ct::zeroize_slice_u8(out_sig);
    }
    res
}

/// NTRU-basis-validated Mode S1 streaming `FN-DSA-1024` signing with explicit FIPS 206 `ctx`,
/// enforcing `f * G - g * F == 12289` (`SignError::InvalidKeyBasis`) before GPV sampling and
/// scrubbing `out_sig` on failure.
#[allow(clippy::too_many_arguments)]
pub fn sign_fndsa_1024_dyn_validated(
    profile: SigningProfile,
    f: &[i8; N1024],
    g: &[i8; N1024],
    big_f: &[i8; N1024],
    big_g: &[i8; N1024],
    pk: &[u8],
    seed: &[u8],
    ctx: &[u8],
    msg: &[u8],
    out_sig: &mut [u8; SIG_LEN_1024],
) -> Result<u32, SignError> {
    if let Err(err) = validate_ntru_basis_ct(f, g, big_f, big_g) {
        crate::zeroize_ct::zeroize_slice_u8(out_sig);
        return Err(err);
    }
    let res = sign_fndsa_1024_dyn_with_context(profile, f, g, big_f, big_g, pk, seed, ctx, msg, out_sig);
    if res.is_err() {
        crate::zeroize_ct::zeroize_slice_u8(out_sig);
    }
    res
}

#[inline]
const fn center_diff_mod_q(c_i: u16, s2h_i: u16) -> i16 {
    let q = Q_MOD as i32;
    let mut d = (c_i as i32) - (s2h_i as i32);
    if d < 0 {
        d += q;
    }
    if d > (q / 2) {
        (d - q) as i16
    } else {
        d as i16
    }
}

#[inline]
fn check_verify_policy(policy: VerifyBoundsPolicy, s1: &[i16], s2: &[i16], is_1024: bool) -> bool {
    match policy {
        VerifyBoundsPolicy::Strict840 => check_fips206_sig_norm(s1, s2, is_1024),
        VerifyBoundsPolicy::Decoupled2047 => check_fips206_verify_norm(s1, s2, is_1024),
    }
}

/// Checked pure-integer `FN-DSA-512` verification on decoded `h` and `666`-byte `sig`,
/// surfacing typed `SignError::InvalidContextLength`, `SignError::InvalidPublicKey`, and
/// `SignError::Codec(CodecError)` on malformed wire signatures.
pub fn verify_fndsa_512_h_checked(
    profile: SigningProfile,
    policy: VerifyBoundsPolicy,
    h: &[u16; N512],
    hpk: &[u8; HPK_LEN],
    ctx: &[u8],
    msg: &[u8],
    sig: &[u8],
) -> Result<bool, SignError> {
    if ctx.len() > MAX_CONTEXT_LEN {
        return Err(SignError::InvalidContextLength);
    }
    if profile == SigningProfile::FalconRound3 && !ctx.is_empty() {
        return Err(SignError::InvalidContextLength);
    }
    for &hi in h {
        if hi >= (Q_MOD as u16) {
            return Err(SignError::InvalidPublicKey);
        }
    }
    let mut nonce = [0_u8; NONCE_LEN];
    let mut s2 = [0_i16; N512];
    decode_signature_512(sig, &mut nonce, &mut s2).map_err(SignError::Codec)?;

    let mut c = [0_u16; N512];
    if !hash_to_point_512_with_context(profile, &nonce, hpk, ctx, msg, &mut c) {
        return Err(SignError::InvalidContextLength);
    }

    let mut s2h = [0_u16; N512];
    poly_mul_i16_u16_mod_q_512(&s2, h, &mut s2h);

    let mut s1 = [0_i16; N512];
    for i in 0..N512 {
        s1[i] = center_diff_mod_q(c[i], s2h[i]);
    }
    Ok(check_verify_policy(policy, &s1, &s2, false))
}

/// Pure-integer `FN-DSA-512` verification on decoded `h` and `666`-byte `sig` with explicit
/// `SigningProfile`, `VerifyBoundsPolicy`, and FIPS 206 context string `ctx`.
pub fn verify_fndsa_512_h_with_policy(
    profile: SigningProfile,
    policy: VerifyBoundsPolicy,
    h: &[u16; N512],
    hpk: &[u8; HPK_LEN],
    ctx: &[u8],
    msg: &[u8],
    sig: &[u8],
) -> bool {
    verify_fndsa_512_h_checked(profile, policy, h, hpk, ctx, msg, sig).unwrap_or(false)
}

/// Pure-integer `FN-DSA-512` verification on decoded `h` with explicit `ctx` and profile-bound
/// default `VerifyBoundsPolicy` (`Decoupled2047` for both `FalconRound3` and `DraftFips206`).
pub fn verify_fndsa_512_h_with_context(
    profile: SigningProfile,
    h: &[u16; N512],
    hpk: &[u8; HPK_LEN],
    ctx: &[u8],
    msg: &[u8],
    sig: &[u8],
) -> bool {
    verify_fndsa_512_h_with_policy(
        profile,
        VerifyBoundsPolicy::default_for_profile(profile),
        h,
        hpk,
        ctx,
        msg,
        sig,
    )
}

/// Pure-integer `FN-DSA-512` verification on decoded `h` and `666`-byte `sig` under `profile`
/// (`ctx = &[]` and profile-bound default `VerifyBoundsPolicy`).
pub fn verify_fndsa_512_h_with_profile(
    profile: SigningProfile,
    h: &[u16; N512],
    hpk: &[u8; HPK_LEN],
    msg: &[u8],
    sig: &[u8],
) -> bool {
    verify_fndsa_512_h_with_context(profile, h, hpk, &[], msg, sig)
}

/// Pure-integer `FN-DSA-512` verification on decoded public key `h` (`FalconRound3` framing).
pub fn verify_fndsa_512_h(h: &[u16; N512], msg: &[u8], sig: &[u8]) -> bool {
    let zero_hpk = [0_u8; HPK_LEN];
    verify_fndsa_512_h_with_profile(SigningProfile::FalconRound3, h, &zero_hpk, msg, sig)
}

/// Checked pure-integer dual-profile `FN-DSA-512` verification on `897`-byte `pk` and `666`-byte `sig`,
/// surfacing `SignError::InvalidContextLength`, `SignError::InvalidPublicKey`, and `SignError::Codec`.
pub fn verify_fndsa_512_checked(
    profile: SigningProfile,
    policy: VerifyBoundsPolicy,
    pk: &[u8],
    ctx: &[u8],
    msg: &[u8],
    sig: &[u8],
) -> Result<bool, SignError> {
    if ctx.len() > MAX_CONTEXT_LEN {
        return Err(SignError::InvalidContextLength);
    }
    if profile == SigningProfile::FalconRound3 && !ctx.is_empty() {
        return Err(SignError::InvalidContextLength);
    }
    let mut h = [0_u16; N512];
    decode_public_key_512(pk, &mut h).map_err(|_| SignError::InvalidPublicKey)?;
    let mut hpk = [0_u8; HPK_LEN];
    if profile == SigningProfile::DraftFips206 {
        compute_hpk_shake256(pk, &mut hpk);
    }
    verify_fndsa_512_h_checked(profile, policy, &h, &hpk, ctx, msg, sig)
}

/// Pure-integer dual-profile `FN-DSA-512` verification on `897`-byte `pk` with explicit
/// `VerifyBoundsPolicy` and FIPS 206 context string `ctx`.
pub fn verify_fndsa_512_with_policy(
    profile: SigningProfile,
    policy: VerifyBoundsPolicy,
    pk: &[u8],
    ctx: &[u8],
    msg: &[u8],
    sig: &[u8],
) -> bool {
    verify_fndsa_512_checked(profile, policy, pk, ctx, msg, sig).unwrap_or(false)
}

/// Pure-integer dual-profile `FN-DSA-512` verification on `897`-byte `pk` with explicit `ctx`.
pub fn verify_fndsa_512_with_context(
    profile: SigningProfile,
    pk: &[u8],
    ctx: &[u8],
    msg: &[u8],
    sig: &[u8],
) -> bool {
    verify_fndsa_512_with_policy(
        profile,
        VerifyBoundsPolicy::default_for_profile(profile),
        pk,
        ctx,
        msg,
        sig,
    )
}

/// Pure-integer dual-profile `FN-DSA-512` verification on `897`-byte `pk` and `666`-byte `sig`.
pub fn verify_fndsa_512_with_profile(
    profile: SigningProfile,
    pk: &[u8],
    msg: &[u8],
    sig: &[u8],
) -> bool {
    verify_fndsa_512_with_context(profile, pk, &[], msg, sig)
}

/// Pure-integer `FN-DSA-512` verification on `897`-byte `pk` (`FalconRound3` framing).
pub fn verify_fndsa_512(pk: &[u8], msg: &[u8], sig: &[u8]) -> bool {
    verify_fndsa_512_with_profile(SigningProfile::FalconRound3, pk, msg, sig)
}

/// Checked pure-integer `FN-DSA-1024` verification on decoded `h` and `1,280`-byte `sig`,
/// surfacing typed `SignError::InvalidContextLength`, `SignError::InvalidPublicKey`, and
/// `SignError::Codec(CodecError)` on malformed wire signatures.
pub fn verify_fndsa_1024_h_checked(
    profile: SigningProfile,
    policy: VerifyBoundsPolicy,
    h: &[u16; N1024],
    hpk: &[u8; HPK_LEN],
    ctx: &[u8],
    msg: &[u8],
    sig: &[u8],
) -> Result<bool, SignError> {
    if ctx.len() > MAX_CONTEXT_LEN {
        return Err(SignError::InvalidContextLength);
    }
    if profile == SigningProfile::FalconRound3 && !ctx.is_empty() {
        return Err(SignError::InvalidContextLength);
    }
    for &hi in h {
        if hi >= (Q_MOD as u16) {
            return Err(SignError::InvalidPublicKey);
        }
    }
    let mut nonce = [0_u8; NONCE_LEN];
    let mut s2 = [0_i16; N1024];
    decode_signature_1024(sig, &mut nonce, &mut s2).map_err(SignError::Codec)?;

    let mut c = [0_u16; N1024];
    if !hash_to_point_1024_with_context(profile, &nonce, hpk, ctx, msg, &mut c) {
        return Err(SignError::InvalidContextLength);
    }

    let mut s2h = [0_u16; N1024];
    poly_mul_i16_u16_mod_q_1024(&s2, h, &mut s2h);

    let mut s1 = [0_i16; N1024];
    for i in 0..N1024 {
        s1[i] = center_diff_mod_q(c[i], s2h[i]);
    }
    Ok(check_verify_policy(policy, &s1, &s2, true))
}

/// Pure-integer `FN-DSA-1024` verification on decoded `h` and `1,280`-byte `sig` with explicit
/// `SigningProfile`, `VerifyBoundsPolicy`, and FIPS 206 context string `ctx`.
pub fn verify_fndsa_1024_h_with_policy(
    profile: SigningProfile,
    policy: VerifyBoundsPolicy,
    h: &[u16; N1024],
    hpk: &[u8; HPK_LEN],
    ctx: &[u8],
    msg: &[u8],
    sig: &[u8],
) -> bool {
    verify_fndsa_1024_h_checked(profile, policy, h, hpk, ctx, msg, sig).unwrap_or(false)
}

/// Pure-integer `FN-DSA-1024` verification on decoded `h` with explicit `ctx` and profile-bound
/// default `VerifyBoundsPolicy` (`Decoupled2047` for both `FalconRound3` and `DraftFips206`).
pub fn verify_fndsa_1024_h_with_context(
    profile: SigningProfile,
    h: &[u16; N1024],
    hpk: &[u8; HPK_LEN],
    ctx: &[u8],
    msg: &[u8],
    sig: &[u8],
) -> bool {
    verify_fndsa_1024_h_with_policy(
        profile,
        VerifyBoundsPolicy::default_for_profile(profile),
        h,
        hpk,
        ctx,
        msg,
        sig,
    )
}

/// Pure-integer `FN-DSA-1024` verification on decoded `h` and `1,280`-byte `sig` under `profile`
/// (`ctx = &[]` and profile-bound default `VerifyBoundsPolicy`).
pub fn verify_fndsa_1024_h_with_profile(
    profile: SigningProfile,
    h: &[u16; N1024],
    hpk: &[u8; HPK_LEN],
    msg: &[u8],
    sig: &[u8],
) -> bool {
    verify_fndsa_1024_h_with_context(profile, h, hpk, &[], msg, sig)
}

/// Pure-integer `FN-DSA-1024` verification on decoded public key `h` (`FalconRound3` framing).
pub fn verify_fndsa_1024_h(h: &[u16; N1024], msg: &[u8], sig: &[u8]) -> bool {
    let zero_hpk = [0_u8; HPK_LEN];
    verify_fndsa_1024_h_with_profile(SigningProfile::FalconRound3, h, &zero_hpk, msg, sig)
}

/// Checked pure-integer dual-profile `FN-DSA-1024` verification on `1,793`-byte `pk` and `1,280`-byte `sig`,
/// surfacing `SignError::InvalidContextLength`, `SignError::InvalidPublicKey`, and `SignError::Codec`.
pub fn verify_fndsa_1024_checked(
    profile: SigningProfile,
    policy: VerifyBoundsPolicy,
    pk: &[u8],
    ctx: &[u8],
    msg: &[u8],
    sig: &[u8],
) -> Result<bool, SignError> {
    if ctx.len() > MAX_CONTEXT_LEN {
        return Err(SignError::InvalidContextLength);
    }
    if profile == SigningProfile::FalconRound3 && !ctx.is_empty() {
        return Err(SignError::InvalidContextLength);
    }
    let mut h = [0_u16; N1024];
    decode_public_key_1024(pk, &mut h).map_err(|_| SignError::InvalidPublicKey)?;
    let mut hpk = [0_u8; HPK_LEN];
    if profile == SigningProfile::DraftFips206 {
        compute_hpk_shake256(pk, &mut hpk);
    }
    verify_fndsa_1024_h_checked(profile, policy, &h, &hpk, ctx, msg, sig)
}

/// Pure-integer dual-profile `FN-DSA-1024` verification on `1,793`-byte `pk` with explicit
/// `VerifyBoundsPolicy` and FIPS 206 context string `ctx`.
pub fn verify_fndsa_1024_with_policy(
    profile: SigningProfile,
    policy: VerifyBoundsPolicy,
    pk: &[u8],
    ctx: &[u8],
    msg: &[u8],
    sig: &[u8],
) -> bool {
    verify_fndsa_1024_checked(profile, policy, pk, ctx, msg, sig).unwrap_or(false)
}

/// Pure-integer dual-profile `FN-DSA-1024` verification on `1,793`-byte `pk` with explicit `ctx`.
pub fn verify_fndsa_1024_with_context(
    profile: SigningProfile,
    pk: &[u8],
    ctx: &[u8],
    msg: &[u8],
    sig: &[u8],
) -> bool {
    verify_fndsa_1024_with_policy(
        profile,
        VerifyBoundsPolicy::default_for_profile(profile),
        pk,
        ctx,
        msg,
        sig,
    )
}

/// Pure-integer dual-profile `FN-DSA-1024` verification on `1,793`-byte `pk` and `1,280`-byte `sig`.
pub fn verify_fndsa_1024_with_profile(
    profile: SigningProfile,
    pk: &[u8],
    msg: &[u8],
    sig: &[u8],
) -> bool {
    verify_fndsa_1024_with_context(profile, pk, &[], msg, sig)
}

/// Pure-integer `FN-DSA-1024` verification on `1,793`-byte `pk` (`FalconRound3` framing).
pub fn verify_fndsa_1024(pk: &[u8], msg: &[u8], sig: &[u8]) -> bool {
    verify_fndsa_1024_with_profile(SigningProfile::FalconRound3, pk, msg, sig)
}
