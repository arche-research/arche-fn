// Copyright (c) 2026 Stella Tingjin Dong.
// Dual-licensed under Apache-2.0 OR MIT.

//! `arche-fn-core` (`v1.0.0`): `#![no_std]`, zero-float, constant-time NIST FIPS 206
//! (`FN-DSA-512` and `FN-DSA-1024`) signing and verification engine (`ExpandedKey`, Mode C1
//! `CompactExpandedKey`, and Mode S1 Cortex-M4 streaming `sign_dyn`) across `Q32.32`, `Q2.62`,
//! `Q32.64`, `Q0.64`, and `Q64.64` with bit-exact parity against the `ArcheFN` Lean 4.36.0 kernel.

#![no_std]
#![forbid(unsafe_code)]

pub mod codec;
pub mod dyadic;
pub mod fft;
pub mod ldl;
pub mod ntt;
pub mod sampler;
pub mod sha3;
pub mod sign;
pub mod zeroize_ct;

pub use codec::{
    decode_public_key_1024, decode_public_key_512, decode_signature_1024, decode_signature_512,
    encode_public_key_1024, encode_public_key_512, encode_signature_1024, encode_signature_512,
    encoded_sig_fits_ct, CodecError, NONCE_LEN, PK_HEADER_1024, PK_HEADER_512, PK_LEN_1024,
    PK_LEN_512, SIG_HEADER_1024, SIG_HEADER_512, SIG_LEN_1024, SIG_LEN_512,
};
pub use dyadic::{
    apply_sign_i128_ct, cmul_compact_q0_64, cmul_neg_i_q64_64, cmul_pos_i_q64_64,
    cmul_round_q64_64, cmul_unit_q0_64, halve_floor_q64_64, in_signed_bits_128_i256,
    in_signed_bits_64,
    in_signed_bits_96, mul_floor_q64_64, mul_q32_64, mul_round_nearest_q64_64,
    mul_round_u64_q0_64, mul_signed_by_mag_q0_64, wrap_signed_96, CFixQ2_62, CFixQ32, CFixQ32_64,
    CFixQ64, PackedQ32_64, I256, Q2_62, Q32_32, Q64_64,
};
pub use fft::{
    bitrev_compact_twiddle, merge_fft_q64_64, merge_fft_q64_64_1024, merge_fft_q64_64_512,
    merge_step_compact_q0_64, merge_step_level1_q64_64, merge_step_q64_64, natural_compact_twiddle,
    root_4096_q64_64, split_fft_q64_64, split_fft_q64_64_1024, split_fft_q64_64_512,
    split_step_compact_q0_64, split_step_level1_q64_64, split_step_q64_64, CompactTwiddleMag,
    COMPACT_NATURAL_MAGS_1024, COMPACT_NATURAL_RE_NEG_1024, COMPACT_TWIDDLE_MAGS_1024,
    COMPACT_TWIDDLE_RE_NEG_1024, HALF_ANGLES_Q120, TWIDDLES_1024,
};
pub use ldl::{
    newton_recip_fused_q64_64, newton_sqrt_fused_q64_64, recip_pos_fused_q64_64,
    scale_invq_first_q32_64, scale_invq_first_q64_64, sqrt_pos_fused_q64_64, F_SAMPLE_Q64,
    INVQ_WIDE_64, INV_SQRT2_Q120, X_SAMPLE_Q64,
};
pub use ntt::{
    intt_1024, intt_512, ntt_1024, ntt_512, poly_mul_i16_u16_mod_q_1024,
    poly_mul_i16_u16_mod_q_512, poly_mul_mod_q_1024, poly_mul_mod_q_512, verify_ntru_equation_1024,
    verify_ntru_equation_512, PSI_1024, PSI_2048, Q_MOD,
};
pub use sampler::{
    base_sampler_rcdt_ct, ber_exp_coin_ct, ber_exp_coin_maclaurin16_ct, ber_exp_strict_q64_64,
    ber_exp_strict_u64, check_fips206_sig_norm, check_fips206_verify_norm, clamp_exp_shift_u32,
    horner_berexp_minimax12_u64, horner_exp_neg_deg12_q64_64, horner_exp_neg_q64_64,
    BEREXP_MINIMAX12_MAX_R_U64, BEREXP_MINIMAX12_U64, BETA2_SQ_FN1024, BETA2_SQ_FN512,
    EXP_NEG_COEFFS_DEG12,
    EXP_NEG_COEFFS_DEG16, FALCON_RCDT_72, LINF_BOUND_FNDSA, LINF_BOUND_VERIFY_MAX,
};
pub use sha3::{
    compute_hpk_shake256, compute_mu_shake256, hash_to_point_1024,
    hash_to_point_1024_with_context, hash_to_point_1024_with_profile, hash_to_point_512,
    hash_to_point_512_with_context, hash_to_point_512_with_profile, hash_to_point_from_mu,
    keccak_f1600, Shake256, SigningProfile, DOMAIN_PURE_FNDSA, HASH_TO_POINT_BOUND, HPK_LEN,
    MAX_CONTEXT_LEN, MU_LEN, SHAKE256_RATE,
};
pub use sign::{
    compact_leaf_in_certified_band_ct, compute_target_q64_64_ct, expand_secret_key_1024,
    expand_secret_key_512, expand_secret_key_compact_1024, expand_secret_key_compact_512,
    fft_forward_q64_64_1024, fft_forward_q64_64_512, fft_inverse_q64_64_1024,
    fft_inverse_q64_64_512, leaf_in_certified_band_ct, leaf_in_universal_band_ct,
    sampler_z_q64_64_ct, sampler_z_trial_q64_64_ct, sign_fndsa_1024_compact,
    sign_fndsa_1024_compact_deterministic, sign_fndsa_1024_compact_single_attempt_ct,
    sign_fndsa_1024_compact_with_context, sign_fndsa_1024_deterministic, sign_fndsa_1024_dyn,
    sign_fndsa_1024_dyn_validated, sign_fndsa_1024_dyn_with_context,
    sign_fndsa_1024_single_attempt_ct, sign_fndsa_1024_with_context, sign_fndsa_1024_with_profile,
    sign_fndsa_512_compact, sign_fndsa_512_compact_deterministic,
    sign_fndsa_512_compact_single_attempt_ct, sign_fndsa_512_compact_with_context,
    sign_fndsa_512_deterministic, sign_fndsa_512_dyn, sign_fndsa_512_dyn_single_attempt_ct,
    sign_fndsa_512_dyn_validated, sign_fndsa_512_dyn_with_context,
    sign_fndsa_512_single_attempt_ct, sign_fndsa_512_with_context, sign_fndsa_512_with_profile,
    try_expand_secret_key_compact_1024, try_expand_secret_key_compact_512,
    try_expand_validated_compact_key_1024, try_expand_validated_compact_key_512,
    try_expand_validated_secret_key_1024, try_expand_validated_secret_key_512,
    try_sampler_z_q64_64_ct, validate_ntru_basis_ct, verify_fndsa_1024, verify_fndsa_1024_checked,
    verify_fndsa_1024_h, verify_fndsa_1024_h_checked,
    verify_fndsa_1024_h_with_context, verify_fndsa_1024_h_with_policy,
    verify_fndsa_1024_h_with_profile, verify_fndsa_1024_with_context,
    verify_fndsa_1024_with_policy, verify_fndsa_1024_with_profile, verify_fndsa_512,
    verify_fndsa_512_checked, verify_fndsa_512_h, verify_fndsa_512_h_checked,
    verify_fndsa_512_h_with_context, verify_fndsa_512_h_with_policy,
    verify_fndsa_512_h_with_profile, verify_fndsa_512_with_context, verify_fndsa_512_with_policy,
    verify_fndsa_512_with_profile, verify_q32_64_target_parity_1024,
    verify_q32_64_target_parity_512, CompactExpandedKey1024, CompactExpandedKey512,
    CompactLeafQ0_64, ExpandedKey1024, ExpandedKey512, LeafParam, SignError, VerifyBoundsPolicy,
    INV_2SIGMA_MAX_SQ_Q64, INV_2SIGMA_SQ_1024_Q64, INV_2SIGMA_SQ_512_Q64, INV_LN2_Q64,
    LEAF_CCS_MAX_1024_Q64, LEAF_CCS_MAX_512_Q64, LEAF_CCS_MIN_1024_Q64, LEAF_CCS_MIN_512_Q64,
    LEAF_DSS_MAX_Q64, LEAF_DSS_MIN_Q64, LN2_Q64, SIGMA_MIN_OVER_SIGMA_Q64, TREE_L10_LEN_1024,
    TREE_L10_LEN_512,
};
pub use zeroize_ct::{
    zeroize_slice_cfixq2_62, zeroize_slice_cfixq32_64, zeroize_slice_cfixq64,
    zeroize_slice_compact_leaf, zeroize_slice_i128, zeroize_slice_i16, zeroize_slice_leaf_param,
    zeroize_slice_q64, zeroize_slice_u16, zeroize_slice_u64, zeroize_slice_u8,
};

/// Ring degree `n = 512` for NIST FIPS 206 `FN-DSA-512` (`ArcheFN.n512`).
pub const N512: usize = 512;

/// Recursive FFT tree depth `k = 9` for `FN-DSA-512` (`ArcheFN.depth512`).
pub const DEPTH512: usize = 9;

/// Ring degree `n = 1024` for NIST FIPS 206 `FN-DSA-1024` (`ArcheFN.n1024`).
pub const N1024: usize = 1024;

/// Recursive FFT tree depth `k = 10` for `FN-DSA-1024` (`ArcheFN.depth1024`).
pub const DEPTH1024: usize = 10;

/// NTRU / Falcon prime modulus `q = 12289` (`ArcheFN.qFalcon`).
pub const Q_FALCON: i128 = 12_289;
