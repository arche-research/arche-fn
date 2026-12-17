// Copyright (c) 2026 Stella Tingjin Dong.
// Dual-licensed under Apache-2.0 OR MIT.

//! `arche-fn-core` (`v1.0.0`): `#![no_std]`, zero-float, constant-time NIST FIPS 206
//! (`FN-DSA-512` and `FN-DSA-1024`) signing and verification engine and `Q32.32` / `Q32.64` /
//! `Q64.64` reference kernel with bit-exact parity against the `ArcheFN` Lean 4.36.0 formalization.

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

pub use codec::{
    decode_public_key_1024, decode_public_key_512, decode_signature_1024, decode_signature_512,
    encode_public_key_1024, encode_public_key_512, encode_signature_1024, encode_signature_512,
    CodecError, NONCE_LEN, PK_HEADER_1024, PK_HEADER_512, PK_LEN_1024, PK_LEN_512, SIG_HEADER_1024,
    SIG_HEADER_512, SIG_LEN_1024, SIG_LEN_512,
};
pub use dyadic::{
    cmul_round_q64_64, halve_floor_q64_64, in_signed_bits_128_i256, in_signed_bits_64,
    in_signed_bits_96, mul_floor_q64_64, mul_q32_64, mul_round_nearest_q64_64, wrap_signed_96,
    CFixQ32, CFixQ64, I256, Q32_32, Q64_64,
};
pub use fft::{
    merge_fft_q64_64, merge_fft_q64_64_1024, merge_fft_q64_64_512, merge_step_q64_64,
    root_4096_q64_64, split_fft_q64_64, split_fft_q64_64_1024, split_fft_q64_64_512,
    split_step_q64_64, TWIDDLES_1024,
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
    base_sampler_rcdt_ct, ber_exp_coin_ct, ber_exp_strict_q64_64, check_fips206_sig_norm,
    horner_exp_neg_deg12_q64_64, horner_exp_neg_q64_64, BETA2_SQ_FN1024, BETA2_SQ_FN512,
    FALCON_RCDT_72, LINF_BOUND_FNDSA,
};
pub use sha3::{
    hash_to_point_1024, hash_to_point_512, keccak_f1600, Shake256, HASH_TO_POINT_BOUND,
    SHAKE256_RATE,
};
pub use sign::{
    expand_secret_key_1024, expand_secret_key_512, fft_forward_q64_64_1024, fft_forward_q64_64_512,
    fft_inverse_q64_64_1024, fft_inverse_q64_64_512, sampler_z_q64_64_ct,
    sign_fndsa_1024_deterministic, sign_fndsa_512_deterministic, verify_fndsa_1024,
    verify_fndsa_1024_h, verify_fndsa_512, verify_fndsa_512_h, verify_q32_64_target_parity_1024,
    verify_q32_64_target_parity_512, ExpandedKey1024, ExpandedKey512, LeafParam, SignError,
    INV_2SIGMA_MAX_SQ_Q64, INV_2SIGMA_SQ_1024_Q64, INV_2SIGMA_SQ_512_Q64, INV_LN2_Q64, LN2_Q64,
    SIGMA_MIN_OVER_SIGMA_Q64,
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
