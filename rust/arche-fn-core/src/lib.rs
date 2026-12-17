// Copyright (c) 2026 Stella Tingjin Dong.
// Dual-licensed under Apache-2.0 OR MIT.

//! `arche-fn-core`: `#![no_std]`, zero-float, constant-time fixed-point reference kernel
//! for NIST FIPS 206 (`FN-DSA-512` and `FN-DSA-1024`) with bit-exact parity against the
//! `ArcheFN` Lean 4.36.0 formalization (`Q32.32`, `Q32.64`, and `Q64.64`).

#![no_std]
#![forbid(unsafe_code)]

pub mod dyadic;
pub mod fft;
pub mod ldl;
pub mod sampler;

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
    newton_recip_fused_q64_64, newton_sqrt_fused_q64_64, scale_invq_first_q32_64,
    scale_invq_first_q64_64, F_SAMPLE_Q64, INVQ_WIDE_64, X_SAMPLE_Q64,
};
pub use sampler::{
    base_sampler_rcdt_ct, ber_exp_coin_ct, ber_exp_strict_q64_64, check_fips206_sig_norm,
    horner_exp_neg_deg12_q64_64, horner_exp_neg_q64_64, BETA2_SQ_FN1024, BETA2_SQ_FN512,
    FALCON_RCDT_72, LINF_BOUND_FNDSA,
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
