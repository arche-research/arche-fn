// Copyright (c) 2026 Stella Tingjin Dong.
// Dual-licensed under Apache-2.0 OR MIT.

//! Pure-integer negacyclic NTT / INTT modulo `q = 12289` (`12 * 1024 + 1`) with compile-time
//! precomputed bit-reversal, negacyclic twist, and per-stage butterfly twiddle tables (`0` runtime
//! `mod_pow`, `0` runtime `bitrev` loops, `0` hardware `udiv`/`sdiv`), and NTRU algebraic identity
//! verification for NIST FIPS 206 (`FN-DSA-512` and `FN-DSA-1024`).

use core::hint::black_box;

use crate::zeroize_ct::ZeroizeArrayU16;
use crate::{N1024, N512};

/// NTRU / Falcon prime modulus `q = 12289`.
pub const Q_MOD: u32 = 12_289;

/// Smallest primitive `2048`-th root of unity mod `12289` (`7^1024 == 12288 == -1 mod 12289`).
pub const PSI_2048: u32 = 7;

/// Primitive `1024`-th root of unity mod `12289` (`49 = 7^2`, `49^512 == 12288 == -1 mod 12289`).
pub const PSI_1024: u32 = 49;

#[inline]
const fn mod_q_i64(x: i64) -> u16 {
    let r = x % (Q_MOD as i64);
    if r < 0 {
        (r + (Q_MOD as i64)) as u16
    } else {
        r as u16
    }
}

#[inline]
const fn mod_pow(mut base: u32, mut exp: u32) -> u32 {
    let mut acc: u32 = 1;
    base %= Q_MOD;
    while exp > 0 {
        if (exp & 1) == 1 {
            acc = (acc * base) % Q_MOD;
        }
        base = (base * base) % Q_MOD;
        exp >>= 1;
    }
    acc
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

const fn build_bitrev_table<const N: usize, const LOGN: usize>() -> [u16; N] {
    let mut out = [0_u16; N];
    let mut i = 0_usize;
    while i < N {
        out[i] = bitrev(i, LOGN) as u16;
        i += 1;
    }
    out
}

const fn build_psi_pows<const N: usize>(psi: u32) -> [u16; N] {
    let mut out = [0_u16; N];
    let mut cur: u32 = 1;
    let mut i = 0_usize;
    while i < N {
        out[i] = cur as u16;
        cur = (cur * psi) % Q_MOD;
        i += 1;
    }
    out
}

const fn build_inv_psi_scaled<const N: usize>(psi: u32) -> [u16; N] {
    let mut out = [0_u16; N];
    let psi_inv = mod_pow(psi, Q_MOD - 2);
    let mut cur = mod_pow(N as u32, Q_MOD - 2);
    let mut i = 0_usize;
    while i < N {
        out[i] = cur as u16;
        cur = (cur * psi_inv) % Q_MOD;
        i += 1;
    }
    out
}

const fn build_stage_twiddles<const N: usize, const TW_LEN: usize>(omega: u32) -> [u16; TW_LEN] {
    let mut out = [0_u16; TW_LEN];
    let mut len = 2_usize;
    while len <= N {
        let half = len >> 1;
        let base = half - 1;
        let step = mod_pow(omega, (N / len) as u32);
        let mut w: u32 = 1;
        let mut j = 0_usize;
        while j < half {
            out[base + j] = w as u16;
            w = (w * step) % Q_MOD;
            j += 1;
        }
        len <<= 1;
    }
    out
}

static BITREV_512: [u16; N512] = build_bitrev_table::<N512, 9>();
static BITREV_1024: [u16; N1024] = build_bitrev_table::<N1024, 10>();

static PSI_POWS_512: [u16; N512] = build_psi_pows::<N512>(PSI_1024);
static PSI_POWS_1024: [u16; N1024] = build_psi_pows::<N1024>(PSI_2048);

static INV_PSI_SCALED_512: [u16; N512] = build_inv_psi_scaled::<N512>(PSI_1024);
static INV_PSI_SCALED_1024: [u16; N1024] = build_inv_psi_scaled::<N1024>(PSI_2048);

static STAGE_FWD_512: [u16; 511] =
    build_stage_twiddles::<N512, 511>((PSI_1024 * PSI_1024) % Q_MOD);
static STAGE_INV_512: [u16; 511] =
    build_stage_twiddles::<N512, 511>(mod_pow((PSI_1024 * PSI_1024) % Q_MOD, Q_MOD - 2));

static STAGE_FWD_1024: [u16; 1023] =
    build_stage_twiddles::<N1024, 1023>((PSI_2048 * PSI_2048) % Q_MOD);
static STAGE_INV_1024: [u16; 1023] =
    build_stage_twiddles::<N1024, 1023>(mod_pow((PSI_2048 * PSI_2048) % Q_MOD, Q_MOD - 2));

#[inline]
fn ntt_butterflies_precomp<const N: usize>(a: &mut [u16; N], stage_tw: &[u16]) {
    let mut half = 1_usize;
    while half < N {
        let len = half << 1;
        let base = half - 1;
        let tw = &stage_tw[base..base + half];
        let mut start = 0_usize;
        while start < N {
            for j in 0..half {
                let u = a[start + j] as u32;
                let v = ((a[start + j + half] as u32) * (tw[j] as u32)) % Q_MOD;
                let sum = u + v;
                a[start + j] = (if sum >= Q_MOD { sum - Q_MOD } else { sum }) as u16;
                let diff = if u >= v { u - v } else { u + Q_MOD - v };
                a[start + j + half] = diff as u16;
            }
            start += len;
        }
        half = len;
    }
}

#[inline]
fn ntt_forward_precomp<const N: usize>(
    a: &mut [u16; N],
    psi_pows: &[u16; N],
    bitrev_tbl: &[u16; N],
    stage_tw: &[u16],
) {
    for i in 0..N {
        a[i] = (((a[i] as u32) * (psi_pows[i] as u32)) % Q_MOD) as u16;
    }
    for i in 0..N {
        let rev = bitrev_tbl[i] as usize;
        if i < rev {
            a.swap(i, rev);
        }
    }
    ntt_butterflies_precomp(a, stage_tw);
}

#[inline]
fn ntt_inverse_precomp<const N: usize>(
    a: &mut [u16; N],
    inv_psi_scaled: &[u16; N],
    bitrev_tbl: &[u16; N],
    stage_tw: &[u16],
) {
    for i in 0..N {
        let rev = bitrev_tbl[i] as usize;
        if i < rev {
            a.swap(i, rev);
        }
    }
    ntt_butterflies_precomp(a, stage_tw);
    for i in 0..N {
        a[i] = (((a[i] as u32) * (inv_psi_scaled[i] as u32)) % Q_MOD) as u16;
    }
}

/// In-place forward negacyclic NTT mod `12289` for `FN-DSA-512` (`n = 512`).
pub fn ntt_512(a: &mut [u16; N512]) {
    ntt_forward_precomp(a, &PSI_POWS_512, &BITREV_512, &STAGE_FWD_512);
}

/// In-place inverse negacyclic NTT mod `12289` for `FN-DSA-512` (`n = 512`).
pub fn intt_512(a: &mut [u16; N512]) {
    ntt_inverse_precomp(a, &INV_PSI_SCALED_512, &BITREV_512, &STAGE_INV_512);
}

/// In-place forward negacyclic NTT mod `12289` for `FN-DSA-1024` (`n = 1024`).
pub fn ntt_1024(a: &mut [u16; N1024]) {
    ntt_forward_precomp(a, &PSI_POWS_1024, &BITREV_1024, &STAGE_FWD_1024);
}

/// In-place inverse negacyclic NTT mod `12289` for `FN-DSA-1024` (`n = 1024`).
pub fn intt_1024(a: &mut [u16; N1024]) {
    ntt_inverse_precomp(a, &INV_PSI_SCALED_1024, &BITREV_1024, &STAGE_INV_1024);
}

#[inline]
const fn mod_q_i8_ct(x: i8) -> u16 {
    let v = x as i32;
    (v + ((v >> 31) & (Q_MOD as i32))) as u16
}

/// Negacyclic polynomial product `(a * b) mod (X^512 + 1, 12289)` via NTT.
pub fn poly_mul_mod_q_512(a: &[u16; N512], b: &[u16; N512], out: &mut [u16; N512]) {
    let mut fa = ZeroizeArrayU16(*a);
    let mut fb = ZeroizeArrayU16(*b);
    ntt_512(&mut fa);
    ntt_512(&mut fb);
    for i in 0..N512 {
        out[i] = (((fa[i] as u32) * (fb[i] as u32)) % Q_MOD) as u16;
    }
    intt_512(out);
}

/// Negacyclic polynomial product `(a * b) mod (X^1024 + 1, 12289)` via NTT.
pub fn poly_mul_mod_q_1024(a: &[u16; N1024], b: &[u16; N1024], out: &mut [u16; N1024]) {
    let mut fa = ZeroizeArrayU16(*a);
    let mut fb = ZeroizeArrayU16(*b);
    ntt_1024(&mut fa);
    ntt_1024(&mut fb);
    for i in 0..N1024 {
        out[i] = (((fa[i] as u32) * (fb[i] as u32)) % Q_MOD) as u16;
    }
    intt_1024(out);
}

/// Signed-input negacyclic polynomial product `(s2 * h) mod (X^512 + 1, 12289)` via NTT.
pub fn poly_mul_i16_u16_mod_q_512(s2: &[i16; N512], h: &[u16; N512], out: &mut [u16; N512]) {
    let mut s2_mod = [0_u16; N512];
    for i in 0..N512 {
        s2_mod[i] = mod_q_i64(s2[i] as i64);
    }
    poly_mul_mod_q_512(&s2_mod, h, out);
}

/// Signed-input negacyclic polynomial product `(s2 * h) mod (X^1024 + 1, 12289)` via NTT.
pub fn poly_mul_i16_u16_mod_q_1024(s2: &[i16; N1024], h: &[u16; N1024], out: &mut [u16; N1024]) {
    let mut s2_mod = [0_u16; N1024];
    for i in 0..N1024 {
        s2_mod[i] = mod_q_i64(s2[i] as i64);
    }
    poly_mul_mod_q_1024(&s2_mod, h, out);
}

fn verify_ntru_exact_z<const N: usize>(
    f: &[i8; N],
    g: &[i8; N],
    big_f: &[i8; N],
    big_g: &[i8; N],
) -> bool {
    let mut diff: u64 = 0;
    for k in 0..N {
        let mut acc: i64 = 0;
        for i in 0..N {
            let fi = f[i] as i64;
            let gi = g[i] as i64;
            if i <= k {
                let j = k - i;
                acc += fi * (big_g[j] as i64) - gi * (big_f[j] as i64);
            } else {
                let j = N + k - i;
                acc -= fi * (big_g[j] as i64) - gi * (big_f[j] as i64);
            }
        }
        let expected = if k == 0 { Q_MOD as i64 } else { 0 };
        diff |= (acc ^ expected) as u64;
    }
    black_box(diff) == 0
}

/// Verifies both exact `Z[X]/(X^512 + 1)` NTRU basis identity `f * G - g * F == 12289` and
/// public-key congruence `f * h == g (mod 12289)` with RAII secret stack zeroization.
pub fn verify_ntru_equation_512(
    f: &[i8; N512],
    g: &[i8; N512],
    big_f: &[i8; N512],
    big_g: &[i8; N512],
    h: &[u16; N512],
) -> bool {
    let ok_z = verify_ntru_exact_z(f, g, big_f, big_g);
    let mut f_q = ZeroizeArrayU16::<N512>::zeroed();
    let mut fh = ZeroizeArrayU16::<N512>::zeroed();
    let mut diff: u64 = (ok_z as u64) ^ 1;
    for i in 0..N512 {
        diff |= (((Q_MOD as u64 - 1).wrapping_sub(h[i] as u64)) >> 63) & 1;
        f_q[i] = mod_q_i8_ct(f[i]);
    }
    poly_mul_mod_q_512(&f_q, h, &mut fh);
    for i in 0..N512 {
        diff |= (fh[i] ^ mod_q_i8_ct(g[i])) as u64;
    }
    black_box(diff) == 0
}

/// Verifies both exact `Z[X]/(X^1024 + 1)` NTRU basis identity `f * G - g * F == 12289` and
/// public-key congruence `f * h == g (mod 12289)` with RAII secret stack zeroization.
pub fn verify_ntru_equation_1024(
    f: &[i8; N1024],
    g: &[i8; N1024],
    big_f: &[i8; N1024],
    big_g: &[i8; N1024],
    h: &[u16; N1024],
) -> bool {
    let ok_z = verify_ntru_exact_z(f, g, big_f, big_g);
    let mut f_q = ZeroizeArrayU16::<N1024>::zeroed();
    let mut fh = ZeroizeArrayU16::<N1024>::zeroed();
    let mut diff: u64 = (ok_z as u64) ^ 1;
    for i in 0..N1024 {
        diff |= (((Q_MOD as u64 - 1).wrapping_sub(h[i] as u64)) >> 63) & 1;
        f_q[i] = mod_q_i8_ct(f[i]);
    }
    poly_mul_mod_q_1024(&f_q, h, &mut fh);
    for i in 0..N1024 {
        diff |= (fh[i] ^ mod_q_i8_ct(g[i])) as u64;
    }
    black_box(diff) == 0
}
