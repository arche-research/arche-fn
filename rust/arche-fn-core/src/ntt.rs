// Copyright (c) 2026 Stella Tingjin Dong.
// Dual-licensed under Apache-2.0 OR MIT.

//! Pure-integer negacyclic NTT / INTT modulo `q = 12289` (`12 * 1024 + 1`) and NTRU algebraic
//! identity verification for NIST FIPS 206 (`FN-DSA-512` and `FN-DSA-1024`).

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

fn ntt_forward_generic<const N: usize, const LOGN: usize>(a: &mut [u16; N], psi: u32) {
    let omega = (psi * psi) % Q_MOD;
    let mut psi_pow: u32 = 1;
    for slot in a.iter_mut() {
        *slot = (((*slot as u32) * psi_pow) % Q_MOD) as u16;
        psi_pow = (psi_pow * psi) % Q_MOD;
    }

    for i in 0..N {
        let rev = bitrev(i, LOGN);
        if i < rev {
            a.swap(i, rev);
        }
    }

    let mut len = 2_usize;
    while len <= N {
        let half = len >> 1;
        let step = mod_pow(omega, (N / len) as u32);
        let mut start = 0_usize;
        while start < N {
            let mut w: u32 = 1;
            for j in 0..half {
                let u = a[start + j] as u32;
                let v = ((a[start + j + half] as u32) * w) % Q_MOD;
                let sum = u + v;
                a[start + j] = (if sum >= Q_MOD { sum - Q_MOD } else { sum }) as u16;
                let diff = if u >= v { u - v } else { u + Q_MOD - v };
                a[start + j + half] = diff as u16;
                w = (w * step) % Q_MOD;
            }
            start += len;
        }
        len <<= 1;
    }
}

fn ntt_inverse_generic<const N: usize, const LOGN: usize>(a: &mut [u16; N], psi: u32) {
    let omega = (psi * psi) % Q_MOD;
    let omega_inv = mod_pow(omega, Q_MOD - 2);
    let psi_inv = mod_pow(psi, Q_MOD - 2);
    let inv_n = mod_pow(N as u32, Q_MOD - 2);

    for i in 0..N {
        let rev = bitrev(i, LOGN);
        if i < rev {
            a.swap(i, rev);
        }
    }

    let mut len = 2_usize;
    while len <= N {
        let half = len >> 1;
        let step = mod_pow(omega_inv, (N / len) as u32);
        let mut start = 0_usize;
        while start < N {
            let mut w: u32 = 1;
            for j in 0..half {
                let u = a[start + j] as u32;
                let v = ((a[start + j + half] as u32) * w) % Q_MOD;
                let sum = u + v;
                a[start + j] = (if sum >= Q_MOD { sum - Q_MOD } else { sum }) as u16;
                let diff = if u >= v { u - v } else { u + Q_MOD - v };
                a[start + j + half] = diff as u16;
                w = (w * step) % Q_MOD;
            }
            start += len;
        }
        len <<= 1;
    }

    let mut scale = inv_n;
    for slot in a.iter_mut() {
        *slot = (((*slot as u32) * scale) % Q_MOD) as u16;
        scale = (scale * psi_inv) % Q_MOD;
    }
}

/// In-place forward negacyclic NTT mod `12289` for `FN-DSA-512` (`n = 512`).
pub fn ntt_512(a: &mut [u16; N512]) {
    ntt_forward_generic::<N512, 9>(a, PSI_1024);
}

/// In-place inverse negacyclic NTT mod `12289` for `FN-DSA-512` (`n = 512`).
pub fn intt_512(a: &mut [u16; N512]) {
    ntt_inverse_generic::<N512, 9>(a, PSI_1024);
}

/// In-place forward negacyclic NTT mod `12289` for `FN-DSA-1024` (`n = 1024`).
pub fn ntt_1024(a: &mut [u16; N1024]) {
    ntt_forward_generic::<N1024, 10>(a, PSI_2048);
}

/// In-place inverse negacyclic NTT mod `12289` for `FN-DSA-1024` (`n = 1024`).
pub fn intt_1024(a: &mut [u16; N1024]) {
    ntt_inverse_generic::<N1024, 10>(a, PSI_2048);
}

/// Negacyclic polynomial product `(a * b) mod (X^512 + 1, 12289)` via NTT.
pub fn poly_mul_mod_q_512(a: &[u16; N512], b: &[u16; N512], out: &mut [u16; N512]) {
    let mut fa = *a;
    let mut fb = *b;
    ntt_512(&mut fa);
    ntt_512(&mut fb);
    for i in 0..N512 {
        out[i] = (((fa[i] as u32) * (fb[i] as u32)) % Q_MOD) as u16;
    }
    intt_512(out);
}

/// Negacyclic polynomial product `(a * b) mod (X^1024 + 1, 12289)` via NTT.
pub fn poly_mul_mod_q_1024(a: &[u16; N1024], b: &[u16; N1024], out: &mut [u16; N1024]) {
    let mut fa = *a;
    let mut fb = *b;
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

fn verify_ntru_exact_z<const N: usize>(f: &[i8; N], g: &[i8; N], big_f: &[i8; N], big_g: &[i8; N]) -> bool {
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
        if acc != expected {
            return false;
        }
    }
    true
}

/// Verifies both exact `Z[X]/(X^512 + 1)` NTRU basis identity `f * G - g * F == 12289` and
/// public-key congruence `f * h == g (mod 12289)`.
pub fn verify_ntru_equation_512(
    f: &[i8; N512],
    g: &[i8; N512],
    big_f: &[i8; N512],
    big_g: &[i8; N512],
    h: &[u16; N512],
) -> bool {
    if !verify_ntru_exact_z(f, g, big_f, big_g) {
        return false;
    }
    let mut f_q = [0_u16; N512];
    let mut fh = [0_u16; N512];
    for i in 0..N512 {
        if h[i] >= (Q_MOD as u16) {
            return false;
        }
        f_q[i] = mod_q_i64(f[i] as i64);
    }
    poly_mul_mod_q_512(&f_q, h, &mut fh);
    for i in 0..N512 {
        if fh[i] != mod_q_i64(g[i] as i64) {
            return false;
        }
    }
    true
}

/// Verifies both exact `Z[X]/(X^1024 + 1)` NTRU basis identity `f * G - g * F == 12289` and
/// public-key congruence `f * h == g (mod 12289)`.
pub fn verify_ntru_equation_1024(
    f: &[i8; N1024],
    g: &[i8; N1024],
    big_f: &[i8; N1024],
    big_g: &[i8; N1024],
    h: &[u16; N1024],
) -> bool {
    if !verify_ntru_exact_z(f, g, big_f, big_g) {
        return false;
    }
    let mut f_q = [0_u16; N1024];
    let mut fh = [0_u16; N1024];
    for i in 0..N1024 {
        if h[i] >= (Q_MOD as u16) {
            return false;
        }
        f_q[i] = mod_q_i64(f[i] as i64);
    }
    poly_mul_mod_q_1024(&f_q, h, &mut fh);
    for i in 0..N1024 {
        if fh[i] != mod_q_i64(g[i] as i64) {
            return false;
        }
    }
    true
}
