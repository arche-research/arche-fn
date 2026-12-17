// Copyright (c) 2026 Stella Tingjin Dong.
// Dual-licensed under Apache-2.0 OR MIT.

//! `#![no_std]` FIPS 202 `Keccak-p[1600, 24]`, incremental `SHAKE256` XOF (`rate = 136` bytes),
//! and NIST FIPS 206 (`FN-DSA-512` / `FN-DSA-1024`) `HashToPoint` mod `q = 12289`.

use crate::{N1024, N512};

/// Byte rate of FIPS 202 `SHAKE256` (`1088 / 8 = 136` bytes).
pub const SHAKE256_RATE: usize = 136;

/// Rejection threshold `5 * 12289 = 61445` (`< 65536`) for uniform `HashToPoint` mod `12289`.
pub const HASH_TO_POINT_BOUND: u16 = 61_445;

const KECCAK_RC: [u64; 24] = [
    0x0000_0000_0000_0001,
    0x0000_0000_0000_8082,
    0x8000_0000_0000_808a,
    0x8000_0000_8000_8000,
    0x0000_0000_0000_808b,
    0x0000_0000_8000_0001,
    0x8000_0000_8000_8081,
    0x8000_0000_0000_8009,
    0x0000_0000_0000_008a,
    0x0000_0000_0000_0088,
    0x0000_0000_8000_8009,
    0x0000_0000_8000_000a,
    0x0000_0000_8000_808b,
    0x8000_0000_0000_008b,
    0x8000_0000_0000_8089,
    0x8000_0000_0000_8003,
    0x8000_0000_0000_8002,
    0x8000_0000_0000_0080,
    0x0000_0000_0000_800a,
    0x8000_0000_8000_000a,
    0x8000_0000_8000_8081,
    0x8000_0000_0000_8080,
    0x0000_0000_8000_0001,
    0x8000_0000_8000_8008,
];

const RHO_OFFSETS: [u32; 24] = [
    1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 2, 14, 27, 41, 56, 8, 25, 43, 62, 18, 39, 61, 20, 44,
];

const PI_LANES: [usize; 24] = [
    10, 7, 11, 17, 18, 3, 5, 16, 8, 21, 24, 4, 15, 23, 19, 13, 12, 2, 20, 14, 22, 9, 6, 1,
];

/// In-place 24-round FIPS 202 `Keccak-f[1600]` permutation on 25 little-endian `u64` lanes.
pub fn keccak_f1600(st: &mut [u64; 25]) {
    for &rc in &KECCAK_RC {
        let mut c = [0_u64; 5];
        for x in 0..5 {
            c[x] = st[x] ^ st[x + 5] ^ st[x + 10] ^ st[x + 15] ^ st[x + 20];
        }
        for x in 0..5 {
            let d = c[(x + 4) % 5] ^ c[(x + 1) % 5].rotate_left(1);
            st[x] ^= d;
            st[x + 5] ^= d;
            st[x + 10] ^= d;
            st[x + 15] ^= d;
            st[x + 20] ^= d;
        }

        let mut cur = st[1];
        for step in 0..24 {
            let dst = PI_LANES[step];
            let tmp = st[dst];
            st[dst] = cur.rotate_left(RHO_OFFSETS[step]);
            cur = tmp;
        }

        for y_base in (0..25).step_by(5) {
            let a0 = st[y_base];
            let a1 = st[y_base + 1];
            let a2 = st[y_base + 2];
            let a3 = st[y_base + 3];
            let a4 = st[y_base + 4];
            st[y_base] = a0 ^ ((!a1) & a2);
            st[y_base + 1] = a1 ^ ((!a2) & a3);
            st[y_base + 2] = a2 ^ ((!a3) & a4);
            st[y_base + 3] = a3 ^ ((!a4) & a0);
            st[y_base + 4] = a4 ^ ((!a0) & a1);
        }

        st[0] ^= rc;
    }
}

/// Incremental `#![no_std]` FIPS 202 `SHAKE256` extendable-output sponge.
#[derive(Clone, Debug)]
pub struct Shake256 {
    state: [u64; 25],
    buf: [u8; SHAKE256_RATE],
    pos: usize,
    finalized: bool,
}

impl Default for Shake256 {
    fn default() -> Self {
        Self::new()
    }
}

impl Shake256 {
    /// Creates a fresh zero-initialized `SHAKE256` sponge.
    pub const fn new() -> Self {
        Self {
            state: [0_u64; 25],
            buf: [0_u8; SHAKE256_RATE],
            pos: 0,
            finalized: false,
        }
    }

    fn xor_buf_into_state(&mut self) {
        for lane in 0..(SHAKE256_RATE / 8) {
            let b = &self.buf[lane * 8..(lane + 1) * 8];
            let word = u64::from_le_bytes([b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]]);
            self.state[lane] ^= word;
        }
    }

    fn export_state_to_buf(&mut self) {
        for lane in 0..(SHAKE256_RATE / 8) {
            let bytes = self.state[lane].to_le_bytes();
            self.buf[lane * 8..(lane + 1) * 8].copy_from_slice(&bytes);
        }
    }

    /// Absorbs arbitrary message bytes before finalization.
    pub fn absorb(&mut self, data: &[u8]) {
        debug_assert!(!self.finalized);
        let mut idx = 0;
        while idx < data.len() {
            let space = SHAKE256_RATE - self.pos;
            let take = if data.len() - idx < space {
                data.len() - idx
            } else {
                space
            };
            self.buf[self.pos..self.pos + take].copy_from_slice(&data[idx..idx + take]);
            self.pos += take;
            idx += take;
            if self.pos == SHAKE256_RATE {
                self.xor_buf_into_state();
                keccak_f1600(&mut self.state);
                self.buf = [0_u8; SHAKE256_RATE];
                self.pos = 0;
            }
        }
    }

    /// Applies FIPS 202 `SHAKE` domain separation (`0x1F ... 0x80`) and switches to squeezing.
    pub fn finalize(&mut self) {
        if self.finalized {
            return;
        }
        self.buf[self.pos] ^= 0x1F;
        self.buf[SHAKE256_RATE - 1] ^= 0x80;
        self.xor_buf_into_state();
        keccak_f1600(&mut self.state);
        self.export_state_to_buf();
        self.pos = 0;
        self.finalized = true;
    }

    /// Squeezes arbitrary output bytes from the finalized `SHAKE256` sponge.
    pub fn squeeze(&mut self, out: &mut [u8]) {
        if !self.finalized {
            self.finalize();
        }
        let mut written = 0;
        while written < out.len() {
            if self.pos == SHAKE256_RATE {
                keccak_f1600(&mut self.state);
                self.export_state_to_buf();
                self.pos = 0;
            }
            let avail = SHAKE256_RATE - self.pos;
            let take = if out.len() - written < avail {
                out.len() - written
            } else {
                avail
            };
            out[written..written + take].copy_from_slice(&self.buf[self.pos..self.pos + take]);
            self.pos += take;
            written += take;
        }
    }

    /// Squeezes 8 bytes as a little-endian `u64`.
    #[inline]
    pub fn next_u64_le(&mut self) -> u64 {
        let mut b = [0_u8; 8];
        self.squeeze(&mut b);
        u64::from_le_bytes(b)
    }

    /// Squeezes 1 byte.
    #[inline]
    pub fn next_u8(&mut self) -> u8 {
        let mut b = [0_u8; 1];
        self.squeeze(&mut b);
        b[0]
    }
}

fn hash_to_point_inner(nonce: &[u8; 40], msg: &[u8], out: &mut [u16]) {
    let mut xof = Shake256::new();
    xof.absorb(nonce);
    xof.absorb(msg);
    xof.finalize();

    let mut idx = 0;
    let mut pair = [0_u8; 2];
    while idx < out.len() {
        xof.squeeze(&mut pair);
        let w = ((pair[0] as u16) << 8) | (pair[1] as u16);
        if w < HASH_TO_POINT_BOUND {
            out[idx] = w % 12_289;
            idx += 1;
        }
    }
}

/// Falcon / NIST FIPS 206 `HashToPoint` for `FN-DSA-512` (`n = 512`, `q = 12289`).
pub fn hash_to_point_512(nonce: &[u8; 40], msg: &[u8], out: &mut [u16; N512]) {
    hash_to_point_inner(nonce, msg, out);
}

/// Falcon / NIST FIPS 206 `HashToPoint` for `FN-DSA-1024` (`n = 1024`, `q = 12289`).
pub fn hash_to_point_1024(nonce: &[u8; 40], msg: &[u8], out: &mut [u16; N1024]) {
    hash_to_point_inner(nonce, msg, out);
}
