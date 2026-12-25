// Copyright (c) 2026 Stella Tingjin Dong.
// Dual-licensed under Apache-2.0 OR MIT.

//! Fixed-length Falcon / NIST FIPS 206 (`FN-DSA-512` and `FN-DSA-1024`) public-key and
//! Golomb-Rice signature encoder/decoder with strict `-0` and non-zero trailing-padding rejection,
//! matching `ArcheFN.encodeS2Coeff`, `ArcheFN.decodeS2Coeff`, and
//! `ArcheFN.s2_coeff_neg_zero_rejected`.

use core::hint::black_box;

use crate::zeroize_ct::{zeroize_slice_i16, zeroize_slice_u16, zeroize_slice_u8};
use crate::{N1024, N512};

/// Fixed 40-byte message salt / nonce size in `FN-DSA`.
pub const NONCE_LEN: usize = 40;

/// Fixed public-key byte length for `FN-DSA-512` (`1` header byte `0x09` + `896` packed bytes).
pub const PK_LEN_512: usize = 897;

/// Fixed public-key byte length for `FN-DSA-1024` (`1` header byte `0x0A` + `1792` packed bytes).
pub const PK_LEN_1024: usize = 1_793;

/// Fixed signature byte length for `FN-DSA-512` (`0x39` + `40 B` nonce + `625 B` compressed `s2`).
pub const SIG_LEN_512: usize = 666;

/// Fixed signature byte length for `FN-DSA-1024` (`0x3A` + `40 B` nonce + `1239 B` compressed `s2`).
pub const SIG_LEN_1024: usize = 1_280;

/// Header byte for `FN-DSA-512` public keys (`0x00 | 9`).
pub const PK_HEADER_512: u8 = 0x09;

/// Header byte for `FN-DSA-1024` public keys (`0x00 | 10`).
pub const PK_HEADER_1024: u8 = 0x0A;

/// Header byte for `FN-DSA-512` padded compressed signatures (`0x30 | 9`).
pub const SIG_HEADER_512: u8 = 0x39;

/// Header byte for `FN-DSA-1024` padded compressed signatures (`0x30 | 10`).
pub const SIG_HEADER_1024: u8 = 0x3A;

/// Explicit non-malleability and bounds errors for FIPS 206 public-key and signature codecs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CodecError {
    InvalidLength,
    InvalidHeader,
    OutOfRangeCoeff,
    NegativeZero,
    TruncatedStream,
    NonZeroTrailingPadding,
    BufferOverflow,
}

fn encode_pk_inner<const N: usize, const PK_LEN: usize>(
    header: u8,
    h: &[u16; N],
    out: &mut [u8; PK_LEN],
) -> Result<(), CodecError> {
    out[0] = header;
    let mut acc: u32 = 0;
    let mut acc_bits: u32 = 0;
    let mut out_pos: usize = 1;
    for &coeff in h {
        if coeff >= 12_289 {
            return Err(CodecError::OutOfRangeCoeff);
        }
        acc = (acc << 14) | (coeff as u32);
        acc_bits += 14;
        while acc_bits >= 8 {
            acc_bits -= 8;
            out[out_pos] = ((acc >> acc_bits) & 0xFF) as u8;
            out_pos += 1;
        }
    }
    if acc_bits > 0 {
        out[out_pos] = ((acc << (8 - acc_bits)) & 0xFF) as u8;
    }
    Ok(())
}

fn encode_pk_generic<const N: usize, const PK_LEN: usize>(
    header: u8,
    h: &[u16; N],
    out: &mut [u8; PK_LEN],
) -> Result<(), CodecError> {
    let res = encode_pk_inner(header, h, out);
    if res.is_err() {
        zeroize_slice_u8(out);
    }
    res
}

fn decode_pk_inner<const N: usize>(
    expected_header: u8,
    expected_len: usize,
    bytes: &[u8],
    out_h: &mut [u16; N],
) -> Result<(), CodecError> {
    if bytes.len() != expected_len {
        return Err(CodecError::InvalidLength);
    }
    if bytes[0] != expected_header {
        return Err(CodecError::InvalidHeader);
    }
    let mut acc: u32 = 0;
    let mut acc_bits: u32 = 0;
    let mut in_pos: usize = 1;
    for slot in out_h.iter_mut() {
        while acc_bits < 14 {
            if in_pos >= bytes.len() {
                return Err(CodecError::TruncatedStream);
            }
            acc = (acc << 8) | (bytes[in_pos] as u32);
            acc_bits += 8;
            in_pos += 1;
        }
        acc_bits -= 14;
        let coeff = ((acc >> acc_bits) & 0x3FFF) as u16;
        if coeff >= 12_289 {
            return Err(CodecError::OutOfRangeCoeff);
        }
        *slot = coeff;
    }
    if acc_bits > 0 {
        let rem_mask = (1_u32 << acc_bits) - 1;
        if (acc & rem_mask) != 0 {
            return Err(CodecError::NonZeroTrailingPadding);
        }
    }
    if in_pos != bytes.len() {
        return Err(CodecError::InvalidLength);
    }
    Ok(())
}

fn decode_pk_generic<const N: usize>(
    expected_header: u8,
    expected_len: usize,
    bytes: &[u8],
    out_h: &mut [u16; N],
) -> Result<(), CodecError> {
    let res = decode_pk_inner(expected_header, expected_len, bytes, out_h);
    if res.is_err() {
        zeroize_slice_u16(out_h);
    }
    res
}

/// Encodes an `FN-DSA-512` public key `h` (`512` coefficients in `[0, 12289)`) into `897` bytes.
pub fn encode_public_key_512(h: &[u16; N512], out: &mut [u8; PK_LEN_512]) -> Result<(), CodecError> {
    encode_pk_generic::<N512, PK_LEN_512>(PK_HEADER_512, h, out)
}

/// Decodes an `897`-byte `FN-DSA-512` public key, rejecting invalid headers or `h_i >= 12289`.
pub fn decode_public_key_512(bytes: &[u8], out_h: &mut [u16; N512]) -> Result<(), CodecError> {
    decode_pk_generic::<N512>(PK_HEADER_512, PK_LEN_512, bytes, out_h)
}

/// Encodes an `FN-DSA-1024` public key `h` (`1024` coefficients in `[0, 12289)`) into `1793` bytes.
pub fn encode_public_key_1024(
    h: &[u16; N1024],
    out: &mut [u8; PK_LEN_1024],
) -> Result<(), CodecError> {
    encode_pk_generic::<N1024, PK_LEN_1024>(PK_HEADER_1024, h, out)
}

/// Decodes a `1793`-byte `FN-DSA-1024` public key, rejecting invalid headers or `h_i >= 12289`.
pub fn decode_public_key_1024(bytes: &[u8], out_h: &mut [u16; N1024]) -> Result<(), CodecError> {
    decode_pk_generic::<N1024>(PK_HEADER_1024, PK_LEN_1024, bytes, out_h)
}

#[inline]
fn write_bit_masked(buf: &mut [u8], max_bits: usize, last_valid: usize, pos: usize, bit: u8) {
    let in_bounds = (pos.wrapping_sub(max_bits) >> (usize::BITS - 1)) as usize;
    let in_bounds_mask = 0_usize.wrapping_sub(in_bounds);
    let safe_pos = (pos & in_bounds_mask) | (last_valid & !in_bounds_mask);
    let byte_idx = safe_pos >> 3;
    let shift = 7 - (safe_pos & 7);
    buf[byte_idx] |= ((bit & 1) & (in_bounds as u8)) << shift;
}

struct BitReader<'a> {
    buf: &'a [u8],
    bit_pos: usize,
}

impl<'a> BitReader<'a> {
    const fn new(buf: &'a [u8]) -> Self {
        Self { buf, bit_pos: 0 }
    }

    #[inline]
    fn next_bit(&mut self) -> Result<u8, CodecError> {
        let max_bits = self.buf.len() * 8;
        if self.bit_pos >= max_bits {
            return Err(CodecError::TruncatedStream);
        }
        let byte_idx = self.bit_pos >> 3;
        let shift = 7 - (self.bit_pos & 7);
        let bit = (self.buf[byte_idx] >> shift) & 1;
        self.bit_pos += 1;
        Ok(bit)
    }

    fn verify_zero_padding(mut self) -> Result<(), CodecError> {
        let max_bits = self.buf.len() * 8;
        while (self.bit_pos & 7) != 0 && self.bit_pos < max_bits {
            if self.next_bit()? != 0 {
                return Err(CodecError::NonZeroTrailingPadding);
            }
        }
        let mut byte_idx = self.bit_pos >> 3;
        while byte_idx < self.buf.len() {
            if self.buf[byte_idx] != 0 {
                return Err(CodecError::NonZeroTrailingPadding);
            }
            byte_idx += 1;
        }
        Ok(())
    }
}

/// Branch-free constant-time Golomb-Rice bit-length and range pre-check for candidate `s2`:
/// returns `true` iff every `|s2[i]| <= 2047` and total compressed payload bit-length fits
/// within `(max_sig_bytes - 1 - NONCE_LEN) * 8` bits, preventing variable-time unary encoding
/// from running on rejected signing attempts.
#[inline(never)]
pub fn encoded_sig_fits_ct(s2: &[i16], max_sig_bytes: usize) -> bool {
    if max_sig_bytes <= 1 + NONCE_LEN {
        return false;
    }
    let max_payload_bits = (max_sig_bytes - 1 - NONCE_LEN).saturating_mul(8) as u64;
    let mut total_bits: u64 = 0;
    let mut bad_range: u64 = 0;
    for &v in s2 {
        let vi = v as i32;
        let sign_mask = vi >> 31;
        let mag = ((vi ^ sign_mask).wrapping_sub(sign_mask)) as u64;
        bad_range |= 2047_u64.wrapping_sub(mag) >> 63;
        total_bits = total_bits.wrapping_add(9 + (mag >> 7));
    }
    let bad_len = ((max_payload_bits as u128).wrapping_sub(total_bits as u128) >> 127) as u64;
    black_box(bad_range | bad_len) == 0
}

fn encode_sig_inner<const N: usize, const SIG_LEN: usize>(
    header: u8,
    nonce: &[u8; NONCE_LEN],
    s2: &[i16; N],
    out: &mut [u8; SIG_LEN],
) -> Result<(), CodecError> {
    out[0] = header;
    out[1..1 + NONCE_LEN].copy_from_slice(nonce);
    let payload = &mut out[1 + NONCE_LEN..];
    payload.fill(0);
    let max_bits = payload.len() * 8;
    if max_bits == 0 {
        return Err(CodecError::BufferOverflow);
    }
    let last_valid = max_bits - 1;
    let mut bit_pos: usize = 0;
    let mut first_err: u8 = 0;

    for &v in s2 {
        let vi = v as i32;
        let sign_mask = vi >> 31;
        let sign_bit = (sign_mask & 1) as u8;
        let mag_u64 = ((vi ^ sign_mask).wrapping_sub(sign_mask)) as u64;
        let range_bad_u64 = 2047_u64.wrapping_sub(mag_u64) >> 63;
        let over_mask = 0_u64.wrapping_sub(range_bad_u64);
        let mag = ((mag_u64 & !over_mask) | (2047_u64 & over_mask)) as u16;
        let low7 = (mag & 0x7F) as u8;
        let high = (mag >> 7) as usize;

        write_bit_masked(payload, max_bits, last_valid, bit_pos, sign_bit);
        let mut k = 0_usize;
        while k < 7 {
            let bit = (low7 >> (6 - k)) & 1;
            write_bit_masked(payload, max_bits, last_valid, bit_pos + 1 + k, bit);
            k += 1;
        }

        // Fixed-window masked Golomb-Rice unary packing (`0..16` constant trip count).
        let unary_start = bit_pos + 8;
        let unary_len = high + 1;
        let next_pos = unary_start.saturating_add(unary_len);
        for step in 0..16_usize {
            let is_eq = (((step ^ high).wrapping_sub(1)) >> (usize::BITS - 1)) as u8;
            write_bit_masked(payload, max_bits, last_valid, unary_start + step, is_eq);
        }

        let this_bad_range = range_bad_u64 as u8;
        let this_overflow = (max_bits.wrapping_sub(next_pos) >> (usize::BITS - 1)) as u8;
        let cand_err = this_bad_range | ((this_overflow & (this_bad_range ^ 1)) << 1);
        let empty_bit = (((first_err as u16).wrapping_sub(1)) >> 15) as u8;
        let empty_mask = 0_u8.wrapping_sub(empty_bit);
        first_err |= cand_err & empty_mask;
        bit_pos = next_pos;
    }

    match black_box(first_err) {
        0 => Ok(()),
        1 => Err(CodecError::OutOfRangeCoeff),
        _ => Err(CodecError::BufferOverflow),
    }
}

pub(crate) fn encode_sig_generic<const N: usize, const SIG_LEN: usize>(
    header: u8,
    nonce: &[u8; NONCE_LEN],
    s2: &[i16; N],
    out: &mut [u8; SIG_LEN],
) -> Result<(), CodecError> {
    let res = encode_sig_inner(header, nonce, s2, out);
    if res.is_err() {
        zeroize_slice_u8(out);
    }
    res
}

fn decode_sig_inner<const N: usize>(
    expected_header: u8,
    expected_len: usize,
    sig: &[u8],
    out_nonce: &mut [u8; NONCE_LEN],
    out_s2: &mut [i16; N],
) -> Result<(), CodecError> {
    if sig.len() != expected_len {
        return Err(CodecError::InvalidLength);
    }
    if sig[0] != expected_header {
        return Err(CodecError::InvalidHeader);
    }
    out_nonce.copy_from_slice(&sig[1..1 + NONCE_LEN]);

    let mut reader = BitReader::new(&sig[1 + NONCE_LEN..]);
    for slot in out_s2.iter_mut() {
        let sign_bit = reader.next_bit()?;
        let mut low7: u16 = 0;
        for _ in 0..7 {
            low7 = (low7 << 1) | (reader.next_bit()? as u16);
        }
        let mut high: u16 = 0;
        while reader.next_bit()? == 0 {
            high += 1;
            if high > 15 {
                return Err(CodecError::OutOfRangeCoeff);
            }
        }
        let mag = (high << 7) | low7;
        if mag > 2047 {
            return Err(CodecError::OutOfRangeCoeff);
        }
        if sign_bit == 1 && mag == 0 {
            return Err(CodecError::NegativeZero);
        }
        *slot = if sign_bit == 1 {
            -(mag as i16)
        } else {
            mag as i16
        };
    }

    reader.verify_zero_padding()?;
    Ok(())
}

fn decode_sig_generic<const N: usize>(
    expected_header: u8,
    expected_len: usize,
    sig: &[u8],
    out_nonce: &mut [u8; NONCE_LEN],
    out_s2: &mut [i16; N],
) -> Result<(), CodecError> {
    let res = decode_sig_inner(expected_header, expected_len, sig, out_nonce, out_s2);
    if res.is_err() {
        zeroize_slice_u8(out_nonce);
        zeroize_slice_i16(out_s2);
    }
    res
}

/// Encodes an `FN-DSA-512` signature (`0x39` + `40 B` nonce + `625 B` Golomb-Rice `s2`) into `666` bytes.
#[inline(never)]
pub fn encode_signature_512(
    nonce: &[u8; NONCE_LEN],
    s2: &[i16; N512],
    out: &mut [u8; SIG_LEN_512],
) -> Result<(), CodecError> {
    encode_sig_generic::<N512, SIG_LEN_512>(SIG_HEADER_512, nonce, s2, out)
}

/// Decodes a `666`-byte `FN-DSA-512` signature with strict `-0` and zero-padding validation.
pub fn decode_signature_512(
    sig: &[u8],
    out_nonce: &mut [u8; NONCE_LEN],
    out_s2: &mut [i16; N512],
) -> Result<(), CodecError> {
    decode_sig_generic::<N512>(SIG_HEADER_512, SIG_LEN_512, sig, out_nonce, out_s2)
}

/// Encodes an `FN-DSA-1024` signature (`0x3A` + `40 B` nonce + `1239 B` Golomb-Rice `s2`) into `1280` bytes.
#[inline(never)]
pub fn encode_signature_1024(
    nonce: &[u8; NONCE_LEN],
    s2: &[i16; N1024],
    out: &mut [u8; SIG_LEN_1024],
) -> Result<(), CodecError> {
    encode_sig_generic::<N1024, SIG_LEN_1024>(SIG_HEADER_1024, nonce, s2, out)
}

/// Decodes a `1280`-byte `FN-DSA-1024` signature with strict `-0` and zero-padding validation.
pub fn decode_signature_1024(
    sig: &[u8],
    out_nonce: &mut [u8; NONCE_LEN],
    out_s2: &mut [i16; N1024],
) -> Result<(), CodecError> {
    decode_sig_generic::<N1024>(SIG_HEADER_1024, SIG_LEN_1024, sig, out_nonce, out_s2)
}
