// Copyright (c) 2026 Stella Tingjin Dong.
// Dual-licensed under Apache-2.0 OR MIT.

//! Fixed-length Falcon / NIST FIPS 206 (`FN-DSA-512` and `FN-DSA-1024`) public-key and
//! Golomb-Rice signature encoder/decoder with strict `-0` and non-zero trailing-padding rejection,
//! matching `ArcheFN.encodeS2Coeff`, `ArcheFN.decodeS2Coeff`, and
//! `ArcheFN.s2_coeff_neg_zero_rejected`.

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

fn encode_pk_generic<const N: usize, const PK_LEN: usize>(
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

fn decode_pk_generic<const N: usize>(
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

struct BitWriter<'a> {
    buf: &'a mut [u8],
    bit_pos: usize,
}

impl<'a> BitWriter<'a> {
    fn new(buf: &'a mut [u8]) -> Self {
        buf.fill(0);
        Self { buf, bit_pos: 0 }
    }

    #[inline]
    fn push_bit(&mut self, bit: u8) -> Result<(), CodecError> {
        let max_bits = self.buf.len() * 8;
        if self.bit_pos >= max_bits {
            return Err(CodecError::BufferOverflow);
        }
        let byte_idx = self.bit_pos >> 3;
        let shift = 7 - (self.bit_pos & 7);
        self.buf[byte_idx] |= (bit & 1) << shift;
        self.bit_pos += 1;
        Ok(())
    }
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

fn encode_sig_generic<const N: usize, const SIG_LEN: usize>(
    header: u8,
    nonce: &[u8; NONCE_LEN],
    s2: &[i16; N],
    out: &mut [u8; SIG_LEN],
) -> Result<(), CodecError> {
    out[0] = header;
    out[1..1 + NONCE_LEN].copy_from_slice(nonce);
    let mut writer = BitWriter::new(&mut out[1 + NONCE_LEN..]);

    for &v in s2 {
        if !(-2047..=2047).contains(&v) {
            return Err(CodecError::OutOfRangeCoeff);
        }
        let sign_bit = if v < 0 { 1_u8 } else { 0_u8 };
        let mag = v.unsigned_abs();
        let low7 = (mag & 0x7F) as u8;
        let high = mag >> 7;

        writer.push_bit(sign_bit)?;
        let mut b = 7_usize;
        while b > 0 {
            b -= 1;
            writer.push_bit((low7 >> b) & 1)?;
        }
        for _ in 0..high {
            writer.push_bit(0)?;
        }
        writer.push_bit(1)?;
    }
    Ok(())
}

fn decode_sig_generic<const N: usize>(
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

/// Encodes an `FN-DSA-512` signature (`0x39` + `40 B` nonce + `625 B` Golomb-Rice `s2`) into `666` bytes.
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
