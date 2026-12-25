// Copyright (c) 2026 Stella Tingjin Dong.
// Dual-licensed under Apache-2.0 OR MIT.

//! `#![no_std]`, `#![forbid(unsafe_code)]` constant-time secret zeroization primitives and RAII
//! stack workspace guards for `arche-fn-core`.
//!
//! Each scrub helper is marked `#[inline(never)]`, feeds zero values through
//! `core::hint::black_box`, passes the buffer pointer through `black_box`, and concludes with a
//! `SeqCst` compiler fence so dead-store elimination cannot remove the zeroization stores in
//! `--release` builds.

use core::hint::black_box;
use core::ops::{Deref, DerefMut};
use core::sync::atomic::{compiler_fence, Ordering};

use crate::dyadic::{CFixQ2_62, CFixQ32_64, CFixQ64, Q64_64};
use crate::sign::{CompactLeafQ0_64, LeafParam};

/// Zeroizes a mutable byte slice without dead-store elimination.
#[inline(never)]
pub fn zeroize_slice_u8(buf: &mut [u8]) {
    for slot in buf.iter_mut() {
        *slot = black_box(0_u8);
    }
    black_box(buf.as_mut_ptr());
    compiler_fence(Ordering::SeqCst);
}

/// Zeroizes a mutable `u16` slice without dead-store elimination.
#[inline(never)]
pub fn zeroize_slice_u16(buf: &mut [u16]) {
    for slot in buf.iter_mut() {
        *slot = black_box(0_u16);
    }
    black_box(buf.as_mut_ptr());
    compiler_fence(Ordering::SeqCst);
}

/// Zeroizes a mutable `u64` slice without dead-store elimination.
#[inline(never)]
pub fn zeroize_slice_u64(buf: &mut [u64]) {
    for slot in buf.iter_mut() {
        *slot = black_box(0_u64);
    }
    black_box(buf.as_mut_ptr());
    compiler_fence(Ordering::SeqCst);
}

/// Zeroizes a mutable `i16` slice without dead-store elimination.
#[inline(never)]
pub fn zeroize_slice_i16(buf: &mut [i16]) {
    for slot in buf.iter_mut() {
        *slot = black_box(0_i16);
    }
    black_box(buf.as_mut_ptr());
    compiler_fence(Ordering::SeqCst);
}

/// Zeroizes a mutable `i128` slice without dead-store elimination.
#[inline(never)]
pub fn zeroize_slice_i128(buf: &mut [i128]) {
    for slot in buf.iter_mut() {
        *slot = black_box(0_i128);
    }
    black_box(buf.as_mut_ptr());
    compiler_fence(Ordering::SeqCst);
}

/// Zeroizes a mutable `Q64_64` slice without dead-store elimination.
#[inline(never)]
pub fn zeroize_slice_q64(buf: &mut [Q64_64]) {
    for slot in buf.iter_mut() {
        slot.0 = black_box(0_i128);
    }
    black_box(buf.as_mut_ptr());
    compiler_fence(Ordering::SeqCst);
}

/// Zeroizes a mutable `CFixQ64` slice without dead-store elimination.
#[inline(never)]
pub fn zeroize_slice_cfixq64(buf: &mut [CFixQ64]) {
    for slot in buf.iter_mut() {
        slot.re.0 = black_box(0_i128);
        slot.im.0 = black_box(0_i128);
    }
    black_box(buf.as_mut_ptr());
    compiler_fence(Ordering::SeqCst);
}

/// Zeroizes a mutable `CFixQ32_64` slice without dead-store elimination.
#[inline(never)]
pub fn zeroize_slice_cfixq32_64(buf: &mut [CFixQ32_64]) {
    for slot in buf.iter_mut() {
        slot.re.lo_lo = black_box(0_u32);
        slot.re.lo_hi = black_box(0_u32);
        slot.re.hi = black_box(0_i32);
        slot.im.lo_lo = black_box(0_u32);
        slot.im.lo_hi = black_box(0_u32);
        slot.im.hi = black_box(0_i32);
    }
    black_box(buf.as_mut_ptr());
    compiler_fence(Ordering::SeqCst);
}

/// Zeroizes a mutable `CFixQ2_62` slice without dead-store elimination.
#[inline(never)]
pub fn zeroize_slice_cfixq2_62(buf: &mut [CFixQ2_62]) {
    for slot in buf.iter_mut() {
        slot.re.0 = black_box(0_i64);
        slot.im.0 = black_box(0_i64);
    }
    black_box(buf.as_mut_ptr());
    compiler_fence(Ordering::SeqCst);
}

/// Zeroizes a mutable `LeafParam` slice without dead-store elimination.
#[inline(never)]
pub fn zeroize_slice_leaf_param(buf: &mut [LeafParam]) {
    for slot in buf.iter_mut() {
        slot.dss.0 = black_box(0_i128);
        slot.ccs.0 = black_box(0_i128);
    }
    black_box(buf.as_mut_ptr());
    compiler_fence(Ordering::SeqCst);
}

/// Zeroizes a mutable `CompactLeafQ0_64` slice without dead-store elimination.
#[inline(never)]
pub fn zeroize_slice_compact_leaf(buf: &mut [CompactLeafQ0_64]) {
    for slot in buf.iter_mut() {
        slot.dss_u64 = black_box(0_u64);
        slot.ccs_u64 = black_box(0_u64);
    }
    black_box(buf.as_mut_ptr());
    compiler_fence(Ordering::SeqCst);
}

/// RAII stack workspace guard for `[u8; N]` that zeroizes on drop across every exit path.
pub struct ZeroizeArrayU8<const N: usize>(pub [u8; N]);

impl<const N: usize> ZeroizeArrayU8<N> {
    #[inline]
    pub const fn zeroed() -> Self {
        Self([0_u8; N])
    }
}

impl<const N: usize> Deref for ZeroizeArrayU8<N> {
    type Target = [u8; N];
    #[inline]
    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

impl<const N: usize> DerefMut for ZeroizeArrayU8<N> {
    #[inline]
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.0
    }
}

impl<const N: usize> Drop for ZeroizeArrayU8<N> {
    #[inline]
    fn drop(&mut self) {
        zeroize_slice_u8(&mut self.0);
    }
}

/// RAII stack workspace guard for `[u16; N]` that zeroizes on drop across every exit path.
pub struct ZeroizeArrayU16<const N: usize>(pub [u16; N]);

impl<const N: usize> ZeroizeArrayU16<N> {
    #[inline]
    pub const fn zeroed() -> Self {
        Self([0_u16; N])
    }
}

impl<const N: usize> Deref for ZeroizeArrayU16<N> {
    type Target = [u16; N];
    #[inline]
    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

impl<const N: usize> DerefMut for ZeroizeArrayU16<N> {
    #[inline]
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.0
    }
}

impl<const N: usize> Drop for ZeroizeArrayU16<N> {
    #[inline]
    fn drop(&mut self) {
        zeroize_slice_u16(&mut self.0);
    }
}

/// RAII stack workspace guard for `[i16; N]` that zeroizes on drop across every exit path.
pub struct ZeroizeArrayI16<const N: usize>(pub [i16; N]);

impl<const N: usize> ZeroizeArrayI16<N> {
    #[inline]
    pub const fn zeroed() -> Self {
        Self([0_i16; N])
    }
}

impl<const N: usize> Deref for ZeroizeArrayI16<N> {
    type Target = [i16; N];
    #[inline]
    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

impl<const N: usize> DerefMut for ZeroizeArrayI16<N> {
    #[inline]
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.0
    }
}

impl<const N: usize> Drop for ZeroizeArrayI16<N> {
    #[inline]
    fn drop(&mut self) {
        zeroize_slice_i16(&mut self.0);
    }
}

/// RAII stack workspace guard for `[CFixQ64; N]` that zeroizes on drop across every exit path.
pub struct ZeroizeArrayCFixQ64<const N: usize>(pub [CFixQ64; N]);

impl<const N: usize> ZeroizeArrayCFixQ64<N> {
    #[inline]
    pub const fn zeroed() -> Self {
        Self([CFixQ64::ZERO; N])
    }

    #[inline]
    pub const fn from_array(arr: [CFixQ64; N]) -> Self {
        Self(arr)
    }
}

impl<const N: usize> Deref for ZeroizeArrayCFixQ64<N> {
    type Target = [CFixQ64; N];
    #[inline]
    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

impl<const N: usize> DerefMut for ZeroizeArrayCFixQ64<N> {
    #[inline]
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.0
    }
}

impl<const N: usize> Drop for ZeroizeArrayCFixQ64<N> {
    #[inline]
    fn drop(&mut self) {
        zeroize_slice_cfixq64(&mut self.0);
    }
}
