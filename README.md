# ArcheFN (`v0.3.0`)

**Zero-Float Lean 4.36.0 Formal Verification & `#![no_std]` Constant-Time Fixed-Point Reference Kernel for NIST FIPS 206 (`FN-DSA-512` & `FN-DSA-1024`)**

- **Author:** Stella Tingjin Dong (Independent Researcher, ORCID: [0009-0003-0636-4761](https://orcid.org/0009-0003-0636-4761))
- **Toolchain:** Lean `v4.36.0` + Mathlib `v4.36.0` (`4,777` LOC, `58/58` foundationally audited theorems) & Rust `edition = "2021"` (`#![no_std]`, `#![forbid(unsafe_code)]`, zero crate dependencies)
- **License:** Dual-licensed under `Apache-2.0 OR MIT` ([`LICENSE-APACHE`](LICENSE-APACHE), [`LICENSE-MIT`](LICENSE-MIT))
- **Technical Specification:** [`docs/FIPS206_TECHNICAL_NOTE.md`](docs/FIPS206_TECHNICAL_NOTE.md)

## Overview

`ArcheFN` provides an end-to-end, 100% zero-float (`ℤ`, `ℕ`, and `ℚ` only — zero IEEE-754 floating-point types, zero irrational analysis imports, zero `sorry`, zero custom axioms, and zero `native_decide`) formalization of fixed-point arithmetic, negacyclic `splitfft`/`mergefft` error propagation, fused `ffLDL` reciprocal/square-root contraction, `BerExp`/`SamplerZ` discrete Gaussian sampling, and Rényi divergence (`R_2` / `R_a`) security preservation for NIST FIPS 206 (`FN-DSA`), paired with a bit-exact `#![no_std]` constant-time Rust reference kernel (`rust/arche-fn-core`).

### Four NIST FIPS 206 Fixed-Point Security Cliffs Resolved in `ArcheFN`

1. **`CVE-2026-77382` (32-Bit Fractional Sampler Precision Cliff) & `BerExp` `s >= 64 -> 63` Shift-Saturation Catastrophe**
   `ArcheFN/Profile/FIPS206Cert.lean` formally refutes 32-bit fractional signing/sampling precision (`Q32.32`, `~2^(-33)` — the precision cliff exposed by `CVE-2026-77382` in `falcon-rust < 0.2.0`), proving `R_2 > 2^19` to `> 2^39` across `N1024 = 2^75` leaf samples (`q32_32_signing_renyi_catastrophe`, `q32_32_depth10_renyi_catastrophe`). Alongside this, `ArcheFN/Sampling/BerExpAndSamplerZ.lean` proves constructively (`berExp_saturate63_renyi_catastrophe`, `berExp_saturate63_concrete_witness`) that clamping dyadic shift counts `s >= 64` to `63` inflates tail state `s = 140` from `<= 2^(-140)` to `>= 2^(-65)`, exploding single-sample Rényi-2 divergence past `1024 > 1000 >> 2`; conversely, `berExp_strict_reject_bounded_error` proves that strict `s >= 64 -> 0` masking incurs at most `2^(-64)` additive tail truncation with zero `P > Q` inflation, implemented branchlessly in `ber_exp_strict_q64_64`.
2. **Outer Signature Rejection-Loop Conditioning (`L_infinity <= 840`, `‖s‖_2^2 <= beta_2^2`)**
   `ArcheFN/Sampling/BerExpAndSamplerZ.lean` proves (`renyi2_conditional_rejection_bound`, `fips206_rejection_conditioned_security_preserved`) a sharp centered conditional Rényi-2 inequality `R_2(P|_A || Q|_A) <= 1 + (R_2(P || Q) - 1) * (Q(A) / P(A)^2)` with `Q(A) / P(A)^2 <= 1 / (Q(A) * (1 - eta)^2)`, certifying `< 1` bit security loss across all `2^64` accepted signatures under NIST FIPS 206 norm gates (`beta_2^2 = 34,034,726` for `FN-DSA-512`; `beta_2^2 = 70,265,242` for `FN-DSA-1024`; `L_infinity <= 840`).
3. **`Q32.64` Order-of-Operations Overflow, Analytic `RECIP_FUSED` / `SQRT_FUSED` & `> 2^96` Signature Rescue**
   `ArcheFN/LDL/FusedOpsAndOverflow.lean` exhibits realistic FN-DSA operands (`x = 12,289`, `F = 200,000`) proving that multiplying `x * F` before scaling by `1 / q` overflows signed 96-bit `Q32.64` (`2,457,800,000 >= 2^31`, `q32_64_mul_F_before_div_q_overflows`), whereas scaling by `invQWide64` (`1,501,077,717,772,768`) first stays strictly inside `Q32_64_safe` and produces **bit-identical raw output to 128-bit `Q64.64`** (`q32_64_scale_invq_first_no_overflow_and_kat_equiv`). It further closes the empirical gap in `ePrint 2026/1531` (Sec. 7.5) via pure analytic Newton contraction bounds on `[(5/4)^2, 2^2]` (`< 2^(-106)` reciprocal, `< 2^(-125)` square root) and proves why unfused `Q32.64` (`ePrint 2026/2431`) breaches `R_2 <= 2` at `2^55 < 2^64` signatures (`unfused_q32_64_fails_nist_2pow64_budget`) while fused rounding (`eta_fused <= 2^(-54)`) preserves `R_2 <= 2` across **`2^96` signatures** (`+32` bits beyond NIST's `2^64` target, `fused_q32_64_exceeds_2pow96_signatures`).
4. **Zero-Assumption Finite-Core + Collapsed-Tail Rényi Calculus (Closing `ePrint 2026/2902`)**
   `ArcheFN/Security/ZeroAssumptionRenyi.lean` eliminates all infinite-series summability assumptions over `ℤ` via a finite `Option ι` core-plus-tail probability split (`tailSplitOptionPMF`), proving the exact sub-probability identity `renyi2Sum_sub P_fin Q_fin = 1 + q_tail - 2 * p_tail + sum Q_fin * (P_fin / Q_fin - 1)^2` and certifying `FN-DSA-512` (`N512 * eps_tail <= 2^(-54)`) and `FN-DSA-1024` (`N1024 * eps_tail <= 2^(-53)`, `(renyi2Sum_sub P_fin Q_fin)^N1024 < 1 + 2^(-16) < 2`) purely over `ℚ`.

## Repository Architecture

```text
arche-fn/
├── ArcheFN.lean                              # Root Lean 4.36.0 umbrella module (12 LOC)
├── ArcheFN/
│   ├── Fixed/DyadicQ.lean                    # Module 1: FixQ F (Q32.32, Q64.64), CFixQ F, overflow & ULP bounds (567 LOC)
│   ├── FFT/SplitFFTBounds.lean               # Module 2: Unitary disk calculus & depth-k splitfft/mergefft trees (1,347 LOC)
│   ├── Security/RenyiDivergence.lean         # Module 3: Pure-rational R_2/R_a, quadratic cancellation, i.i.d. power (481 LOC)
│   ├── Profile/FIPS206Cert.lean              # Module 4: Q32.32 catastrophe vs Q64.64 FN-DSA-512/1024 certs (416 LOC)
│   ├── Sampling/BerExpAndSamplerZ.lean       # Module 5: Alternating Taylor, BerExp shift-saturation, rejection conditioning (704 LOC)
│   ├── LDL/FusedOpsAndOverflow.lean          # Module 6: Q32.64 1/q-first KAT, analytic Newton LDL, 2^96 rescue (527 LOC)
│   ├── Security/ZeroAssumptionRenyi.lean     # Module 7: Finite-core + Option tail-split Renyi security (630 LOC)
│   └── AxiomAudit.lean                       # Transitive #print axioms audit across all 58 flagship theorems (93 LOC)
├── rust/arche-fn-core/
│   ├── Cargo.toml                            # Zero-dependency #![no_std] Rust crate manifest
│   ├── src/
│   │   ├── lib.rs                            # #![no_std] #![forbid(unsafe_code)] public API & FIPS 206 constants
│   │   ├── dyadic.rs                         # I256 limb math, Q32_32, Q64_64, CFixQ64, 96-bit Q32.64 wrap/checks
│   │   ├── fft.rs                            # Compile-time 120-bit half-angle twiddles & depth-9/10 splitfft/mergefft
│   │   ├── ldl.rs                            # INVQ_WIDE_64 safe Q32.64 scaling & division-free RECIP/SQRT_FUSED
│   │   └── sampler.rs                        # Constant-time Horner exp(-r), strict BerExp, 18-entry 72-bit RCDT, norm gate
│   └── tests/parity_and_bench.rs             # Bit-exact Lean 4 differential parity suite & release micro-benchmarks
├── docs/FIPS206_TECHNICAL_NOTE.md            # Formal NIST FIPS 206 Public Comment & IACR ePrint technical note
├── CITATION.cff                              # Citation File Format 1.2.0 metadata
├── LICENSE-APACHE                            # Apache License 2.0
└── LICENSE-MIT                               # MIT License
```

## All 58 Foundationally Audited Lean 4.36.0 Theorems

Every theorem below is audited in [`ArcheFN/AxiomAudit.lean`](ArcheFN/AxiomAudit.lean) and depends **strictly** on `{propext, Classical.choice, Quot.sound}`.

| # | Module | Theorem | Formal Guarantee |
|---:|:---|:---|:---|
| 1 | `Fixed.DyadicQ` | `FixQ.mulFloor_error_bound` | `0 <= a*b - mulFloor(a,b) < 2^(-F)` |
| 2 | `Fixed.DyadicQ` | `FixQ.mulRoundNearest_error_bound` | `\|mulRoundNearest(a,b) - a*b\| <= 2^(-(F+1))` (exact half-ULP) |
| 3 | `Fixed.DyadicQ` | `FixQ.halveFloor_tight_error_bound` | `0 <= a/2 - halveFloor(a) <= 2^(-(F+1))` |
| 4 | `Fixed.DyadicQ` | `FixQ.halveFloor_error_bound` | `\|halveFloor(a) - a/2\| <= 2^(-F)` and exact on even `raw` |
| 5 | `Fixed.DyadicQ` | `FixQ.fixQ_mul_no_overflow` | Closed-form signed `W`-bit non-overflow for `mulRoundNearest` |
| 6 | `Fixed.DyadicQ` | `FixQ.q64_64_mul_no_overflow` | `\|a.raw\|, \|b.raw\| < 2^95 => inSignedBits 128` |
| 7 | `Fixed.DyadicQ` | `FixQ.q32_32_mul_no_overflow` | `\|a.raw\|, \|b.raw\| < 2^47 => inSignedBits 64` |
| 8 | `Fixed.DyadicQ` | `CFixQ.cmulRound_linf_error_bound` | Exact-input complex multiplication `L_infinity` error `<= 2^(-F)` |
| 9 | `Fixed.DyadicQ` | `CFixQ.cmulRound_perturbed_error_bound` | Propagated first-order + bilinear complex error envelope |
| 10 | `FFT.SplitFFTBounds` | `CplxQ.inDisk_add` | Pure-rational Euclidean disk triangle inequality via Lagrange identity |
| 11 | `FFT.SplitFFTBounds` | `CplxQ.inDisk_mul` | Complex disk multiplicativity via Brahmagupta-Fibonacci identity |
| 12 | `FFT.SplitFFTBounds` | `isUnitTwiddle_implies_subUnit` | `re^2 + im^2 = 1 => \|re\|, \|im\| <= 1` and `\|re\| + \|im\| <= 3/2` |
| 13 | `FFT.SplitFFTBounds` | `mergeStep_splitStep_inv` | Exact butterfly inversion `mergeStep(zeta, splitStep(zeta, x0, x1)) = (x0, x1)` |
| 14 | `FFT.SplitFFTBounds` | `splitStepFix_error_le` | One-level `splitfft` `L_infinity` fixed-point butterfly recurrence |
| 15 | `FFT.SplitFFTBounds` | `mergeStepFix_error_le` | One-level `mergefft` `L_infinity` fixed-point butterfly recurrence |
| 16 | `FFT.SplitFFTBounds` | `splitStepFix_disk_bound` | Unitary-disk `splitfft` step recurrence (zero amplitude blowup) |
| 17 | `FFT.SplitFFTBounds` | `mergeStepFix_disk_bound` | Unitary-disk `mergefft` step recurrence |
| 18 | `FFT.SplitFFTBounds` | `splitFFT_depth_error_bound` | Inductive depth-`k` `splitFFTTreeFix` error & `inSignedBits W` safety |
| 19 | `FFT.SplitFFTBounds` | `mergeFFT_depth_error_bound` | Inductive depth-`k` `mergeFFTTreeFix` error & `inSignedBits W` safety |
| 20 | `Security.RenyiDivergence` | `renyi2_ge_one` | Gibbs positivity `1 <= R_2(P \|\| Q)` over `ℚ` |
| 21 | `Security.RenyiDivergence` | `renyi2_quadratic_cancellation` | Exact linear-term vanishing & `R_2(P \|\| Q) <= 1 + eta^2` |
| 22 | `Security.RenyiDivergence` | `renyiPowSum_prod_multiplicative` | Multiplicativity of `R_a^(a-1)` across independent products |
| 23 | `Security.RenyiDivergence` | `renyi2_iid_pow` | Exact `N`-fold composition `R_2(P^N \|\| Q^N) = R_2(P \|\| Q)^N` |
| 24 | `Security.RenyiDivergence` | `renyi2_data_processing_event_bound` | `P(E)^2 <= R_2(P \|\| Q) * Q(E)` for any forgery event `E` |
| 25 | `Security.RenyiDivergence` | `renyiPowSum_data_processing_event_bound` | General integer-order `a >= 1` event bound `P(E)^a <= R_a^(a-1) * Q(E)^(a-1)` |
| 26 | `Security.RenyiDivergence` | `renyi_linear_vs_quadratic_cliff_lemma` | Rational `(1 + eps)^N` lower/upper cliff bounds |
| 27 | `Profile.FIPS206Cert` | `q32_32_signing_renyi_catastrophe` | `CVE-2026-77382` class: 1-ULP `Q32.32` signing explodes `R_2 > 2^19` across `N1024 = 2^75` |
| 28 | `Profile.FIPS206Cert` | `q32_32_depth10_renyi_catastrophe` | Depth-10 `Q32.32` FFT error explodes `R_2 > 2^39` (`> 500,000 * 2`) |
| 29 | `Profile.FIPS206Cert` | `fips206_q64_64_full_modulus_no_overflow` | Full-modulus `q = 12,289` 128-bit zero-overflow across depth 10 |
| 30 | `Profile.FIPS206Cert` | `fips206_fn512_q64_64_certified` | End-to-end `FN-DSA-512` `Q64.64` `R_2 < 1 + 2^(-19) < 2` certification |
| 31 | `Profile.FIPS206Cert` | `fips206_fn1024_q64_64_certified` | End-to-end `FN-DSA-1024` `Q64.64` `R_2 < 1 + 2^(-17) < 2` certification |
| 32 | `Sampling.BerExpAndSamplerZ` | `expNegPoly_alternating_sandwich` | Odd/even partial-sum sandwich & `<= r^(d+1)/(d+1)!` remainder on `[0, 1]` |
| 33 | `Sampling.BerExpAndSamplerZ` | `expNegPoly_ln2_remainder_cert` | `< 2^(-36)` (`d = 12`) and `< 2^(-52)` (`d = 16`) on `r <= 7/10` |
| 34 | `Sampling.BerExpAndSamplerZ` | `hornerFix64_error_le` | `Q64.64` Horner evaluation perturbation `<= m * (eps_c + 2^(-65))` |
| 35 | `Sampling.BerExpAndSamplerZ` | `berExp_saturate63_renyi_catastrophe` | `BerExp` `s >= 64 -> 63` shift saturation gives single-sample `R_2 >= 1024` |
| 36 | `Sampling.BerExpAndSamplerZ` | `berExp_saturate63_concrete_witness` | Normalized 2-state probability witness with `R_2 > 1000` at `s = 140` |
| 37 | `Sampling.BerExpAndSamplerZ` | `berExp_strict_reject_bounded_error` | Strict `s >= 64 -> 0` masking bounds error `<= 2^(-64)` with zero inflation |
| 38 | `Sampling.BerExpAndSamplerZ` | `renyi2_conditional_rejection_bound` | Centered acceptance-conditioned `R_2` bound on arbitrary norm event `A` |
| 39 | `Sampling.BerExpAndSamplerZ` | `fips206_rejection_conditioned_security_preserved` | Conditioned `R_2^Qs < 2` across `2^64` accepted FIPS 206 signatures |
| 40 | `LDL.FusedOpsAndOverflow` | `wrapSigned96_eq_of_safe` | `Q32_64_safe z => wrapSigned96(z.raw) = z.raw` |
| 41 | `LDL.FusedOpsAndOverflow` | `q32_64_mul_F_before_div_q_overflows` | `x = 12,289, F = 200,000` overflows 96-bit `Q32.64` if multiplied before `1/q` |
| 42 | `LDL.FusedOpsAndOverflow` | `invQWide64_error_bound` | `\|invQWide64 - 1/12289\| <= 2^(-65)` |
| 43 | `LDL.FusedOpsAndOverflow` | `q32_64_scale_invq_first_no_overflow_and_kat_equiv` | Scaling by `invQWide64` first is overflow-free & bit-identical `Q32.64 == Q64.64` |
| 44 | `LDL.FusedOpsAndOverflow` | `newtonRecip_error_identity` | Quadratic Newton reciprocal identity `1 - d * y' = (1 - d * y)^2` |
| 45 | `LDL.FusedOpsAndOverflow` | `newtonRecipIter_error_pow` | `k`-step contraction `1 - d * y_k = (1 - d * y_0)^(2^k)` |
| 46 | `LDL.FusedOpsAndOverflow` | `newtonSqrt_error_identity` | Quadratic Heron residual `(y')^2 - d = (y^2 - d)^2 / (4 * y^2)` |
| 47 | `LDL.FusedOpsAndOverflow` | `newtonRecipIter_analytic_fips206_bound` | 7 iterations from `16/41` achieve `< 2^(-106)` across `[(5/4)^2, 2^2]` |
| 48 | `LDL.FusedOpsAndOverflow` | `newtonSqrtIter_analytic_fips206_bound` | 6 iterations from `13/8` achieve `< 2^(-125)` across `[(5/4)^2, 2^2]` |
| 49 | `LDL.FusedOpsAndOverflow` | `ffldl_fused_vs_unfused_perturbation_separation` | Separates fused `eta <= 2^(-54)` from unfused 32-bit `eta >= 2^(-28)` |
| 50 | `LDL.FusedOpsAndOverflow` | `unfused_q32_64_fails_nist_2pow64_budget` | Unfused `eta >= 2^(-32)` fails `R_2 <= 2` already at `2^55 < 2^64` signatures |
| 51 | `LDL.FusedOpsAndOverflow` | `fused_q32_64_exceeds_2pow96_signatures` | Fused `eta <= 2^(-54)` preserves `R_2 <= 2` across `2^96` signatures |
| 52 | `Security.ZeroAssumptionRenyi` | `tailSplit_optionPMF_isProb` | Finite `Option ι` core + collapsed-tail normalization without infinite sums |
| 53 | `Security.ZeroAssumptionRenyi` | `tail_hit_prob_le_mul` | Pure-rational Bernoulli union bound `1 - (1 - p_tail)^N <= N * p_tail` |
| 54 | `Security.ZeroAssumptionRenyi` | `iid_tail_complement_prob_le_mul` | Exact `N`-sample tail-complement mass on `Fin N -> Option ι` |
| 55 | `Security.ZeroAssumptionRenyi` | `renyi2Sum_sub_quadratic_bound` | Exact sub-probability quadratic identity & `<= 1 + eps_tail + eta^2` |
| 56 | `Security.ZeroAssumptionRenyi` | `zero_assumption_finite_tail_event_security` | Unconditional `N`-sample forgery probability bounds without summability axioms |
| 57 | `Security.ZeroAssumptionRenyi` | `fips206_fn512_zero_assumption_tail_cert` | `FN-DSA-512` tail split: `N512 * eps_tail <= 2^(-54)` and `R_2 < 2` |
| 58 | `Security.ZeroAssumptionRenyi` | `fips206_fn1024_zero_assumption_tail_cert` | `FN-DSA-1024` tail split: `N1024 * eps_tail <= 2^(-53)` and `R_2 < 2` |

## `#![no_std]` Constant-Time Rust Reference Kernel (`rust/arche-fn-core`)

`arche-fn-core` implements the verified Lean 4 integer definitions bit-for-bit with `#![no_std]`, `#![forbid(unsafe_code)]`, zero external dependencies in `Cargo.toml`, zero floating-point types or instructions, and branchless constant-time execution in `ber_exp_strict_q64_64`, `base_sampler_rcdt_ct`, `newton_recip_fused_q64_64`, `newton_sqrt_fused_q64_64`, and `check_fips206_sig_norm`.

### Measured Release Micro-Benchmarks (Apple Silicon, `rustc 1.100.0 --release`)

| Kernel Operation | Format / Domain | Latency (`us/op`) | Latency (`ns/op`) | Accuracy / Property |
| :--- | :--- | ---: | ---: | :--- |
| `split_fft_q64_64_512` (`n = 512, k = 9`) | `CFixQ64` (`Q64.64`) | `16.668` | `16,668.01` | Round-trip max `23,766` ULPs (`< 2^(-49.4)`) |
| `merge_fft_q64_64_512` (`n = 512, k = 9`) | `CFixQ64` (`Q64.64`) | `15.367` | `15,367.01` | Zero signed 128-bit overflow on `[-6144, 6144]` |
| `split_fft_q64_64_1024` (`n = 1024, k = 10`) | `CFixQ64` (`Q64.64`) | `36.478` | `36,478.00` | Round-trip max `25,714` ULPs (`< 2^(-49.3)`) |
| `merge_fft_q64_64_1024` (`n = 1024, k = 10`) | `CFixQ64` (`Q64.64`) | `33.468` | `33,468.08` | Zero signed 128-bit overflow on `[-6144, 6144]` |
| `newton_recip_fused_q64_64` | Wide `Q7.120 -> Q64.64` | `0.049` | `49.29` | `< 2^(-63)` across `[(5/4)^2, 2^2]`, zero `div` |
| `newton_sqrt_fused_q64_64` | Wide `Q7.120 -> Q64.64` | `0.291` | `291.32` | `< 2^(-63)` across `[(5/4)^2, 2^2]`, zero `div` |
| `horner_exp_neg_q64_64` + `ber_exp_strict_q64_64` | Degree-16 `Q64.64` | `0.036` | `36.72` | `<= 17` ULPs vs 120-bit Maclaurin, `s >= 64 -> 0` |
| `ber_exp_strict_q64_64` (shift + mask) | Branchless `Q64.64` | `0.000` | `0.85` | Constant-time `s >= 64 -> 0` shift-saturation immunity |
| `base_sampler_rcdt_ct` | 18-entry 72-bit RCDT | `0.004` | `4.55` | Branchless full-table scan (`z in 0..=18`) |

## Offline Reproduction & Foundational Axiom Audit

```bash
# 1. Build all Lean 4.36.0 proof modules and run strict zero-warning axiom audit (58/58 theorems)
lake build
lake env lean -DwarningAsError=true ArcheFN/AxiomAudit.lean

# 2. Build and run the zero-float #![no_std] Rust parity suite and release micro-benchmarks
cargo build --manifest-path rust/arche-fn-core/Cargo.toml --offline --release
cargo test --manifest-path rust/arche-fn-core/Cargo.toml --offline --release -- --nocapture
```

Every line printed by `lake env lean -DwarningAsError=true ArcheFN/AxiomAudit.lean` verifies strictly:
```text
'ArcheFN.<theorem_name>' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Citation

Metadata is provided in [`CITATION.cff`](CITATION.cff) (CFF 1.2.0):

```bibtex
@software{dong2026archefn,
  author       = {Dong, Stella Tingjin},
  title        = {{ArcheFN}: Zero-Float Lean 4 Verification and Constant-Time Fixed-Point Reference Kernel for {NIST FIPS 206} ({FN-DSA})},
  version      = {0.3.0},
  year         = {2026},
  month        = dec,
  note         = {Independent Researcher, ORCID: 0009-0003-0636-4761},
  license      = {Apache-2.0 OR MIT}
}
```

## License

Copyright (c) 2026 Stella Tingjin Dong.

Dual-licensed under either the [Apache License, Version 2.0](LICENSE-APACHE) or the [MIT License](LICENSE-MIT), at your option.
