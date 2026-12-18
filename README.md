# ArcheFN (`v1.0.0`)

**Zero-Float Lean 4.36.0 Formal Verification & `#![no_std]` Constant-Time End-to-End Fixed-Point Engine for NIST FIPS 206 (`FN-DSA-512` & `FN-DSA-1024`)**

- **Founder & Principal Architect:** Stella Tingjin Dong (Arche & Logos Research · Universal Axioms, Deterministic Causal Runtimes & Machine-Verified Systems · ORCID: [0009-0003-0636-4761](https://orcid.org/0009-0003-0636-4761))
- **Website & Commercial Inquiries:** [arche-research.org](https://arche-research.org) · [Logos (Universal Causal Runtime, Launching April 2027)](https://arche-research.org/#mandate) · [Enterprise & Grants](https://arche-research.org/#engage) · [`enterprise@arche-research.org`](mailto:enterprise@arche-research.org)
- **Toolchain:** Lean `v4.36.0` + Mathlib `v4.36.0` (`6,075` LOC, `76/76` foundationally audited theorems) & Rust `edition = "2021"` (`4,478` LOC, `#![no_std]`, `#![forbid(unsafe_code)]`, zero crate dependencies, zero `alloc`, zero hardware `div`)
- **Double-Blind KAT Verification:** `54/54` end-to-end `FN-DSA-512` / `FN-DSA-1024` signatures on real Pornin-Prest NTRU keys independently cross-verified by a zero-shared-code Python 3 stdlib oracle (`scripts/verify_fndsa_e2e_oracle.py`, `821` Python LOC)
- **License:** Dual-licensed under `Apache-2.0 OR MIT` ([`LICENSE-APACHE`](LICENSE-APACHE), [`LICENSE-MIT`](LICENSE-MIT))
- **Archival DOI:** [`10.5281/zenodo.25324737`](https://doi.org/10.5281/zenodo.25324737) (Concept DOI: [`10.5281/zenodo.25324736`](https://doi.org/10.5281/zenodo.25324736))
- **Technical Specification:** [`docs/FIPS206_TECHNICAL_NOTE.md`](docs/FIPS206_TECHNICAL_NOTE.md)

### Headline Impact (`Prior Fixed-Point Cliffs → ArcheFN v1.0.0`)

| Metric | Prior Ecosystem / Literature Risk | **`ArcheFN v1.0.0`** | Structural Gain |
| :--- | :--- | :--- | :--- |
| **NIST FIPS 206 On-Wire Footprint** | `ML-DSA-44` (`3,732 B`) · `SLH-DSA` (`7,888 B`) · FPU blocked HSMs | **`1,563 B`** (`897 B` PK + `666 B` sig) · **`0` floats / `0 B` heap / `0` hw `div`** | **Unlocks `2.39×–5.05×` smaller PQ signatures for FPU-less silicon** |
| **Signature Security Lifetime** (`ePrint 2026/2431`) | Unfused `Q32.64` breaches `R₂ ≤ 2` at **`2⁵⁵ < 2⁶⁴`** | Analytic Newton fused `ffLDL` certifies **`2⁹⁶` signatures** | **`+41` bits rescued · `+32b` past NIST `2⁶⁴` lifetime** |
| **Active Vulnerability Cliffs Refuted** | `CVE-2026-77382` (`R₂ > 2³⁹`) · `c-fn-dsa` `s≥64→63` (`R₂ ≥ 1,024`) | Strict `1/q`-first `Q32.64 == Q64.64` + **`0.88 ns`** branchless masking | **Formal proof of catastrophe + `0`-bit KAT parity fix** |
| **End-to-End Rust Throughput & Blind Audit** | Floating-point FPU / empirical sweeps / unproved infinite-series axioms | **`563.38 μs`** sign (`1,774/s`) · **`27.50 μs`** verify (**`36,365/s`**) | **`54/54` blind KATs · `24/24` tamper rejects · `0 Real`, `0 tsum`** |

## Orthogonal Verification Topology & Crypto-Agility (`Arche` Series I)

`ArcheFN` is **Pillar III** of [`Arche`](https://github.com/arche-research) Series I (`17,577` total Lean 4.36.0 LOC, `181/181` declarations audited strictly over `{propext, Classical.choice, Quot.sound}` — zero `sorry`, zero `Float`/`Real`, zero `native_decide`):

<p align="center">
  <a href="https://arche-research.org/#trilogy">
    <img src="https://raw.githubusercontent.com/arche-research/.github/main/assets/arche-trilogy-architecture.svg" alt="Arche Series I Orthogonal Verification Topology and Heterogeneous Crypto-Agility" width="100%" />
  </a>
</p>

| Pillar | Project | Orthogonal Domain | Mathematical Foundation & Cross-Pillar Bridge |
| :--- | :--- | :--- | :--- |
| **Pillar I** | [`ArcheFold`](https://github.com/arche-research/arche-fold) (`v1.1.0`) | Information-Theoretic Code-Based IOPP (`Folded-RS`) | KoalaBear $\mathbb{F}_{p^{12}}$ arc-sampled Folded-RS MCA (`5,465` LOC, `37/37` thms; $\leftrightarrow$ bridged to Pillar II via `Northstar`) |
| **Pillar II** | [`ArcheLat`](https://github.com/arche-research/arche-lat) (`v1.0.0`) | Cyclotomic Lattice Folding & Verifiable FHE | Cyclotomic $R_q = \mathbb{Z}_q[X]/(X^d+1)$, tight challenges (`4.13×`), Rényi-2 blinding (`k=28→5`, `5.86×` faster) & `Northstar` $\mathbb{F}_{p^{12}}$ bridge (`6,037` LOC, `68/68` decls) |
| **Pillar III** | **[`ArcheFN`](https://github.com/arche-research/arche-fn)** *(this repo, `v1.0.0`)* | **NIST FIPS 206 Zero-Float Signatures (`FN-DSA`)** | Zero-float `Q64.64` NTRU fixed-point signing (`2⁵⁵→2⁹⁶` sigs, `563/27.5 μs`, `6,075` LOC, `76/76` thms; $\leftrightarrow$ shares pure-$\mathbb{Q}$ Rényi-2 calculus with Pillar II) |

> **Architecture Note — Homologous Verification Kernel, Heterogeneous Crypto-Agility:** All three Series I pillars share one Lean 4.36.0 bare-kernel verification substrate while decoupling hardness assumptions. In the **Nominal Performance Regime** (`Lattice + Code-Based IOPP`), `ArcheFN` + `ArcheLat` + `ArcheFold` maximize bandwidth and latency efficiency. In a **Lattice-Fallback Regime** (`Lattice-Free: Code + Hash`), because **`ArcheFold` itself is information-theoretically sound—assuming neither lattices nor hashes in its core proof** (symmetric hashing enters only via Merkle/Fiat–Shamir SNARK compilation)—systems can decouple `ArcheLat` and `ArcheFN` while retaining the same Lean 4 trust base and pairing `ArcheFold` with hash-based signature primitives.

## Overview

`ArcheFN v1.0.0` provides an end-to-end, 100% zero-float (`ℤ`, `ℕ`, and `ℚ` only — zero IEEE-754 floating-point types, zero irrational analysis imports, zero `sorry`, zero custom axioms, and zero `native_decide`) formalization of fixed-point arithmetic, negacyclic `splitfft`/`mergefft` error propagation, range-reduced fused `ffLDL` tree construction and reciprocal/square-root contraction, `BerExp`/`SamplerZ` discrete Gaussian sampling, zero-assumption Rényi divergence (`R_2` / `R_a`) security preservation, NTRU GPV ring congruences over `ℤ[X]/(X^n + 1)`, and canonical Golomb-Rice `s_2` non-malleability for NIST FIPS 206 (`FN-DSA-512` and `FN-DSA-1024`), paired with a bit-exact `#![no_std]` constant-time Rust signing and verification engine (`rust/arche-fn-core`).

### Five Pillars of NIST FIPS 206 Fixed-Point Security & End-to-End Closure in `ArcheFN v1.0.0`

1. **`CVE-2026-77382` (32-Bit Fractional Sampler Precision Cliff) & `BerExp` `s >= 64 -> 63` Shift-Saturation Catastrophe**
   `ArcheFN/Profile/FIPS206Cert.lean` formally refutes 32-bit fractional signing/sampling precision (`Q32.32`, `~2^(-33)` — the precision cliff exposed by `CVE-2026-77382` in `falcon-rust < 0.2.0`), proving `R_2 > 2^19` to `> 2^39` across `N1024 = 2^75` leaf samples (`q32_32_signing_renyi_catastrophe`, `q32_32_depth10_renyi_catastrophe`). Alongside this, `ArcheFN/Sampling/BerExpAndSamplerZ.lean` proves constructively (`berExp_saturate63_renyi_catastrophe`, `berExp_saturate63_concrete_witness`) that clamping dyadic shift counts `s >= 64` to `63` inflates tail state `s = 140` from `<= 2^(-140)` to `>= 2^(-65)`, exploding single-sample Rényi-2 divergence past `1024 > 1000 >> 2`; conversely, `berExp_strict_reject_bounded_error` proves that strict `s >= 64 -> 0` masking incurs at most `2^(-64)` additive tail truncation with zero `P > Q` inflation, implemented branchlessly in `ber_exp_strict_q64_64`.
2. **Outer Signature Rejection-Loop Conditioning (`L_infinity <= 840`, `‖s‖_2^2 <= beta_2^2`)**
   `ArcheFN/Sampling/BerExpAndSamplerZ.lean` proves (`renyi2_conditional_rejection_bound`, `fips206_rejection_conditioned_security_preserved`) a sharp centered conditional Rényi-2 inequality `R_2(P|_A || Q|_A) <= 1 + (R_2(P || Q) - 1) * (Q(A) / P(A)^2)` with `Q(A) / P(A)^2 <= 1 / (Q(A) * (1 - eta)^2)`, certifying `< 1` bit security loss across all `2^64` accepted signatures under NIST FIPS 206 norm gates (`beta_2^2 = 34,034,726` for `FN-DSA-512`; `beta_2^2 = 70,265,242` for `FN-DSA-1024`; `L_infinity <= 840`).
3. **`Q32.64` Order-of-Operations Overflow, Analytic `RECIP_FUSED` / `SQRT_FUSED` & `> 2^96` Signature Rescue**
   `ArcheFN/LDL/FusedOpsAndOverflow.lean` exhibits realistic FN-DSA operands (`x = 12,289`, `F = 200,000`) proving that multiplying `x * F` before scaling by `1 / q` overflows signed 96-bit `Q32.64` (`2,457,800,000 >= 2^31`, `q32_64_mul_F_before_div_q_overflows`), whereas scaling by `invQWide64` (`1,501,077,717,772,768`) first stays strictly inside `Q32_64_safe` and produces **bit-identical raw output to 128-bit `Q64.64`** (`q32_64_scale_invq_first_no_overflow_and_kat_equiv`). It further closes the empirical gap in `ePrint 2026/1531` (Sec. 7.5) via pure analytic Newton contraction bounds on `[(5/4)^2, 2^2]` (`< 2^(-106)` reciprocal, `< 2^(-125)` square root) and proves why unfused `Q32.64` (`ePrint 2026/2431`) breaches `R_2 <= 2` at `2^55 < 2^64` signatures (`unfused_q32_64_fails_nist_2pow64_budget`) while fused rounding (`eta_fused <= 2^(-54)`) preserves `R_2 <= 2` across **`2^96` signatures** (`+32` bits beyond NIST's `2^64` target, `fused_q32_64_exceeds_2pow96_signatures`).
4. **Zero-Assumption Finite-Core + Collapsed-Tail Rényi Calculus (Closing `ePrint 2026/2902`)**
   `ArcheFN/Security/ZeroAssumptionRenyi.lean` eliminates all infinite-series summability assumptions over `ℤ` via a finite `Option ι` core-plus-tail probability split (`tailSplitOptionPMF`), proving the exact sub-probability identity `renyi2Sum_sub P_fin Q_fin = 1 + q_tail - 2 * p_tail + sum Q_fin * (P_fin / Q_fin - 1)^2` and certifying `FN-DSA-512` (`N512 * eps_tail <= 2^(-54)`) and `FN-DSA-1024` (`N1024 * eps_tail <= 2^(-53)`, `(renyi2Sum_sub P_fin Q_fin)^N1024 < 1 + 2^(-16) < 2`) purely over `ℚ`.
5. **End-to-End `FN-DSA-512` / `FN-DSA-1024` Algebraic, Range-Reduced `ffLDL`, Codec & 54-KAT Double-Blind Closure (`Module 8` + `arche-fn-core v1.0.0`)**
   `ArcheFN/EndToEnd/FFSamplingAndSign.lean` proves exact negacyclic ring laws on `ℤ[X]/(X^n + 1)` (`negacyclicPoly_mul_comm`, `negacyclicPoly_mul_assoc`), the division-free NTRU GPV verification congruence `s_1 + s_2 * h ≡ c (mod 12289)` (`ntru_gpv_verify_congruence`), `2 x 2` Hermitian `ffLDL` factorization and determinant conservation (`|f*G - g*F|^2 = q^2`), division-free positive dyadic range reduction `(0, infinity) -> [25/16, 4]` via `invSqrt2Q120` (`|invSqrt2Q120^2 - 1/2| < 2^(-119)`), canonical Golomb-Rice `s_2` injectivity and strict `-0` rejection (`s2_coeff_neg_zero_rejected`), and capstone theorems `archefn_v1_fn512_end_to_end_certified` and `archefn_v1_fn1024_end_to_end_certified`. On the Rust side, `arche-fn-core v1.0.0` executes full `#![no_std]` zero-float `SHAKE256` (`FIPS 202`), `HashToPoint`, mod-`12289` negacyclic NTT (`psi_2048 = 7`, `psi_1024 = 49`), `ffLDL` secret-key expansion, constant-time bimodal `SamplerZ` / `ffSampling`, and fixed-size (`666 B` / `1,280 B`) Golomb-Rice signing and verification across 54 double-blind verified KATs.

## Repository Architecture (`11,374` Total Source & Test LOC)

```text
arche-fn/
├── ArcheFN.lean                              # Root Lean 4.36.0 umbrella module (13 LOC)
├── ArcheFN/
│   ├── Fixed/DyadicQ.lean                    # Module 1: FixQ F (Q32.32, Q64.64), CFixQ F, overflow & ULP bounds (567 LOC)
│   ├── FFT/SplitFFTBounds.lean               # Module 2: Unitary disk calculus & depth-k splitfft/mergefft trees (1,347 LOC)
│   ├── Security/RenyiDivergence.lean         # Module 3: Pure-rational R_2/R_a, quadratic cancellation, i.i.d. power (481 LOC)
│   ├── Profile/FIPS206Cert.lean              # Module 4: Q32.32 catastrophe vs Q64.64 FN-DSA-512/1024 certs (417 LOC)
│   ├── Sampling/BerExpAndSamplerZ.lean       # Module 5: Alternating Taylor, BerExp shift-saturation, rejection conditioning (705 LOC)
│   ├── LDL/FusedOpsAndOverflow.lean          # Module 6: Q32.64 1/q-first KAT, analytic Newton LDL, 2^96 rescue (527 LOC)
│   ├── Security/ZeroAssumptionRenyi.lean     # Module 7: Finite-core + Option tail-split Renyi security (630 LOC)
│   ├── EndToEnd/FFSamplingAndSign.lean       # Module 8: Z[X]/(X^n+1) GPV, 2x2 ffLDL, range reduction, codec & E2E certs (1,274 LOC)
│   └── AxiomAudit.lean                       # Transitive #print axioms audit across all 76 flagship theorems (114 LOC)
├── rust/arche-fn-core/
│   ├── Cargo.toml                            # Zero-dependency #![no_std] Rust crate manifest (v1.0.0)
│   ├── src/
│   │   ├── lib.rs                            # #![no_std] #![forbid(unsafe_code)] public API & FIPS 206 constants (78 LOC)
│   │   ├── dyadic.rs                         # I256 limb math, Q32_32, Q64_64, CFixQ64, 96-bit Q32.64 wrap/checks (424 LOC)
│   │   ├── fft.rs                            # Compile-time 120-bit half-angle twiddles & depth-9/10 splitfft/mergefft (226 LOC)
│   │   ├── ldl.rs                            # INVQ_WIDE_64 scaling & division-free range-reduced RECIP/SQRT_FUSED (208 LOC)
│   │   ├── sampler.rs                        # Constant-time Horner exp(-r), strict BerExp, 18-entry 72-bit RCDT, norm gate (179 LOC)
│   │   ├── sha3.rs                           # Pure-integer FIPS 202 Keccak-f[1600], incremental Shake256 & HashToPoint (236 LOC)
│   │   ├── ntt.rs                            # Mod-12289 negacyclic NTT/INTT (psi_1024 = 49, psi_2048 = 7) & centered s1 (272 LOC)
│   │   ├── codec.rs                          # Fixed-size PK (897/1793 B) & Golomb-Rice sig (666/1280 B) codec with -0 reject (323 LOC)
│   │   └── sign.rs                           # Stack-safe ExpandedKey512/1024, ffLDL, CT bimodal SamplerZ, ffSampling, sign/verify (992 LOC)
│   └── tests/
│       ├── parity_and_bench.rs               # Bit-exact Lean 4 differential parity suite & kernel micro-benchmarks (666 LOC)
│       └── e2e_fndsa_kat.rs                  # 54 E2E KATs, Q32.64==Q64.64 parity, 10 tamper probes & E2E benchmarks (874 LOC)
├── scripts/
│   ├── gen_ntru_test_keys.py                 # Zero-float Pornin-Prest NTRU keypair generator (f*G - g*F = 12289) (405 LOC)
│   └── verify_fndsa_e2e_oracle.py            # Zero-shared-code double-blind Python 3 stdlib verification oracle (416 LOC)
├── tests/fixtures/
│   ├── fndsa_ntru_keys.json                  # 3 real FN-DSA-512 + 3 real FN-DSA-1024 Pornin-Prest NTRU keypairs
│   └── archefn_v1_54kat_receipt.json         # 54 deterministic E2E FN-DSA-512/1024 signature KAT receipts
├── docs/FIPS206_TECHNICAL_NOTE.md            # Formal NIST FIPS 206 Public Comment & IACR ePrint technical note
├── CITATION.cff                              # Citation File Format 1.2.0 metadata (v1.0.0)
├── LICENSE-APACHE                            # Apache License 2.0
└── LICENSE-MIT                               # MIT License
```

## All 76 Foundationally Audited Lean 4.36.0 Theorems

Every theorem below is audited in [`ArcheFN/AxiomAudit.lean`](ArcheFN/AxiomAudit.lean) and depends **strictly** on subsets of `{propext, Classical.choice, Quot.sound}`.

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
| 59 | `EndToEnd.FFSamplingAndSign` | `negacyclicPoly_mul_comm` | Commutativity `a * b = b * a` in `ℤ[X] / (X^n + 1)` |
| 60 | `EndToEnd.FFSamplingAndSign` | `negacyclicPoly_mul_assoc` | Associativity `(a * b) * c = a * (b * c)` in `ℤ[X] / (X^n + 1)` |
| 61 | `EndToEnd.FFSamplingAndSign` | `negacyclicPoly_left_distrib` | Exact left distributivity over `add` and `sub` in `ℤ[X] / (X^n + 1)` |
| 62 | `EndToEnd.FFSamplingAndSign` | `negacyclicPoly_one_mul` | Multiplicative identity `1 * a = a` and `a * 1 = a` (`0 < n`) |
| 63 | `EndToEnd.FFSamplingAndSign` | `ntru_public_key_F_congruence` | Division-free `f * h ≡ g (mod q)` and `F * h ≡ G (mod q)` from `f*G - g*F = q` |
| 64 | `EndToEnd.FFSamplingAndSign` | `ntru_gpv_verify_congruence` | Exact GPV congruence `((s_1 + s_2 * h).coeff i) % q = (c.coeff i) % q` |
| 65 | `EndToEnd.FFSamplingAndSign` | `ffldl_2x2_exact_factorization` | Exact `2 x 2` Hermitian `ffLDL` identity `L * D * L* = G` over `CplxQ` |
| 66 | `EndToEnd.FFSamplingAndSign` | `ffldl_2x2_det_conservation` | `d_0 * d_1 = g_00 * g_11 - \|g_01\|^2` and strict positivity preservation |
| 67 | `EndToEnd.FFSamplingAndSign` | `ntru_gram_2x2_det_eq_norm_sq` | Exact NTRU Gram determinant `g_00 * g_11 - \|g_01\|^2 = \|f*G - g*F\|^2` |
| 68 | `EndToEnd.FFSamplingAndSign` | `dyadic_recip_range_reduction_sound` | Power-of-two shift reduction `(0, infinity) -> [25/16, 4]` preserves `< 2^(-106)` |
| 69 | `EndToEnd.FFSamplingAndSign` | `invSqrt2_q120_sq_error_bound` | 120-bit rational `invSqrt2Q120` satisfies `\|invSqrt2Q120^2 - 1/2\| < 2^(-119)` |
| 70 | `EndToEnd.FFSamplingAndSign` | `dyadic_sqrt_range_reduction_sound` | Even-shift + `invSqrt2Q120` folding preserves `\|y^2 - d\| < 2^(-116) * (2^e)^2` |
| 71 | `EndToEnd.FFSamplingAndSign` | `ffSampling_leaf_count` | Recursive `ffSamplingLeaves` equals `1024` (`512`) and `2048` (`1024`), matching `N512`/`N1024` |
| 72 | `EndToEnd.FFSamplingAndSign` | `s2_coeff_encode_decode_roundtrip` | Lossless canonical Golomb-Rice `s_2` round-trip on `[-2047, 2047]` |
| 73 | `EndToEnd.FFSamplingAndSign` | `s2_coeff_neg_zero_rejected` | Strict `-0` rejection (`none`) and injectivity on valid `GolombRiceToken`s |
| 74 | `EndToEnd.FFSamplingAndSign` | `fips206_norm_accepted_implies_s2_encodable` | Every norm-accepted `(s_1, s_2)` (`\|s_2 i\| <= 840 <= 2047`) encodes losslessly |
| 75 | `EndToEnd.FFSamplingAndSign` | `archefn_v1_fn512_end_to_end_certified` | Unified `FN-DSA-512` GPV congruence, codec, `Q32.64==Q64.64`, 128-bit FFT & `R_2` cert |
| 76 | `EndToEnd.FFSamplingAndSign` | `archefn_v1_fn1024_end_to_end_certified` | Unified `FN-DSA-1024` GPV congruence, codec, `Q32.64==Q64.64`, 128-bit FFT & `R_2` cert |

## `#![no_std]` Constant-Time Rust End-to-End Engine (`rust/arche-fn-core v1.0.0`)

`arche-fn-core` implements the verified Lean 4 integer definitions bit-for-bit with `#![no_std]`, `#![forbid(unsafe_code)]`, zero external dependencies in `Cargo.toml`, zero heap allocation (`no alloc`), zero floating-point types or instructions, and source-level branchless constant-time execution across `ber_exp_strict_q64_64`, `base_sampler_rcdt_ct`, `sampler_z_q64_64_ct`, `recip_pos_fused_q64_64`, `sqrt_pos_fused_q64_64`, and `check_fips206_sig_norm` (compiler-backend translation validation and empirical `dudect` TVLA are tracked in Milestones M2–M3).

### Measured End-to-End `FN-DSA` Benchmarks (Apple Silicon, `rustc 1.100.0 --release`)

| End-to-End Operation | Parameter Set | Wire Sizes (`PK` / `Sig`) | Mean Latency (`us/op`) | Throughput (`ops/s`) | Property |
| :--- | :--- | :--- | ---: | ---: | :--- |
| `expand_secret_key_512` | `FN-DSA-512` (`n = 512`) | `897 B` / `666 B` | `741.51` | `1,348` | Range-reduced `Q64.64` `ffLDL` + `sigma / sqrt(d)` leaves |
| `expand_secret_key_1024` | `FN-DSA-1024` (`n = 1024`) | `1,793 B` / `1,280 B` | `1,649.40` | `606` | Stack-safe caller-supplied `ExpandedKey1024` |
| `sign_fndsa_512_deterministic` | `FN-DSA-512` (`n = 512`) | `897 B` / `666 B` | `563.38` | `1,774` | `1/q`-first `Q32.64 == Q64.64` target, `1.00` mean GPV attempts |
| `sign_fndsa_1024_deterministic` | `FN-DSA-1024` (`n = 1024`) | `1,793 B` / `1,280 B` | `1,185.65` | `843` | `1/q`-first `Q32.64 == Q64.64` target, `1.00` mean GPV attempts |
| `verify_fndsa_512` | `FN-DSA-512` (`n = 512`) | `897 B` / `666 B` | `27.50` | `36,365` | `SHAKE256` + `NTT` (`psi_1024 = 49`) + strict `-0`/pad/norm check |
| `verify_fndsa_1024` | `FN-DSA-1024` (`n = 1024`) | `1,793 B` / `1,280 B` | `59.32` | `16,857` | `SHAKE256` + `NTT` (`psi_2048 = 7`) + strict `-0`/pad/norm check |

### Measured Kernel Primitive Micro-Benchmarks (Apple Silicon, `rustc 1.100.0 --release`)

| Kernel Operation | Format / Domain | Latency (`us/op`) | Latency (`ns/op`) | Accuracy / Property |
| :--- | :--- | ---: | ---: | :--- |
| `split_fft_q64_64_512` (`n = 512, k = 9`) | `CFixQ64` (`Q64.64`) | `16.70` | `16,700` | Round-trip max `23,766` ULPs (`< 2^(-49.4)`) |
| `merge_fft_q64_64_512` (`n = 512, k = 9`) | `CFixQ64` (`Q64.64`) | `15.51` | `15,510` | Zero signed 128-bit overflow on `[-6144, 6144]` |
| `split_fft_q64_64_1024` (`n = 1024, k = 10`) | `CFixQ64` (`Q64.64`) | `37.12` | `37,120` | Round-trip max `25,714` ULPs (`< 2^(-49.3)`) |
| `merge_fft_q64_64_1024` (`n = 1024, k = 10`) | `CFixQ64` (`Q64.64`) | `34.32` | `34,320` | Zero signed 128-bit overflow on `[-6144, 6144]` |
| `newton_recip_fused_q64_64` | Wide `Q7.120 -> Q64.64` | `0.050` | `49.97` | `<= 1` ULP on `[25/16, 4]`, `<= 2` ULPs on `[2^(-12), 32,000]`, zero `div` |
| `newton_sqrt_fused_q64_64` | Wide `Q7.120 -> Q64.64` | `0.299` | `298.90` | Division-free Heron/Newton + 120-bit `invSqrt2Q120`, zero `div` |
| `horner_exp_neg_q64_64` + `ber_exp_strict_q64_64` | Degree-16 `Q64.64` | `0.039` | `39.26` | `<= 17` ULPs vs 120-bit Maclaurin, `s >= 64 -> 0` |
| `ber_exp_strict_q64_64` (shift + mask) | Branchless `Q64.64` | `0.001` | `0.88` | Constant-time `s >= 64 -> 0` shift-saturation immunity |
| `base_sampler_rcdt_ct` | 18-entry 72-bit RCDT | `0.005` | `4.65` | Branchless full-table scan (`z in 0..=18`) |

## Offline Reproduction, 54-KAT Double-Blind Oracle & Foundational Axiom Audit

```bash
# 1. Build all 8 Lean 4.36.0 proof modules and run strict zero-warning axiom audit (76/76 theorems)
lake build
lake env lean -DwarningAsError=true ArcheFN/EndToEnd/FFSamplingAndSign.lean
lake env lean -DwarningAsError=true ArcheFN/AxiomAudit.lean

# 2. Build and run the zero-float #![no_std] Rust differential parity, 54-KAT E2E suite & benchmarks
cargo test --manifest-path rust/arche-fn-core/Cargo.toml --offline --release -- --nocapture

# 3. Independently verify all 6 NTRU keys, all 54 E2E KAT signatures & 14 tamper probes via Python 3 oracle
PYTHONDONTWRITEBYTECODE=1 python3 scripts/verify_fndsa_e2e_oracle.py
```

Every line printed by `lake env lean -DwarningAsError=true ArcheFN/AxiomAudit.lean` verifies strictly:
```text
'ArcheFN.<theorem_name>' depends on axioms: [propext, Classical.choice, Quot.sound]
```
(or the constructive subset `[propext, Quot.sound]`).

## Enterprise Licensing, FIPS 206 Migration & Grants

The reference Lean 4 formalization and portable `#![no_std]` Rust engine in this repository are dual-licensed under `Apache-2.0 OR MIT`. Hardware vendors, PKI/TLS operators, custody providers, and foundations seeking production deployment or `Logos` Early Access (April 2027) can engage **Arche & Logos Research** directly:

- **NIST FIPS 206 (`FN-DSA`) Production Migration & Embedded Hardening:** Custom integration into HSMs, hardware wallets, ARM Cortex-M4 / RISC-V / SGX-TDX / `wasm32`, higher-order side-channel masking, empirical `dudect`/TVLA compliance, and official FIPS 206 CAVP alignment.
- **Custom Formal Verification & Compiler Translation Validation:** Zero-`sorry` Lean 4 verification for post-quantum signature/KEM implementations and `Rust MIR / LLVM IR / assembly` equivalence auditing.
- **Enterprise Support, Commercial Distributions & Advisory:** Commercial SLAs, custom licensing for hardened embedded/masked modules, and NIST PQC standardization advisory retainers.
- **Public-Goods Ecosystem Grants:** Direct sponsorship for Milestones M1–M4 in [`docs/FIPS206_TECHNICAL_NOTE.md`](docs/FIPS206_TECHNICAL_NOTE.md).
- **Contact:** [arche-research.org/#engage](https://arche-research.org/#engage) · Enterprise & Licensing: [`enterprise@arche-research.org`](mailto:enterprise@arche-research.org) · Grants: [`grants@arche-research.org`](mailto:grants@arche-research.org) · Security & Standards: [`security@arche-research.org`](mailto:security@arche-research.org)

## Citation

Metadata is provided in [`CITATION.cff`](CITATION.cff) (CFF 1.2.0):

```bibtex
@software{dong2026archefn,
  author       = {Dong, Stella Tingjin},
  title        = {{ArcheFN}: Zero-Float Lean 4 Verification and End-to-End Constant-Time Fixed-Point Engine for {NIST FIPS 206} ({FN-DSA})},
  version      = {1.0.0},
  year         = {2026},
  month        = dec,
  doi          = {10.5281/zenodo.25324737},
  url          = {https://github.com/arche-research/arche-fn},
  note         = {Independent Researcher, ORCID: 0009-0003-0636-4761},
  license      = {Apache-2.0 OR MIT}
}
```

## License

Copyright (c) 2026 Stella Tingjin Dong.

Dual-licensed under either the [Apache License, Version 2.0](LICENSE-APACHE) or the [MIT License](LICENSE-MIT), at your option.
