# Formal Zero-Float Verification and Constant-Time Fixed-Point Specification for NIST FIPS 206 (`FN-DSA`)

**Companion Technical Note & Formal NIST FIPS 206 Public Comment Specification (`ArcheFN v0.3.0`)**

- **Author:** Stella Tingjin Dong, Independent Researcher (ORCID: [0009-0003-0636-4761](https://orcid.org/0009-0003-0636-4761))
- **Date:** December 17, 2026
- **Verification Artifact:** `ArcheFN v0.3.0` (Lean `4.36.0` / Mathlib `v4.36.0`, `4,777` LOC, `58/58` foundationally audited theorems; `#![no_std]` `#![forbid(unsafe_code)]` Rust reference crate `arche-fn-core`)
- **License:** Dual-licensed under `Apache-2.0 OR MIT`

## 1. Executive Summary & Motivation

Transitioning Falcon (`FN-DSA-512` at ring degree `n = 512`, tree depth `k = 9`; `FN-DSA-1024` at `n = 1024`, `k = 10`, modulus `q = 12,289`) from IEEE-754 binary64 floating-point arithmetic to deterministic pure-integer fixed-point arithmetic for NIST FIPS 206 eliminates platform-dependent FPU rounding discrepancies (x87 extended precision, fused multiply-add contraction, subnormal flushing, and emulated soft-float timing leaks), enabling bit-identical Known-Answer Test (KAT) vectors across hardware architectures.

However, recent primary-source analyses (`ePrint 2026/1531`, `ePrint 2026/2431`, `ePrint 2026/2902`, and `CVE-2026-77382`) expose four acute security and correctness cliffs in fixed-point `FN-DSA` signing under NIST's `Q_s = 2^64` signature query budget (`N_512 = 2 * 512 * 2^64 = 2^74` and `N_1024 = 2 * 1024 * 2^64 = 2^75` leaf discrete-Gaussian samples):

1. **32-Bit Fractional Precision & Unfused `ffLDL` Truncation Cliffs (`CVE-2026-77382`, `ePrint 2026/2431`):** Evaluating `approx_exp`/`ber_exp`/`sampler_z` or signing arithmetic with only 32 fractional bits (`Q32.32`, `~2^(-33)` relative precision — as exposed by `CVE-2026-77382` in `falcon-rust < 0.2.0`) or unfused 32-bit `ffLDL` leaf division (`eta >= 2^(-32)`) destroys the `R_2 <= 2` Rényi-2 divergence budget well below `2^64` signatures (`2^55` signatures for unfused `Q32.64`; catastrophic `> 2^19` to `> 2^39` divergence for `Q32.32`).
2. **Silent 96-Bit `Q32.64` Order-of-Operations Overflow:** Computing `(x * F) / q` before scaling `x` by `1 / q` overflows signed 96-bit `Q32.64` (`[-2^31, 2^31)` integer range) on valid FN-DSA inputs (`12,289 * 200,000 = 2,457,800,000 >= 2^31`), corrupting signatures and breaking `Q32.64 == Q64.64` KAT equivalence.
3. **`BerExp` `s >= 64 -> 63` Shift-Saturation Boundary & Outer Rejection-Loop Conditioning:** Clamping dyadic shift counts `s >= 64` to `63` (the `BerExp` shift-boundary hazard audited in `c-fn-dsa/sign_sampler.c`) inflates far-tail acceptance probabilities from `<= 2^(-140)` to `>= 2^(-65)`, causing single-sample Rényi-2 divergence to exceed `1024 >> 2`, while outer signature rejection (`‖s‖_infinity <= 840`, `‖s‖_2^2 <= beta_2^2`) requires an explicit conditioned Rényi bound.
4. **Unproved Infinite-Series Summability Assumptions:** Existing Rényi divergence reductions on unbounded discrete Gaussians (`ePrint 2026/2902`) invoke infinite-series summability assumptions over `ℤ` that are unnecessary once fixed-point `BerExp` truncation and Gaussian tail cuts (`tau = 13`, `eps_tail <= 2^(-128)`) are modeled constructively.

`ArcheFN v0.3.0` resolves all four gaps via **58 machine-checked Lean 4.36.0 theorems** formulated strictly over `ℤ`, `ℕ`, and `ℚ` (verified in [`ArcheFN/AxiomAudit.lean`](../ArcheFN/AxiomAudit.lean) to depend solely on `{propext, Classical.choice, Quot.sound}`), paired with a bit-exact, zero-dependency `#![no_std]` Rust reference kernel ([`rust/arche-fn-core`](../rust/arche-fn-core)).

## 2. Theorem-by-Theorem Mapping to Literature & Vulnerabilities

### 2.1 Closing `ePrint 2026/1531` (Sec. 7.5): Pure Analytic `RECIP_FUSED` / `SQRT_FUSED` Bounds & `Q64.64` FFT Stability

In `ePrint 2026/1531` (CRYPTO 2026), fixed-point `splitfft`/`mergefft` signing stability in `Q64.64` is analyzed under `Q_s = 2^64` queries, while Sec. 7.5 relies on empirical lookup-table sweeps for fixed-point reciprocal and square-root leaf approximations on the FIPS 206 `ffLDL` diagonal interval `d in [(5/4)^2, 2^2] = [25/16, 4]`.

`ArcheFN` replaces all empirical assumptions with exact rational proofs:

- **Unitary Disk FFT Calculus (`ArcheFN/FFT/SplitFFTBounds.lean`, `ArcheFN/Profile/FIPS206Cert.lean`):**
  Using pure-rational Euclidean disks `InDisk z R := 0 <= R /\ z.1^2 + z.2^2 <= R^2` (proved subadditive via Lagrange's identity in `CplxQ.inDisk_add` and multiplicative via the Brahmagupta-Fibonacci identity in `CplxQ.inDisk_mul`), `splitFFT_depth_error_bound` and `mergeFFT_depth_error_bound` certify zero amplitude growth across `splitfft` and `inSignedBits 128` overflow freedom across all 10 recursive FFT levels at full modulus `q = 12,289` (`fips206_q64_64_full_modulus_no_overflow`). End-to-end kernel theorems `fips206_fn512_q64_64_certified` and `fips206_fn1024_q64_64_certified` prove:
  $$N_{512} \cdot \eta_{64,512}^2 < 2^{-20}, \qquad N_{1024} \cdot \eta_{64,1024}^2 < 2^{-18}, \qquad (1 + \eta_{64,1024}^2)^{N_{1024}} < 1 + 2^{-17} < 2.$$
- **Closed-Form Analytic `RECIP_FUSED` and `SQRT_FUSED` (`ArcheFN/LDL/FusedOpsAndOverflow.lean`):**
  Using exact algebraic contraction identities `newtonRecip_error_identity` ($1 - d \cdot y(2 - dy) = (1 - dy)^2$), `newtonRecipIter_error_pow` ($1 - d y_k = (1 - d y_0)^{2^k}$), and `newtonSqrt_error_identity` ($((y + d/y)/2)^2 - d = (y^2 - d)^2 / (4 y^2)$), `ArcheFN` proves unconditionally for every $d \in [25/16, 4]$ with zero lookup tables:
  - `newtonRecipIter_analytic_fips206_bound`: 7 Newton iterations from closed-form seed $y_0 = 16/41$ satisfy $|1/d - y_7| < 2^{-106}$.
  - `newtonSqrtIter_analytic_fips206_bound`: 6 Heron iterations from closed-form seed $y_0 = 13/8$ satisfy $0 \le y_6^2 - d < 2^{-125}$ and $y_6 \ge 5/4$.

### 2.2 Closing `ePrint 2026/2431` (`Falcon-FxP-M4`): Unfused `2^55` Collapse vs. Fused `2^96` Rescue & `Q32.64 == Q64.64` Safe Order

Compact 96-bit `Q32.64` (`inSignedBits 96` embedded in `Q64_64`, representing signed 32-bit integer `[-2^31, 2^31)` + 64 fractional bits) is attractive for embedded 32-bit/64-bit targets (`ePrint 2026/2431`), but exhibits two distinct traps formalized in `ArcheFN/LDL/FusedOpsAndOverflow.lean`:

1. **Order-of-Operations 96-Bit Overflow vs. Bit-Identical KAT Equivalence:**
   - *Obstruction (`q32_64_mul_F_before_div_q_overflows`):* For valid operands $x = 12{,}289 \in \text{Q32\_64\_safe}$ and $F = 200{,}000 \in \text{Q32\_64\_safe}$, nearest-rounded `x * F` equals $2{,}457{,}800{,}000 \ge 2^{31}$, overflowing `Q32_64_safe` and wrapping silently in 96-bit two's-complement hardware (`mulQ32_64`) to $-1{,}837{,}167{,}296 \ne 2{,}457{,}800{,}000$.
   - *Constructive Rescue (`q32_64_scale_invq_first_no_overflow_and_kat_equiv`):* Defining `invQWide64` as $\lfloor (2^{64} + 6144) / 12289 \rfloor = 1{,}501{,}077{,}717{,}772{,}768$ (`invQWide64_error_bound`: $|\text{invQWide64} - 1/12289| \le 2^{-65}$), scaling `x_scaled = mulRoundNearest(x, invQWide64)` **first** and multiplying by `F_coeff` (`|F| <= 2^20`) **second** keeps every intermediate and output strictly inside `Q32_64_safe` and `inSignedBits 128`, producing **bit-identical raw integer output** across 96-bit `Q32.64` and 128-bit `Q64.64` (`out32_64.raw = out64.raw`).
2. **Unfused `< 2^64` Security Collapse vs. Fused `> 2^96` Lifetime:**
   - `ffldl_fused_vs_unfused_perturbation_separation` proves that unfused 32-bit floor truncation at valid diagonal witness $d = 7/4 \in [25/16, 4]$ yields amplified leaf relative error $\eta_{\text{unfused}} \ge 2^{-28}$, whereas fused wide Newton evaluation + single nearest rounding to `Q64.64` yields $\eta_{\text{fused}} \le 2^{-54} \le 2^{-50}$.
   - `unfused_q32_64_fails_nist_2pow64_budget` proves that any $\eta_{\text{unfused}} \ge 2^{-32}$ breaches $R_2 \le 2$ already at $Q_{s,\text{fail}} = 2^{55} < 2^{64}$ signatures ($(1 + \eta^2)^{2^{66}} \ge 5 > 2$) and exceeds $2^{11}$ at $2^{64}$ signatures.
   - `fused_q32_64_exceeds_2pow96_signatures` proves that $\eta_{\text{fused}} \le 2^{-54}$ across $Q_{s,\text{fused}} = 2^{96}$ `FN-DSA-1024` signatures ($N = 2^{107}$ leaf samples, **+32 bits beyond NIST's $2^{64}$ requirement**) satisfies $N \cdot \eta_{\text{fused}}^2 \le 1/2$, $R_2 \le 2$, and $P(E)^2 \le 2 Q(E)$ for every forgery event $E$.

### 2.3 Closing `CVE-2026-77382`, `BerExp` Shift-Saturation & Outer Rejection-Loop Conditioning (`ArcheFN/Profile/FIPS206Cert.lean`, `ArcheFN/Sampling/BerExpAndSamplerZ.lean`)

- **Formal Refutation of `CVE-2026-77382` (`falcon-rust < 0.2.0` 32-Bit Fractional Sampler Precision):**
  In `CVE-2026-77382`, `falcon-rust < 0.2.0` (`src/samplerz.rs`) evaluated `approx_exp`, `ber_exp`, and `sampler_z` acceptance probabilities using `FixedPoint64` with only 32 fractional bits (`~2^(-33)` relative precision). `q32_32_signing_renyi_catastrophe` and `q32_32_depth10_renyi_catastrophe` prove constructively that 32-bit fractional signing arithmetic drives $R_2$ past $2^{19}$ (and past $2^{39}$ under depth-10 FFT error) across `N1024 = 2^75` leaf samples, while `unfused_q32_64_fails_nist_2pow64_budget` shows that any leaf relative error $\eta \ge 2^{-32}$ breaks $R_2 \le 2$ already by $2^{55} < 2^{64}$ signatures. Lifting `BerExp` and signing arithmetic to `Q64.64` (`F = 64`) eliminates this precision cliff completely.
- **Alternating Maclaurin Sandwich & `Q64.64` Horner Error:**
  `expNegPoly_alternating_sandwich` proves pure-rational odd/even partial-sum bracketing on $r \in [0, 1]$ with truncation width $\le r^{d+1}/(d+1)!$. For $r \in [0, 7/10] \supset [0, \ln 2]$, `expNegPoly_ln2_remainder_cert` certifies $r^{13}/13! < 2^{-36}$ ($d = 12$) and $r^{17}/17! < 2^{-52}$ ($d = 16$), while `hornerFix64_error_le` bounds `Q64.64` Horner rounding across $m$ quantized coefficients by $m(\varepsilon_c + 2^{-65})$.
- **`BerExp` `s >= 64 -> 63` Shift-Saturation Obstruction vs. Strict Zeroing:**
  In `BerExp(x)` ($x = s \ln 2 + r$), shifts $s \ge 64$ occur legally during Gaussian rejection sampling ($x \approx 97 \implies s = 140$). `berExp_saturate63_renyi_catastrophe` and `berExp_saturate63_concrete_witness` prove that buggy shift clamping `min(s, 63)` (`berExpScale false`) inflates a state with $Q(x^*) \le 2^{-140}$ to $P_{\text{bug}}(x^*) \ge 2^{-65}$, forcing single-sample Rényi-2 divergence to satisfy:
  $$R_2(P_{\text{bug}} \,\|\, Q) \ge \frac{(2^{-65})^2}{2^{-140}} = 2^{10} = 1024 > 1000 \gg 2.$$
  Conversely, `berExp_strict_reject_bounded_error` proves that strict masking $s \ge 64 \mapsto 0$ (`berExpScale true`) guarantees $0 \le q_r / 2^s - \text{berExpScale}(\text{true}, s, p_r) \le 2^{-64}$ with zero upward tail distortion.
- **Outer FIPS 206 Norm-Rejection Conditioning:**
  Conditioning each signature candidate on $A = \{\|(s_1, s_2)\|_\infty \le 840 \land \|(s_1, s_2)\|_2^2 \le \beta_2^2\}$ (`fips206NormAccepted` with $\beta_2^2 = 34{,}034{,}726$ for `FN-DSA-512` and $70{,}265{,}242$ for `FN-DSA-1024`), `renyi2_conditional_rejection_bound` proves the sharp centered inequality:
  $$R_2(P|_A \,\|\, Q|_A) \le 1 + \bigl(R_2(P \,\|\, Q) - 1\bigr) \cdot \frac{Q(A)}{P(A)^2}, \qquad \frac{Q(A)}{P(A)^2} \le \frac{1}{Q(A)(1 - \eta)^2},$$
  and `fips206_rejection_conditioned_security_preserved` certifies $(R_2(P|_A \,\|\, Q|_A))^{2^{64}} < 2$.

### 2.4 Closing `ePrint 2026/2902`: Zero-Assumption Finite-Core + Collapsed-Tail Rényi Calculus

In `ArcheFN/Security/ZeroAssumptionRenyi.lean`, any discrete distribution over an infinite lattice is partitioned into a finite active core $\iota$ (`[Fintype ι]`, e.g., $|z - c| \le \tau \sigma$ with $\tau = 13$) with sub-probability mass $P_{\text{fin}} : \iota \to \mathbb{Q}$ and a single collapsed tail state `none : Option ι` carrying residual mass $p_{\text{tail}} = 1 - \sum_{x \in \iota} P_{\text{fin}}(x) \le \varepsilon_{\text{tail}}$ (`tailSplit_optionPMF_isProb`):

1. **Exact Finite-Core + Tail Quadratic Identity (`renyi2Sum_sub_quadratic_bound`):**
   $$\sum_{x \in \iota} \frac{P_{\text{fin}}(x)^2}{Q_{\text{fin}}(x)} = 1 + q_{\text{tail}} - 2 p_{\text{tail}} + \sum_{x \in \iota} Q_{\text{fin}}(x)\!\left(\frac{P_{\text{fin}}(x)}{Q_{\text{fin}}(x)} - 1\right)^{\!2} \le 1 + \varepsilon_{\text{tail}} + \eta^2.$$
2. **Unconditional $N$-Sample Event Security (`zero_assumption_finite_tail_event_security`):**
   Using the pure-rational complement union bound $1 - (1 - p_{\text{tail}})^N \le N p_{\text{tail}}$ (`iid_tail_complement_prob_le_mul`), for **every** $N$-sample adversary forgery event $E \subseteq (\text{Fin } N \to \text{Option } \iota)$:
   $$\bigl(\max(0,\, \text{Adv}_P - N \varepsilon_{\text{tail}})\bigr)^2 \le \bigl(\text{renyi2Sum\_sub}(P_{\text{fin}}, Q_{\text{fin}})\bigr)^N \cdot \text{Adv}_Q.$$
3. **Concrete `FN-DSA-512` & `FN-DSA-1024` Tail Certifications (`fips206_fn512_zero_assumption_tail_cert`, `fips206_fn1024_zero_assumption_tail_cert`):**
   For $\varepsilon_{\text{tail}} \le 2^{-128}$, across $N_{1024} = 2^{75}$ leaf samples, $N_{1024} \varepsilon_{\text{tail}} \le 2^{-53}$ and $(\text{renyi2Sum\_sub})^{N_{1024}} < 1 + 2^{-16} < 2$, yielding $(\max(0, \text{Adv}_P - 2^{-53}))^2 \le 2\,\text{Adv}_Q$ with **zero infinite-series summability hypotheses**.

## 3. Normative Recommendations for Final NIST FIPS 206 (`FN-DSA`) Text

Based on the formal obstructions and constructive proofs in `ArcheFN`, we recommend four concise normative clauses for the final NIST FIPS 206 fixed-point signing specification:

1. **Mandate `>= 64` Fractional Bits (`Q64.64`) and Branchless `s >= 64 -> 0` Zeroing in `BerExp`:** Explicitly prohibit 32-bit fractional probability evaluation (`CVE-2026-77382` class) as well as shift-count clamping to `63` (or hardware shift-modulo masking `s & 63` without an `s < 64` zeroing mask). Specify the exact branchless mask `keep_mask = -(((u64(s).wrapping_sub(64)) >> 63) as i128)` so `s >= 64` deterministically yields `0`.
2. **Mandate `1 / q`-First Scaling Order for `Q32.64` / `Q64.64` KAT Parity:** Specify `INVQ_WIDE_64 = 1,501,077,717,772,768` (`round(2^64 / 12289)`) and require scaling inputs `|x| <= q` by `INVQ_WIDE_64` *prior* to multiplying by FFT secret-key coefficients `F`, guaranteeing zero signed 96-bit overflow and bit-identical CAVP KAT outputs across 96-bit `Q32.64` and 128-bit `Q64.64` implementations.
3. **Require Fused `Q64`-Precision Leaf Rounding (`RECIP_FUSED` / `SQRT_FUSED`) in `ffLDL`:** Prohibit intermediate 32-bit floor truncation in `ffLDL` leaf divisions; require internal wide Newton/Heron refinement (`>= 64` fractional bits, rounded once to `F = 64`) so $\eta_{\text{leaf}} \le 2^{-50}$, securing $> 2^{64}$ (up to $2^{96}$) signatures.
4. **Specify Euclidean Floor Halving (`>> 1`) and Ties-Up Nearest Multiplication (`+ 2^(F-1)`, `>> F`):** Pin fixed-point rounding to exact two's-complement arithmetic right shifts (`⌊(a * b + 2^(F-1)) / 2^F⌋` and `⌊a / 2⌋`), eliminating signed-division truncation ambiguity (`tdiv` vs. `ediv`) on negative values.

## 4. Bit-Exact `#![no_std]` Rust Arithmetic Specification (`rust/arche-fn-core`)

Every public operator in `arche-fn-core` (`#![no_std]`, `#![forbid(unsafe_code)]`, zero crate dependencies) implements the exact integer semantics of `ArcheFN`:

- **256-Bit Signed Widening Multiply (`dyadic::I256::imul128`):** Splits `u128` operands into 64-bit limbs, computes unsigned 256-bit `(lo, uhi)`, and applies branchless two's-complement sign correction `hi = uhi - ((a >> 127) & b) - ((b >> 127) & a)`. Adding `1_u128 << 63` with carry and extracting `((hi << 64) | (lo >> 64)) as i128` matches Lean 4's `FixQ.mulRoundNearest` (`(a.raw * b.raw + 2^63) / 2^64`) on all inputs including negative odd-halfway ties.
- **Zero-Float Compile-Time Root-of-Unity Synthesis (`fft::TWIDDLES_1024`):** All `1,023` negacyclic roots of unity for depths `1..=10` are computed in `const fn` from `(0, 1) = exp(i * pi / 2)` via 10 binary-search integer square-root half-angle steps in `Q7.120` (`120` fractional bits), achieving unit-circle residual $|re^2 + im^2 - 1| \le 2 \cdot 2^{-64} < 2^{-63}$ (11 bits more accurate than IEEE-754 binary64).
- **Division-Free Constant-Time `RECIP_FUSED` & `SQRT_FUSED` (`ldl.rs`):** Executes 7 Newton reciprocal steps from seed `16/41` and 6 Heron steps from seed `13/8` (using internal 6-step `Q7.120` reciprocal multiplication from seed `8/13` in place of variable-time hardware `div` instructions) in `Q7.120`, rounding once to `Q64.64` (`<= 1` ULP accuracy on rational landmarks in `[25/16, 4]`).
- **Constant-Time `BerExp`, 18-Entry 72-Bit `BaseSampler`, and Norm Gate (`sampler.rs`):**
  - `ber_exp_strict_q64_64` clamps the shift count via `s & 63` and masks the output with `-(((s as u64).wrapping_sub(64) >> 63) as i128)`.
  - `base_sampler_rcdt_ct` scans all 18 entries of `FALCON_RCDT_72` unconditionally, accumulating `((u.wrapping_sub(t)) >> 127) as u32`.
  - `check_fips206_sig_norm` accumulates `sq = v^2` across all `2n` coefficients and checks `sq <= 840^2` and `sum(sq) <= beta_2^2` via bitwise borrow masks (`wrapping_sub(...) >> 63`).

## 5. Differential Parity Results & Measured Hardware Micro-Benchmarks

Running `cargo test --manifest-path rust/arche-fn-core/Cargo.toml --offline --release -- --nocapture` executes 8 comprehensive differential parity, boundary, round-trip, and benchmark suites:

- **Full-Modulus `[-6144, 6144]` Round-Trip Accuracy (`mergefft(splitfft(x))`):**
  - `FN-DSA-512` (`n = 512, k = 9`): worst-case error `23,766` ULPs of `Q64.64` ($< 2^{-49.4}$), zero 128-bit overflow.
  - `FN-DSA-1024` (`n = 1024, k = 10`): worst-case error `25,714` ULPs of `Q64.64` ($< 2^{-49.3}$), zero 128-bit overflow.
- **Horner `exp(-r)` vs. 120-Bit Alternating Maclaurin Reference:** `<= 17` ULPs across 201 grid points on `[0, 7/10]`, matching `ArcheFN.hornerFix64_error_le` (`17 * (2^(-65) + 2^(-65)) = 17 * 2^(-64)`).
- **`Q32.64` vs. `Q64.64` `1/q`-First Scaling:** `0` bit discrepancies across all 49 extremal corners and 2,000 randomized inputs (`|x| <= 12,289`, `|F| <= 2^20`).

### Measured Release Micro-Benchmarks (Apple Silicon, `rustc 1.100.0`, `--release`, `#![forbid(unsafe_code)]`)

| Operation | Iterations | Mean Latency (`us/op`) | Mean Latency (`ns/op`) |
| :--- | ---: | ---: | ---: |
| `split_fft_q64_64_512 (k = 9)` | `5,000` | `16.668` | `16,668.01` |
| `merge_fft_q64_64_512 (k = 9)` | `5,000` | `15.367` | `15,367.01` |
| `split_fft_q64_64_1024 (k = 10)` | `5,000` | `36.478` | `36,478.00` |
| `merge_fft_q64_64_1024 (k = 10)` | `5,000` | `33.468` | `33,468.08` |
| `newton_recip_fused_q64_64` | `500,000` | `0.049` | `49.29` |
| `newton_sqrt_fused_q64_64` | `500,000` | `0.291` | `291.32` |
| `horner_exp_neg_q64_64 + ber_exp_strict_q64_64` | `500,000` | `0.036` | `36.72` |
| `ber_exp_strict_q64_64 (shift + mask)` | `2,000,000` | `0.000` | `0.85` |
| `base_sampler_rcdt_ct (18-entry 72-bit scan)` | `2,000,000` | `0.004` | `4.55` |

## 6. References

1. National Institute of Standards and Technology (NIST), *FIPS 206 (Forthcoming Standard, active `pqc-forum` fixed-point specification discussion): FN-DSA (FFT over NTRU-Lattice-Based Digital Signature Algorithm)*, 2026.
2. Thomas Pornin et al., *Falcon: Fast-Fourier Lattice-Based Compact Signatures over NTRU*, Specification v1.2.
3. Daniel De Almeida Braga, Pierre-Alain Fouque, Bachir Lachguel, and Thomas Prest, *Toward a Secure Fixed-Point Implementation of the Falcon Signature Scheme*, Advances in Cryptology -- CRYPTO 2026 / IACR Cryptology ePrint Archive `2026/1531`, 2026.
4. S. Halmans, A. Kumar, and T. Güneysu, *Flying, Not Floating: Precise Fixed-Point Falcon on Embedded Processors*, IACR Cryptology ePrint Archive `2026/2431` (`Falcon-FxP-M4`), 2026.
5. Vincent Hwang, *Bounds of Falcon's Fast Fourier Sampler with Fixed-Point Arithmetic*, IACR Cryptology ePrint Archive `2026/2902`, November 2026.
6. Common Vulnerabilities and Exposures `CVE-2026-77382`, *Insufficient Fixed-Point Precision (`FixedPoint64`, 32 Fractional Bits / `~2^(-33)` Relative Precision) in `falcon-rust < 0.2.0` Discrete-Gaussian Rejection Sampler (`src/samplerz.rs`)*, 2026.
