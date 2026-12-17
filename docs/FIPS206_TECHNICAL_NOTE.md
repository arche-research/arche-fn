# Formal Zero-Float Verification and Constant-Time Fixed-Point Specification for NIST FIPS 206 (`FN-DSA`)

**Companion Technical Note & Formal NIST FIPS 206 Public Comment Specification (`ArcheFN v1.0.0`)**

- **Author:** Stella Tingjin Dong, Independent Researcher (ORCID: [0009-0003-0636-4761](https://orcid.org/0009-0003-0636-4761))
- **Date:** December 17, 2026
- **Verification Artifact:** `ArcheFN v1.0.0` (Lean `4.36.0` / Mathlib `v4.36.0`, `6,075` LOC across `10` files, `76/76` foundationally audited theorems; `#![no_std]` `#![forbid(unsafe_code)]` Rust end-to-end reference crate `arche-fn-core v1.0.0`, `4,478` LOC; `54/54` double-blind verified KATs via independent Python 3 oracle, `817` LOC)
- **License:** Dual-licensed under `Apache-2.0 OR MIT`

## 1. Executive Summary & Motivation

Transitioning Falcon (`FN-DSA-512` at ring degree `n = 512`, tree depth `k = 9`; `FN-DSA-1024` at `n = 1024`, `k = 10`, modulus `q = 12,289`) from IEEE-754 binary64 floating-point arithmetic to deterministic pure-integer fixed-point arithmetic for NIST FIPS 206 eliminates platform-dependent FPU rounding discrepancies (x87 extended precision, fused multiply-add contraction, subnormal flushing, and emulated soft-float timing leaks), enabling bit-identical Known-Answer Test (KAT) vectors across hardware architectures.

However, recent primary-source analyses (`ePrint 2026/1531`, `ePrint 2026/2431`, `ePrint 2026/2902`, and `CVE-2026-77382`) expose four acute security and correctness cliffs in fixed-point `FN-DSA` signing under NIST's `Q_s = 2^64` signature query budget (`N_512 = 2 * 512 * 2^64 = 2^74` and `N_1024 = 2 * 1024 * 2^64 = 2^75` leaf discrete-Gaussian samples):

1. **32-Bit Fractional Precision & Unfused `ffLDL` Truncation Cliffs (`CVE-2026-77382`, `ePrint 2026/2431`):** Evaluating `approx_exp`/`ber_exp`/`sampler_z` or signing arithmetic with only 32 fractional bits (`Q32.32`, `~2^(-33)` relative precision — as exposed by `CVE-2026-77382` in `falcon-rust < 0.2.0`) or unfused 32-bit `ffLDL` leaf division (`eta >= 2^(-32)`) destroys the `R_2 <= 2` Rényi-2 divergence budget well below `2^64` signatures (`2^55` signatures for unfused `Q32.64`; catastrophic `> 2^19` to `> 2^39` divergence for `Q32.32`).
2. **Silent 96-Bit `Q32.64` Order-of-Operations Overflow:** Computing `(x * F) / q` before scaling `x` by `1 / q` overflows signed 96-bit `Q32.64` (`[-2^31, 2^31)` integer range) on valid FN-DSA inputs (`12,289 * 200,000 = 2,457,800,000 >= 2^31`), corrupting signatures and breaking `Q32.64 == Q64.64` KAT equivalence.
3. **`BerExp` `s >= 64 -> 63` Shift-Saturation Boundary & Outer Rejection-Loop Conditioning:** Clamping dyadic shift counts `s >= 64` to `63` (the `BerExp` shift-boundary hazard audited in `c-fn-dsa/sign_sampler.c`) inflates far-tail acceptance probabilities from `<= 2^(-140)` to `>= 2^(-65)`, causing single-sample Rényi-2 divergence to exceed `1024 >> 2`, while outer signature rejection (`‖s‖_infinity <= 840`, `‖s‖_2^2 <= beta_2^2`) requires an explicit conditioned Rényi bound.
4. **Unproved Infinite-Series Summability Assumptions:** Existing Rényi divergence reductions on unbounded discrete Gaussians (`ePrint 2026/2902`) invoke infinite-series summability assumptions over `ℤ` that are unnecessary once fixed-point `BerExp` truncation and Gaussian tail cuts (`tau = 13`, `eps_tail <= 2^(-128)`) are modeled constructively.

`ArcheFN v1.0.0` resolves all four gaps and closes the complete end-to-end signing/verification loop via **76 machine-checked Lean 4.36.0 theorems** formulated strictly over `ℤ`, `ℕ`, and `ℚ` (verified in [`ArcheFN/AxiomAudit.lean`](../ArcheFN/AxiomAudit.lean) to depend solely on subsets of `{propext, Classical.choice, Quot.sound}`), paired with a bit-exact, zero-dependency `#![no_std]` Rust `FN-DSA-512` / `FN-DSA-1024` signing and verification engine ([`rust/arche-fn-core`](../rust/arche-fn-core)) and **54 Known-Answer Tests** on real Pornin-Prest NTRU keys double-blind verified by a zero-shared-code Python 3 oracle ([`scripts/verify_fndsa_e2e_oracle.py`](../scripts/verify_fndsa_e2e_oracle.py)).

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

### 2.5 End-to-End NTRU GPV Congruence, Range-Reduced `ffLDL`, Golomb-Rice Anti-Malleability & Capstone Closure (`ArcheFN/EndToEnd/FFSamplingAndSign.lean`)

`Module 8` (`1,274` LOC, `18` theorems `#59..#76`) closes the gap between kernel operators and the complete `FN-DSA-512` / `FN-DSA-1024` signing and verification protocol:

1. **Pure-Integer Negacyclic Ring `NegacyclicPoly n` (`ℤ[X]/(X^n + 1)`) & GPV Verification (`ntru_public_key_F_congruence`, `ntru_gpv_verify_congruence`):**
   Proves commutativity, associativity, distributivity, and identity laws on `Fin n -> ℤ` modulo $X^n + 1$ (`negacyclicPoly_mul_comm`, `negacyclicPoly_mul_assoc`, `negacyclicPoly_left_distrib`, `negacyclicPoly_one_mul`). From $f G - g F = q \cdot 1$, $f \cdot f_{\text{inv}} \equiv 1 \pmod q$, and $h \equiv g \cdot f_{\text{inv}} \pmod q$, `ntru_public_key_F_congruence` derives both $f h \equiv g \pmod q$ and $F h \equiv G \pmod q$ without division, and `ntru_gpv_verify_congruence` proves that $s_1 = c - (z_1 g + z_2 G)$ and $s_2 = z_1 f + z_2 F$ satisfy $((s_1 + s_2 h)_i) \bmod q = c_i \bmod q$ for every $i \in \text{Fin } n$.
2. **Exact `2 x 2` Hermitian `ffLDL` Factorization & Positive-Definiteness Conservation (`ffldl_2x2_exact_factorization`, `ffldl_2x2_det_conservation`, `ntru_gram_2x2_det_eq_norm_sq`):**
   Proves $L D L^* = G$ on all four Hermitian entries over `CplxQ`, $d_0 d_1 = g_{00} g_{11} - |g_{01}|^2$ (preserving $d_0 > 0 \land d_1 > 0$), and $g_{00} g_{11} - |g_{01}|^2 = |f_{\text{pt}} G_{\text{pt}} - g_{\text{pt}} F_{\text{pt}}|^2 = q^2 > 0$.
3. **Division-Free Positive Dyadic Range Reduction `(0, \infty) -> [25/16, 4]` (`dyadic_recip_range_reduction_sound`, `invSqrt2_q120_sq_error_bound`, `dyadic_sqrt_range_reduction_sound`):**
   In a real `ffLDL` tree, top-level Gram diagonals reach $\sim 20{,}000 \gg 4$. `dyadic_recip_range_reduction_sound` proves power-of-two shift scaling preserves $|1 - d y| < 2^{-106}$ across all positive scales, while `dyadic_sqrt_range_reduction_sound` combines even-exponent normalization $d / (2^e)^2 \in [1, 4]$ with the 120-bit rational constant `invSqrt2Q120` ($939{,}906{,}129{,}562{,}517{,}623{,}222{,}788{,}173{,}740{,}722{,}879 / 2^{120}$, certified via `invSqrt2_q120_sq_error_bound` to satisfy $|\text{invSqrt2Q120}^2 - 1/2| < 2^{-119}$) to guarantee $|(\text{sqrtRangeReduced}(d, e))^2 - d| < 2^{-116} (2^e)^2$ without irrational numbers.
4. **Canonical Golomb-Rice `s_2` Anti-Malleability & Capstone Certifications (`s2_coeff_encode_decode_roundtrip`, `s2_coeff_neg_zero_rejected`, `archefn_v1_fn512_end_to_end_certified`, `archefn_v1_fn1024_end_to_end_certified`):**
   Proves lossless encoding on $[-2047, 2047]$ (covering all norm-accepted $|s_{2,i}| \le 840$, `fips206_norm_accepted_implies_s2_encodable`), strict `-0` rejection and token injectivity (`s2_coeff_neg_zero_rejected`), exact `ffSampling` leaf counts ($1024 \cdot 2^{64} = 2^{74}$ and $2048 \cdot 2^{64} = 2^{75}$, `ffSampling_leaf_count`), and unified end-to-end theorems `archefn_v1_fn512_end_to_end_certified` and `archefn_v1_fn1024_end_to_end_certified`.

## 3. Normative Recommendations for Final NIST FIPS 206 (`FN-DSA`) Text

Based on the formal obstructions and constructive proofs in `ArcheFN`, we recommend five concise normative clauses for the final NIST FIPS 206 fixed-point signing and verification specification:

1. **Mandate `>= 64` Fractional Bits (`Q64.64`) and Branchless `s >= 64 -> 0` Zeroing in `BerExp`:** Explicitly prohibit 32-bit fractional probability evaluation (`CVE-2026-77382` class) as well as shift-count clamping to `63` (or hardware shift-modulo masking `s & 63` without an `s < 64` zeroing mask). Specify the exact branchless mask `keep_mask = -(((u64(s).wrapping_sub(64)) >> 63) as i128)` so `s >= 64` deterministically yields `0`.
2. **Mandate `1 / q`-First Scaling Order for `Q32.64` / `Q64.64` KAT Parity:** Specify `INVQ_WIDE_64 = 1,501,077,717,772,768` (`round(2^64 / 12289)`) and require scaling inputs `|x| <= q` by `INVQ_WIDE_64` *prior* to multiplying by FFT secret-key coefficients `F`, guaranteeing zero signed 96-bit overflow and bit-identical CAVP KAT outputs across 96-bit `Q32.64` and 128-bit `Q64.64` implementations.
3. **Require Range-Reduced Fused `Q64`-Precision Leaf Rounding (`RECIP_FUSED` / `SQRT_FUSED`) in `ffLDL`:** Prohibit intermediate 32-bit floor truncation in `ffLDL` tree and leaf divisions; specify power-of-two shift normalization onto `[25/16, 4]` (with 120-bit `INV_SQRT2_Q120` folding for odd square-root exponents) and internal wide Newton/Heron refinement rounded once to `F = 64`, securing $> 2^{64}$ (up to $2^{96}$) signatures.
4. **Specify Euclidean Floor Halving (`>> 1`) and Ties-Up Nearest Multiplication (`+ 2^(F-1)`, `>> F`):** Pin fixed-point rounding to exact two's-complement arithmetic right shifts (`⌊(a * b + 2^(F-1)) / 2^F⌋` and `⌊a / 2⌋`), eliminating signed-division truncation ambiguity (`tdiv` vs. `ediv`) on negative values.
5. **Mandate Strict `-0` and Non-Zero Trailing-Padding Rejection in Fixed-Length Golomb-Rice Verification:** Require verifiers to reject any compressed `s_2` token with `(sign = 1, mag = 0)` (`-0`), any `|s_{2,i}| > 2047` or `|s_i| > 840`, and any non-zero bit in the trailing padding region up to the `666`-byte (`FN-DSA-512`) or `1,280`-byte (`FN-DSA-1024`) signature boundary, eliminating signature malleability (`SUF-CMA`).

## 4. Bit-Exact `#![no_std]` End-to-End Rust Engine Specification (`rust/arche-fn-core v1.0.0`)

Every module in `arche-fn-core v1.0.0` (`2,938` `src/` LOC, `#![no_std]`, `#![forbid(unsafe_code)]`, zero crate dependencies, zero heap allocation) implements the exact integer semantics of `ArcheFN`:

- **256-Bit Signed Widening Multiply (`dyadic::I256::imul128`):** Splits `u128` operands into 64-bit limbs, computes unsigned 256-bit `(lo, uhi)`, and applies branchless two's-complement sign correction `hi = uhi - ((a >> 127) & b) - ((b >> 127) & a)`. Adding `1_u128 << 63` with carry and extracting `((hi << 64) | (lo >> 64)) as i128` matches Lean 4's `FixQ.mulRoundNearest` (`(a.raw * b.raw + 2^63) / 2^64`) on all inputs including negative odd-halfway ties.
- **Zero-Float Compile-Time Root-of-Unity Synthesis (`fft::TWIDDLES_1024`):** All `1,023` negacyclic roots of unity for depths `1..=10` are computed in `const fn` from `(0, 1) = exp(i * pi / 2)` via 10 binary-search integer square-root half-angle steps in `Q7.120` (`120` fractional bits), achieving unit-circle residual $|re^2 + im^2 - 1| \le 2 \cdot 2^{-64} < 2^{-63}$ (11 bits more accurate than IEEE-754 binary64) and negacyclic convolution residual $< 2^{-49}$ against exact integer multiplication.
- **Division-Free Range-Reduced `RECIP_FUSED` & `SQRT_FUSED` (`ldl.rs`):** `recip_pos_fused_q64_64` normalizes any positive `Q64.64` value via `leading_zeros` into `[2, 4) \subset [25/16, 4]` and runs 7 `Q7.120` Newton steps from `16/41`; `sqrt_pos_fused_q64_64` normalizes by an even shift `2e` into `[1, 4)`, folds `[1, 25/16)` into `[2, 25/8]` via `INV_SQRT2_Q120`, and runs 6 division-free `Q7.120` Heron steps from `13/8`, achieving `<= 2` ULPs across six orders of magnitude `[2^(-12), 32,000]`.
- **FIPS 202 `SHAKE256` / `HashToPoint`, Mod-`12289` Negacyclic NTT, and Canonical Codec (`sha3.rs`, `ntt.rs`, `codec.rs`):**
  - `sha3.rs` implements 24-round `Keccak-f[1600]` (`rate = 136` bytes, domain `0x1F`) and `hash_to_point_{512,1024}` (`u16 < 61,445`).
  - `ntt.rs` implements pure-integer Gentleman-Sande / Cooley-Tukey negacyclic NTT modulo `12,289` using exact `2n`-th primitive roots `PSI_1024 = 49` (`49^512 ≡ -1 mod 12289` for `n = 512`) and `PSI_2048 = 7` (`7^1024 ≡ -1 mod 12289` for `n = 1024`).
  - `codec.rs` packs/unpacks 14-bit public keys (`897 B` / `1,793 B`) and Golomb-Rice signatures (`666 B` / `1,280 B`) with strict `-0` and non-zero padding rejection.
- **Stack-Safe `ffLDL`, Constant-Time Bimodal `SamplerZ` & `ffSampling` (`sign.rs`):**
  - Caller-allocated `ExpandedKey512` and `ExpandedKey1024` store the FFT basis `(b00, b01, b10, b11)` and `ffLDL` tree with `sigma / sqrt(d)` leaves (`sigma_512 = 165.736617183`, `sigma_1024 = 168.388571447` from Falcon Spec v1.2 Eq. (2.13) in exact `Q64.64`), running cleanly in both `--release` and unoptimized `debug` builds without stack overflow.
  - `sampler_z_q64_64_ct` folds the bimodal Gaussian over `[-18, 19]` into the 18-entry 72-bit `FALCON_RCDT_72` table (`P(0) = 1/S`, `P(k) = 2 exp(-k^2 / (2 sigma_max^2)) / S` for `k >= 1`), adding `+1` to the `BerExp` shift `s` iff `z_0 != 0` to cancel the factor of `2` identically with branchless rejection masks.
  - Signing computes the target `t = (1/q) * FFT(c) * FFT(B*)` using `scale_invq_then_mul_q32_64` (`1/q`-first), verified across all 54 KATs to produce **bit-identical** targets to 128-bit `Q64.64`.

## 5. 54-KAT Double-Blind Oracle Parity & Measured Hardware Benchmarks

### 5.1 Real Pornin-Prest NTRU Keys & Zero-Shared-Code Double-Blind Verification

`scripts/gen_ntru_test_keys.py` generates 6 genuine NTRU trapdoors (`3` `FN-DSA-512` + `3` `FN-DSA-1024` in `tests/fixtures/fndsa_ntru_keys.json`) via pure-integer discrete-Gaussian `(f, g)` sampling, Gram-Schmidt norm filtering ($\max(\|b_1\|^2, \|\tilde{b}_2\|^2) \le 16{,}793 \le 1.17^2 \cdot 12289 = 16{,}822.4121$), and recursive field-norm NTRU tower solving (`f*G - g*F = 12289`, `max |f, g, F, G| <= 103 <= 127`).

Across all `6` keys and `9` message lengths (`0, 1, 32, 135, 136, 137, 512, 1024, 4096` bytes, straddling `SHAKE256`'s `136`-byte rate block), `tests/e2e_fndsa_kat.rs` produces `54` deterministic signatures (`tests/fixtures/archefn_v1_54kat_receipt.json`). The independent Python 3 oracle `scripts/verify_fndsa_e2e_oracle.py` — sharing **zero** code with Rust and using OpenSSL `hashlib.shake_256` plus naive $O(n^2)$ schoolbook negacyclic multiplication — verifies:

- **`6/6` NTRU Keypairs:** Exact integer `f * G - g * F == 12289` in `ℤ[X]/(X^n + 1)` and `f * h == g (mod 12289)`.
- **`54/54` End-to-End Signatures:** `100%` pass (`27` `FN-DSA-512` max `‖(s_1, s_2)‖_2^2 = 30,859,785 <= 34,034,726`; `27` `FN-DSA-1024` max `‖(s_1, s_2)‖_2^2 = 63,547,869 <= 70,265,242`; max `‖(s_1, s_2)‖_infinity = 689 <= 840`; exact `0`-ULP match on every recorded `norm_sq` and `linf`).
- **`24/24` Combined Destructive Tamper & Malleability Rejections:** `10/10` Rust red-team probes (`e2e_fndsa_kat.rs`) and `14/14` independent Python oracle tamper probes (corrupted `PK`/`Sig` headers, flipped nonce/`s_2`/message bits, injected `-0`, non-zero trailing padding bits, `h_i >= 12289`, wrong length, and cross-key swap) are strictly rejected.

### 5.2 Measured Release Benchmarks (Apple Silicon, `rustc 1.100.0`, `--release`, `#![forbid(unsafe_code)]`)

| Operation | Domain / Wire Size | Iterations | Mean Latency (`us/op`) | Throughput / Latency (`ns/op`) |
| :--- | :--- | ---: | ---: | ---: |
| `expand_secret_key_512` | `FN-DSA-512` (`ffLDL` + leaves) | `50` | `745.929` | `1,340 ops/s` |
| `expand_secret_key_1024` | `FN-DSA-1024` (`ffLDL` + leaves) | `50` | `1,604.843` | `623 ops/s` |
| `sign_fndsa_512_deterministic` | `FN-DSA-512` (`666 B` sig, `1.00` tries) | `50` | `551.294` | `1,813 ops/s` |
| `sign_fndsa_1024_deterministic` | `FN-DSA-1024` (`1,280 B` sig, `1.00` tries) | `50` | `1,163.896` | `859 ops/s` |
| `verify_fndsa_512` | `FN-DSA-512` (`897 B` PK, `666 B` sig) | `1,000` | `26.740` | `37,396 ops/s` |
| `verify_fndsa_1024` | `FN-DSA-1024` (`1,793 B` PK, `1,280 B` sig) | `1,000` | `57.177` | `17,489 ops/s` |
| `split_fft_q64_64_512 (k = 9)` | `CFixQ64` (`n = 512`) | `5,000` | `17.777` | `17,777.01 ns/op` |
| `merge_fft_q64_64_512 (k = 9)` | `CFixQ64` (`n = 512`) | `5,000` | `15.403` | `15,403.41 ns/op` |
| `split_fft_q64_64_1024 (k = 10)` | `CFixQ64` (`n = 1024`) | `5,000` | `37.244` | `37,244.29 ns/op` |
| `merge_fft_q64_64_1024 (k = 10)` | `CFixQ64` (`n = 1024`) | `5,000` | `34.581` | `34,581.15 ns/op` |
| `newton_recip_fused_q64_64` | Wide `Q7.120 -> Q64.64` | `500,000` | `0.049` | `49.64 ns/op` |
| `newton_sqrt_fused_q64_64` | Wide `Q7.120 -> Q64.64` | `500,000` | `0.292` | `292.82 ns/op` |
| `horner_exp_neg_q64_64 + ber_exp_strict_q64_64` | Degree-16 `Q64.64` | `500,000` | `0.037` | `37.19 ns/op` |
| `ber_exp_strict_q64_64 (shift + mask)` | Branchless `Q64.64` | `2,000,000` | `0.000` | `0.86 ns/op` |
| `base_sampler_rcdt_ct (18-entry 72-bit scan)` | Constant-time RCDT | `2,000,000` | `0.004` | `4.65 ns/op` |

## 6. Open Roadmap & Four Public-Goods Standardization Milestones

While `ArcheFN v1.0.0` closes the zero-float Lean 4 formal verification (`76` audited theorems), end-to-end `#![no_std]` `FN-DSA-512` / `FN-DSA-1024` signing and verification engine, and `54/54` double-blind KAT verification on real Pornin–Prest keys, four follow-on public-goods engineering and standardization milestones remain open:

1. **Milestone 1 — On-Device Constant-Time `Q32.32` KeyGen (`NTRUSolve` + `FN-DSA-1024` $\gamma$-Check) & Official NIST FIPS 206 Final-Draft CAVP Alignment**: Deliver zero-float `#![no_std]` on-device `NTRUSolve` key generation with the improved `ePrint 2026/2431` `FN-DSA-1024` acceptance filter and full alignment against NIST's published FIPS 206 CAVP test vectors.
2. **Milestone 2 — Side-Channel Masked Implementation & Embedded `Cortex-M4` / `RISC-V` Verification**: Extend `arche-fn-core` with first-order and higher-order Boolean/arithmetic masking across `Q32.64`/`Q64.64` `BerExp`, `BaseSampler`, and `ffSampling`, benchmarked and leakage-audited on resource-constrained FPU-less microcontrollers.
3. **Milestone 3 — Compiler Translation Validation (`Rust MIR / LLVM IR / ARMv7E-M <-> Lean 4`)**: Close the compiler trust boundary left open by manual code-alignment assumptions (`ePrint 2026/2902`) via automated translation validation linking compiled machine instructions directly to `ArcheFN` Lean 4 definitions.
4. **Milestone 4 — Production Ecosystem Integration (`RustCrypto`, C FFI `libarchefn`, TLS 1.3 / X.509 / OpenSSH / `wasm32` Hardware Enclave SDK)**: Package drop-in `signature` trait bindings, audited C ABI headers, and browser/hardware-wallet `wasm32` verifiers for zero-float `FN-DSA` deployment.

## 7. References

1. National Institute of Standards and Technology (NIST), *FIPS 206 (Forthcoming Standard, active `pqc-forum` fixed-point specification discussion): FN-DSA (FFT over NTRU-Lattice-Based Digital Signature Algorithm)*, 2026.
2. Thomas Pornin et al., *Falcon: Fast-Fourier Lattice-Based Compact Signatures over NTRU*, Specification v1.2.
3. Daniel De Almeida Braga, Pierre-Alain Fouque, Bachir Lachguel, and Thomas Prest, *Toward a Secure Fixed-Point Implementation of the Falcon Signature Scheme*, Advances in Cryptology -- CRYPTO 2026 / IACR Cryptology ePrint Archive `2026/1531`, 2026.
4. S. Halmans, A. Kumar, and T. Güneysu, *Flying, Not Floating: Precise Fixed-Point Falcon on Embedded Processors*, IACR Cryptology ePrint Archive `2026/2431` (`Falcon-FxP-M4`), 2026.
5. Vincent Hwang, *Bounds of Falcon's Fast Fourier Sampler with Fixed-Point Arithmetic*, IACR Cryptology ePrint Archive `2026/2902`, November 2026.
6. Common Vulnerabilities and Exposures `CVE-2026-77382`, *Insufficient Fixed-Point Precision (`FixedPoint64`, 32 Fractional Bits / `~2^(-33)` Relative Precision) in `falcon-rust < 0.2.0` Discrete-Gaussian Rejection Sampler (`src/samplerz.rs`)*, 2026.
