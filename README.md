# ArcheFN: Machine-Verified Fixed-Point Specification and Constant-Time `#![no_std]` Signing Engine for Draft NIST FIPS 206

**Zero-Float Bimodal Rényi-256/512 Bounds, Pure-ℚ Weak-Triangle Composition, and 16-Arm Ville Timing Verification**

> Machine-verified Lean 4.36.0 formalization (`339/339` audited public [`342` public / `729` total] theorems across `15` files, `22,080` net LOC excluding top-line canary headers; **`63` pure-`Init` zero-axiom `[]` certificates** + `61` constructive `0`-`Classical.choice` = **`124/339 = 36.58%` constructive** + `215` standard classical; `100%` of numbered paper claims kernel-checked) and zero-float, zero-dependency `#![no_std]` `#![forbid(unsafe_code)]` Rust engine (`11,893` net LOC: `6,661` `src/` across `10` `src/*.rs` modules including `zeroize_ct.rs` secret scrubbing, full-tree status-mask `ffLDL` compact traversal with a single outer `ct_declassify_ffldl_status` boundary, and constant-time NTRU basis determinant validation `validate_ntru_basis_ct` + `5,232` `tests/` across `51/51` integration tests including `32/32` seam-exhaustion probes) certifying fixed-point `Q64.64`/`Q32.64`/`Q2.62`/`Q0.64` FFT/`ffLDL` arithmetic, 84-point Bernstein-certified degree-12 minimax `u64` `BerExp`, unconditional-tail universal bimodal & weak-triangle high-order Rényi-`2`/`256`/`512` security, 16-arm 8-scale `Q80.48` anytime-valid Ville timing verification, and prefix-free Golomb–Rice encoding across `FalconRound3` and two-stage `DraftFips206` (`mu = SHAKE256(hpk || 0x00 || len(ctx) || ctx || msg, 64)`).

- **Version:** `v1.1.0` (`FN-DSA-512` & `FN-DSA-1024`)
- **Founder & Chief Scientist:** Stella Tingjin Dong (Arche Research · Universal Axioms, Formal Verification & Machine-Verified Systems · ORCID: [0009-0003-0636-4761](https://orcid.org/0009-0003-0636-4761))
- **Website & Commercial Inquiries:** [arche-research.org](https://arche-research.org) · [Enterprise Licensing, Custom Audits & PQ Migration](https://arche-research.org/#engage) · [`enterprise@arche-research.org`](mailto:enterprise@arche-research.org) · Grants: [`grants@arche-research.org`](mailto:grants@arche-research.org)
- **Toolchain:** Lean `v4.36.0` + Mathlib `v4.36.0` (`22,080` net LOC across `15` files, `339/339` audited public [`342` public / `729` total] theorems, `63` pure-`Init` `[]` zero-axiom) & Rust `edition = "2021"` (`11,893` net LOC, `#![no_std]`, `#![forbid(unsafe_code)]`, zero crate dependencies, zero `alloc`, zero hardware `div`, zero IEEE-754 FP instructions, surviving `zeroize_ct` secret scrubbers)
- **Three-Way SSOT, 256-Box Interval Cert, Double-Blind KATs & TCHES Artifact Gate:** `51/51` SSOT golden vectors (`0`-byte diff from `ArcheFN/GoldenEmit.lean`) + `256/256` continuous rational interval boxes (`scripts/verify_bimodal_continuous_interval.py`, `0` gaps, `0` floats; paired with opposite-monotonicity subbox corner extrema `sigma_min_corner_cert` & `sigma_max_corner_cert` wired live into the 8th conjunct of `fips206_l2_ffsampling_composed_renyi_256_512_cert`) + `114/114` dual-profile E2E `FN-DSA-512`/`1024` signatures (`54 FalconRound3 + 54 DraftFips206 + 6 DraftFips206 ctx`) + `VerifyBoundsPolicy::Decoupled2047` default for both profiles (opt-in `Strict840`) + `48/48` tamper rejections (`12` Rust + `36` Python oracle) + `32/32` seam-exhaustion probes (including 1-Hot `CodecError` / `SignError` probes, constant-time `validate_ntru_basis_ct`, `_validated` signing/expansion, `_checked` wire verifiers, and full-tree `ffLDL` `.ct_declassify` scrubbing) + 16-arm 8-scale `Q80.48` anytime-valid rational Ville e-process CT harness (`9/9` targets `sup E_t <= 34.907 << 1,000 @ alpha = 1e-3`, `0` retries + `2/2` positive controls) + automated `168`-symbol `--emit=asm` gate (`scripts/verify_tches_artifact_gate.py`, `8/8` branch-free CT kernels, `1,936` net Python LOC across `4` verifiers)
- **License:** Dual-licensed under `Apache-2.0 OR MIT` ([`LICENSE-APACHE`](LICENSE-APACHE), [`LICENSE-MIT`](LICENSE-MIT))
- **Archival DOI:** [`10.5281/zenodo.25324737`](https://doi.org/10.5281/zenodo.25324737) (Concept DOI: [`10.5281/zenodo.25324736`](https://doi.org/10.5281/zenodo.25324736))
- **Technical Specification:** [`docs/FIPS206_TECHNICAL_NOTE.md`](docs/FIPS206_TECHNICAL_NOTE.md)

### Headline Impact (`Prior Fixed-Point Cliffs → ArcheFN v1.1.0`)

| Metric | Prior Ecosystem / Literature Risk | **`ArcheFN v1.1.0`** | Structural Gain |
| :--- | :--- | :--- | :--- |
| **NIST FIPS 206 On-Wire & RAM Tiers** | `ML-DSA-44` (`3,732 B`) · `SLH-DSA` (`7,888 B`) · `256–544 KiB` expanded key | **`1,563 B`** (`897+666 B`) · **Mode C1 `201.4 KiB < 256 KiB` · Mode S1 `89.0 / 175.3 KiB`** | **`2.39×–5.05×` smaller PQ wire + zero-slowdown `<256 KiB` & Cortex-M4 `<128 KiB` tiers** |
| **High-Order Rényi & Key Lifetime** | Rényi-2 square-root security halving · Unfused `Q32.64` fails at **`2⁵⁵ < 2⁶⁴`** | Kernel **`R₂₅₆ < 2` (`≤1.90b` E2E) & Path-A `N₁₀₂₄=2⁷⁵` `R₅₁₂ < 2`** · Fused **`2⁹⁶` sigs** | **Eliminates `R₂` security halving · `+41b` lifetime rescued (`+32b` past `2⁶⁴`)** |
| **Active Vulnerability Cliffs Refuted** | `CVE-2026-77382` (`R₂ > 2³⁹`) · `s≥64→63` (`R₂ ≥ 1,024`) · `x=12,288` `Q32.64` ovfl | `1/q`-first `Q32.64 == Q64.64` + **`7.88 ns`** Minimax-12 `BerExp` (`<2⁻⁶¹`) + `BitVec` masks | **`4.98×` faster `BerExp` (`+6.0b` precision) + `0`-bit KAT parity** |
| **End-to-End Rust Speed & Blind Audit** | Emulated `FPEMU` latency / retry-peeking Welch `t` / unproved `tsum` axioms | **`391.04 μs`** sign (`2,557/s`, **`2.82×` `FPEMU`**) · **`13.54 μs`** verify (**`73,838/s`**) | **`51/51` SSOT · `256`-box cert · `114/114` KATs · `32/32` seams · 16-arm Ville CT · `0 Real/tsum`** |

## Orthogonal Verification Topology & Crypto-Agility (`Arche` Series I)

`ArcheFN` is **`Series I · 03`** of [`Arche`](https://github.com/arche-research) (**`53,930` total net Lean 4.36.0 LOC** across `44` `.lean` files, **`617/617` audited public theorems** [`104` pure-`Init` `[]` zero-axiom, `1,713` total theorems & lemmas] audited strictly over subsets of `{propext, Classical.choice, Quot.sound}` + **`25,821` `#![no_std]` Rust `.rs` net LOC** + **`5,242` net Python 3 verifier LOC** — zero `sorry`, zero `Float`/`Real`, zero `native_decide`):

<p align="center">
  <a href="https://arche-research.org/#trilogy">
    <img src="https://raw.githubusercontent.com/arche-research/.github/main/assets/arche-trilogy-architecture.svg" alt="Arche Series I Orthogonal Verification Topology and Heterogeneous Crypto-Agility" width="100%" />
  </a>
</p>

| ID | Project | Orthogonal Domain | Mathematical Foundation & Cross-Artifact Bridge |
| :--- | :--- | :--- | :--- |
| **`I-01`** | [`ArcheFold`](https://github.com/arche-research/arche-fold) (`v1.2.0`) | Information-Theoretic Code-Based IOPP (`Folded-RS`) | KoalaBear F<sub>p<sup>12</sup></sub> contiguous power-arc Folded-RS adaptive multi-round & decoupled phase ceilings (`12,585` Lean LOC, `123/123` audited / `376` total thms [`20` pure `[]`], `4,962` Rust LOC [`18/18` tests], `2,036` Python LOC, MCA up to `122.32b`) |
| **`I-02`** | [`ArcheLat`](https://github.com/arche-research/arche-lat) (`v1.1.0`) | Cyclotomic Lattice Folding & Verifiable FHE | Cyclotomic R<sub>q</sub> = ℤ<sub>q</sub>[X]/(X<sup>d</sup>+1), tight challenges (`4.13×`), discrete-PMF Rényi-2 blind folding (`k=28→4/6/7`, `2λ→λ` Core-SVP) & `Northstar` F<sub>p<sup>12</sup></sub> bridge (`19,265` Lean LOC [`5,151` bare-kernel], `155/155` audited / `608` total thms [`21` pure `[]`], `8,966` Rust LOC, `1,270` Python LOC) |
| **`I-03`** | **[`ArcheFN`](https://github.com/arche-research/arche-fn)** *(this repo, `v1.1.0`)* | **Draft NIST FIPS 206 Zero-Float Signatures (`FN-DSA`)** | Zero-float `Q64.64`/`Q32.64`/`Q2.62`/`Q0.64` NTRU signing (`R₂₅₆/R₅₁₂ < 2`, `2⁵⁵→2⁹⁶` sigs, `391.0/13.5 μs`, `2.82×` `FPEMU`, `22,080` Lean LOC, `339/339` audited / `729` total thms [`63` pure `[]`], `11,893` Rust LOC [`51/51` tests], `1,936` Python LOC) |

> **Architecture Note — Homologous Verification Kernel, Heterogeneous Crypto-Agility:** All three Series I artifacts share one Lean 4.36.0 bare-kernel verification substrate (`104` pure-`Init` `[]` theorems across `53,930` net Lean LOC) while decoupling hardness assumptions. In the **Nominal Performance Regime** (`Lattice + Code-Based IOPP`), `ArcheFN` + `ArcheLat` + `ArcheFold` maximize bandwidth and latency efficiency. In a **Minimal-Assumption Regime** (`Lattice-Free: Code + Hash`), because **`ArcheFold` itself is information-theoretically sound—assuming neither lattices nor hashes in its core proof** (symmetric hashing enters only via Merkle/Fiat–Shamir SNARK compilation)—systems can decouple `ArcheLat` and `ArcheFN` while retaining the same Lean 4 trust base and pairing `ArcheFold` with stateless hash-based signatures (NIST FIPS 205 / SLH-DSA).

## Repository Architecture (`35,909` Total Net Source & Test LOC)

```text
arche-fn/
├── ArcheFN.lean                                  # Root Lean 4.36.0 library umbrella (19 net LOC; excludes AxiomAudit)
├── ArcheFN/
│   ├── Fixed/DyadicQ.lean                        # FixQ/CFixQ, Q0.64 unit twiddles (0-ULP), Q2.62 internal nodes (573 LOC, 25 pub / 28 tot)
│   ├── Fixed/TwosComplementWidthLift.lean        # Pure-Init 0-import 0-axiom [] hardware width-lifting & 4 seam certs (3,455 LOC, 39 pub / 179 tot)
│   ├── FFT/SplitFFTBounds.lean                   # Parseval energy, 120b HALF_ANGLES_Q120 certs & depth-k FFT trees (1,821 LOC, 61 pub / 82 tot)
│   ├── Security/RenyiDivergence.lean             # Pure-Q R_2/R_a, C_sens=16, weak-triangle R_2a/R_2 & CS lock (1,288 LOC, 44 aud [45 pub] / 47 tot)
│   ├── Security/ZeroAssumptionRenyi.lean         # Collapsed-tail Option iota & RCDT-72 high-order mixed R_a (1,136 LOC, 15 pub / 21 tot)
│   ├── Security/UniformCenterBimodalCert.lean    # Subbox corner extrema, q_tail <= 2/2^81, split-RCDT72 & Path-A u_4 (2,433 LOC, 15 aud [17 pub] / 38 tot)
│   ├── Security/AdaptiveTreeMartingaleRenyi.lean # Pure-Init 0-import 0-axiom [] adaptive ffSampling, T_max=128 Ville & 16-arm Q80.48 CT (3,061 LOC, 22 pub / 133 tot)
│   ├── Profile/FIPS206Cert.lean                  # CVE-2026-77382, 8-conjunct composed E2E R_256/512 capstone & Mode C1 SRAM (2,078 LOC, 28 pub / 53 tot)
│   ├── Sampling/BerExpAndSamplerZ.lean           # 84-pt Bernstein Minimax-12 BerExp, BitVec masks/RCDT & joint rej. (1,903 LOC, 29 pub / 50 tot)
│   ├── LDL/FusedOpsAndOverflow.lean              # Q32.64 1/q-first (x=12288), analytic Newton/Heron, keygen leaf floor & 2^96 rescue (876 LOC, 23 pub / 33 tot)
│   ├── EndToEnd/FFSamplingAndSign.lean           # GPV ring, |l10|<1 ffLDL, prefix-free codec, +-2047 interop, two-stage mu/ctx (2,022 LOC, 29 pub / 53 tot)
│   ├── EndToEnd/SigningPipelineRefinement.lean   # 5-stage pipeline, 2-sided stage2 leaf/ccs band guard, List.ofFn s2 & lex term. (855 LOC, 6 pub / 9 tot)
│   ├── GoldenEmit.lean                           # Lean SSOT 51/51 golden emitter & 0-ULP parity certificates (164 LOC, 3 pub / 3 tot)
│   └── AxiomAudit.lean                           # Transitive #print axioms audit across all 339 audited public theorems (396 LOC)
├── rust/arche-fn-core/
│   ├── Cargo.toml                                # Zero-dependency #![no_std] Rust crate manifest (Apache-2.0 OR MIT)
│   ├── src/                                      # 6,661 LOC (#![no_std], #![forbid(unsafe_code)], 0 alloc, 0 floats, 10 modules)
│   │   ├── lib.rs                                # Public API, SigningProfile, VerifyBoundsPolicy, _validated & _checked exports (122 LOC)
│   │   ├── zeroize_ct.rs                         # #![forbid(unsafe_code)] black_box + SeqCst fence scrubbers & RAII stack guards (269 LOC)
│   │   ├── dyadic.rs                             # Branchless I256, Q64_64, Q0.64 unit cmul, Q2.62 (i64) & Q32.64 checks (687 LOC)
│   │   ├── fft.rs                                # Natural-order Option A compact Q0.64 twiddles (0 runtime bitrev) & panic-free FFT (418 LOC)
│   │   ├── ldl.rs                                # INVQ_WIDE_64 scaling & division-free range-reduced RECIP/SQRT_FUSED (259 LOC)
│   │   ├── sampler.rs                            # Default degree-12 minimax u64 BerExp, branchless r-clamp, CT shift clamp, RCDT-72 (291 LOC)
│   │   ├── sha3.rs                               # FIPS 202 Keccak-f[1600], Drop-zeroized Shake256 & DraftFips206 mu/ctx HashToPoint (390 LOC)
│   │   ├── ntt.rs                                # Precomputed mod-12289 negacyclic NTT/INTT & RAII-scrubbed NTRU checks (333 LOC)
│   │   ├── codec.rs                              # CT fit gate, branchless fixed-trip Golomb-Rice packing & airlock PK/sig codec (418 LOC)
│   │   └── sign.rs                               # Full-tree CT ffLDL + ct_declassify, validate_ntru_basis_ct, Fast/C1/S1 & _checked verify (3,474 LOC)
│   └── tests/                                    # 5,232 net LOC (51/51 tests across 3 suites)
│       ├── fixtures/archefn_ssot_golden.json     # 51 three-way Lean <-> Rust <-> Python SSOT golden vectors (incl. 6 Q2.62)
│       ├── parity_and_bench.rs                   # 51/51 SSOT parity, Gate B adversarial tests & micro-bench (981 net LOC, 11 tests)
│       ├── e2e_fndsa_kat.rs                      # 114 KATs, VerifyBoundsPolicy, 16-arm Q80.48 Ville CT (9/9 + 2 pos. ctrl) (2,598 net LOC, 8 tests)
│       └── seam_exhaustion.rs                    # 32 boundary, 2-sided leaf, 1-Hot Codec/SignError, NTRU det & C1 CT ffLDL probes (1,653 net LOC, 32 tests)
├── scripts/                                      # 1,936 net LOC (4 pure-stdlib zero-float Python 3 verifiers)
│   ├── gen_ntru_test_keys.py                     # Zero-float Pornin-Prest NTRU keypair generator (f*G - g*F = 12289) (405 net LOC)
│   ├── verify_bimodal_continuous_interval.py     # 256-box (16x16, 0-gap, 0-float) pure-Fraction bimodal & Path-A u_4 verifier (447 net LOC)
│   ├── verify_fndsa_e2e_oracle.py                # Zero-shared-code Python 3 oracle (51 SSOT, 114 KATs, interop, 36 tamper probes) (653 net LOC)
│   └── verify_tches_artifact_gate.py             # 168-symbol --emit=asm 8/8 CT/zero-div/zero-FP/zeroize & canary-aware doc gate (431 net LOC)
├── tests/fixtures/
│   ├── fndsa_ntru_keys.json                      # 3 real FN-DSA-512 + 3 real FN-DSA-1024 Pornin-Prest NTRU keypairs
│   └── archefn_v1_54kat_receipt.json             # 114 deterministic E2E receipts (54 FalconRound3 + 54 DraftFips206 + 6 ctx) + interop
└── docs/FIPS206_TECHNICAL_NOTE.md                # Formal NIST FIPS 206 Public Comment & technical specification
```

## All 339 Foundationally Audited Lean 4.36.0 Public Theorems (`63` Pure-`Init` `[]` · `124/339 = 36.58%` Constructive)

Every audited public theorem (`339/339` audited public [`342` public / `729` total] across `15` files, `22,080` net LOC excluding top-line canary headers, `15/15` `set_option autoImplicit false`) is transitively audited in [`ArcheFN/AxiomAudit.lean`](ArcheFN/AxiomAudit.lean) under `-DwarningAsError=true` with **`0` `sorry`, `0` `admit`, `0` `axiom`, `0` `native_decide`, `0` `Float`/`Real`/`ENNReal`/`MeasureTheory`**, stratifying strictly as:
- **`63` Pure-`Init` Zero-Axiom (`[]`)**: `does not depend on any axioms` (`39/39` in `TwosComplementWidthLift.lean` [`0` imports], `22/22` in `AdaptiveTreeMartingaleRenyi.lean` [`0` imports], plus `2` core lemmas `finSum_zero` and `falcon_round3_rejects_nonempty_ctx`);
- **`61` Constructive (`0` `Classical.choice`)**: `22` `{propext}` + `1` `{Quot.sound}` + `38` `{propext, Quot.sound}`;
- **`215` Standard Classical**: `⊆ {propext, Classical.choice, Quot.sound}`.

| Module (`Net LOC` / `Aud [Pub]` / `Total`) | Pure `[]` / Key Audited Lean 4.36.0 Declarations |
| :--- | :--- |
| **`Fixed/TwosComplementWidthLift.lean`** (`3,455` / `39` / `179`) | **`39/39` `[]` (`0` imports)**: `wrapSignedWidth_eq_self_of_inSignedWidth`, `inner_product_width_lifting_no_wrap`, `unsigned_abs_mul_q0_64_min_safe`, `q120_to_q64_shift_saturation_exact`, `ber_exp_clamped_input_safe`, `encoded_sig_fits_bit_budget_safe`, `clampExpShift` `BitVec 128 -> BitVec 32` |
| **`Security/AdaptiveTreeMartingaleRenyi.lean`** (`3,061` / `22` / `133`) | **`22/22` `[]` (`0` imports)**: `adaptive_ffsampling_supermartingale_bound`, `doob_optional_stopping_supermartingale_pure`, `ville_maximal_inequality_pure`, `rejection_stopping_time_ville_renyi_bound`, `welch_retry_peeking_inflates_type1_witness`, `anytime_valid_ct_grid16_q80_48_ville_bound`, `ct_grid16_q80_48_deterministic_leak_44` (`> 11.1×` vs `491` pairs) |
| **`Security/UniformCenterBimodalCert.lean`** (`2,433` / `15 [17]` / `38`) | `sigma_min_corner_cert`, `sigma_max_corner_cert` (`(sigmaBoxHi v)^2/(sigmaBoxLo v)^2 <= 9/8`), `makeLeafParamFix_quantization_and_ccs_cancel_cert`, `bimodal_center_reflection_symmetry`, `bimodal_gaussian_tail_unconditional_bound_cert`, `uniform_center_sigma_bimodal_renyi_256_512_unconditional_cert`, `ntru_determinant_high_sigma_amortization_1024_cert` |
| **`Profile/FIPS206Cert.lean`** (`2,078` / `28` / `53`) | `q32_32_signing_renyi_catastrophe`, `fips206_q64_64_full_modulus_no_overflow`, `ffSampling_merge_centered_linearity_l2_bound`, `fips206_l2_ffsampling_composed_renyi_256_512_cert` (8th conjunct live-wired to `uniform_center_sigma_bimodal_renyi_256_512_cert`), `prest_weak_triangle_composed_event_pow_lt`, `fips206_unified_e2e_weak_triangle_bit_loss_cert`, `compact_mode_c1_sram_and_q32_64_safe` |
| **`EndToEnd/FFSamplingAndSign.lean`** (`2,022` / `29` / `53`) | `ntru_gpv_verify_congruence`, `ffldl_2x2_exact_factorization`, `ffldl_self_adjoint_split_l10_lt_one`, `s2_bitstream_prefix_free_roundtrip`, `s2_wire_bytes_fn1024_and_2047_boundary_witnesses`, `verify_decoupled_linf2047_interop`, `falcon_round3_rejects_nonempty_ctx` (`[]`), `draft_fips206_two_stage_mu_ctx_domain_separation` |
| **`Sampling/BerExpAndSamplerZ.lean`** (`1,903` / `29` / `50`) | `finSum_zero` (`[]`), `expNegPoly_alternating_sandwich`, `berExp_minimax12_q0_64_bernstein_cert`, `berExp_keep_mask_bitvec_exact`, `rcdt72_full_scan_bitvec128_exact`, `fips206_norm_gate_bitvec64_exact` |
| **`FFT/SplitFFTBounds.lean`** (`1,821` / `61` / `82`) | `butterfly_parseval_energy`, `fftTree_parseval_energy`, `splitStepFix_error_le`, `mergeStepFix_error_le`, `splitFFT_depth_error_bound`, `mergeFFT_depth_error_bound`, `halfAnglesQ120_unit_cert`, `halfAnglesQ120_recurrence_cert` |
| **`Security/RenyiDivergence.lean`** (`1,288` / `44 [45]` / `47`) | `discrete_gaussian_sensitivity_csens16_cert`, `fips206_ntru_det_fisher_weight_halving_cert`, `renyi2_ge_one`, `renyi2_quadratic_cancellation`, `renyiPowSum_prod_multiplicative`, `one_add_pow_asymmetric_quad_bound`, `renyi_high_order_cauchy_schwarz_rejection_lock`, `renyiPowSum_weak_triangle_sq`, `renyiPowSum_weak_triangle_same_even` |
| **`Security/ZeroAssumptionRenyi.lean`** (`1,136` / `15` / `21`) | `tailSplit_optionPMF_isProb`, `zero_assumption_high_order_event_security`, `zero_assumption_finite_tail_event_security`, `renyi2_rcdt72_mixed_mult_add_cert`, `renyiPowSum_sub_high_order_mixed_bound`, `rcdt72_berexp_concrete_renyi_256_512_prest_cert` |
| **`LDL/FusedOpsAndOverflow.lean`** (`876` / `23` / `33`) | `q32_64_mul_F_before_div_q_overflows`, `q32_64_scale_invq_first_no_overflow_and_kat_equiv`, `newtonRecipIter_analytic_fips206_bound`, `newtonSqrtIter_analytic_fips206_bound`, `keygen_sigma_max_implies_leaf_floor`, `unfused_q32_64_fails_nist_2pow64_budget`, `fused_q32_64_exceeds_2pow96_signatures` |
| **`EndToEnd/SigningPipelineRefinement.lean`** (`855` / `6` / `9`) | `stage2PublicKeyAndBasisCheck` (two-sided `Q64.64` `ccs_min`/`ccs_max` & `sigma_max = 18205` guard), `signing_pipeline_fail_closed_rejection`, `verify_policy_decoupled2047_default_and_strict840_optin`, `signing_pipeline_lexicographic_termination`, `stage2_two_sided_leaf_guard_sound_and_fail_closed`, `archefn_v3_compositional_trust_boundary_seal` |
| **`Fixed/DyadicQ.lean`** (`573` / `25` / `28`) | `FixQ.mulRoundNearest_error_bound`, `FixQ.q64_64_mul_no_overflow`, `FixQ.q2_62_compact_internal_l10_safe`, `CFixQ.cmul_pos_i_zero_ulp`, `CFixQ.cmulUnitQ0_64_zero_ulp_equiv`, `CFixQ.cmulRound_perturbed_error_bound` |
| **`GoldenEmit.lean`** (`164` / `3` / `3`) | `ssot_golden_compact_cmul_zero_ulp_cert`, `ssot_golden_codec_and_berexp_cert`, `ssot_golden_q2_62_round_promote_cert` (`51/51` `0`-byte JSON diff) |

## `#![no_std]` Constant-Time Rust Engine, Three RAM Profiles & Benchmarks (`arche-fn-core`)

`arche-fn-core` compiles under `#![no_std]` and `#![forbid(unsafe_code)]` with `RUSTFLAGS="-D warnings"` (`0` warnings), zero external crates, zero heap allocation (`0 B` `alloc`), zero `udiv`/`sdiv`, and **zero IEEE-754 floating-point arithmetic instructions** (verified automatically across `168` emitted symbols via `scripts/verify_tches_artifact_gate.py` on `--release --emit=asm`, certifying **`8/8` branch-free CT kernels** [`sampler_z_trial_q64_64_ct`, `sqrt_pos_fused_q64_64`, `recip_pos_fused_q64_64`, `horner_berexp_minimax12_u64`, `ber_exp_strict_u64`, `cmul_unit_q0_64`, `cmul_compact_q0_64`, `cmul_round_q64_64`], branchless fixed-trip `encode_sig_inner`, full-tree status-mask `build_ffldl_subtree_compact` with `0` `?` early returns and a single outer `ct_declassify_ffldl_status` boundary, constant-time NTRU basis determinant validation `validate_ntru_basis_ct` [`(f * G - g * F) == 12289` in `ℤ[X]/(X^N + 1)`] with `try_expand_validated_{secret,compact}_key_{512,1024}`, `sign_fndsa_{512,1024}_dyn_validated`, and `verify_fndsa_{512,1024}_{h_,}checked`, and surviving `zeroize_ct` stores + memory fences on `ExpandedKey{512,1024}`, `CompactExpandedKey{512,1024}`, and `Shake256` `Drop` impls). All `9/9` micro-kernel and `FN-DSA-512/1024` signing targets pass the 16-arm 8-scale `Q80.48` anytime-valid rational Ville e-process CT harness (`sup E_t <= 34.907 << 1,000` at `alpha = 1e-3`, `0` retries), paired with `2/2` sabotage positive-control rejections (`tau = 44` and `2,038` pairs).

**Protocol & Wire-Compatibility Scope:** `SigningProfile::FalconRound3` preserves 100% bit-identical Round-3/v0-draft signatures (`54/54` KATs unchanged) and strictly rejects non-empty `ctx`, while `SigningProfile::DraftFips206` implements the Draft FIPS 206 two-stage `mu = SHAKE256(hpk || 0x00 || len(ctx) || ctx || msg, 64)` + `SHAKE256(salt || mu)` domain separation with `ctx.len() <= 255` (`*_with_context` APIs across Fast, Mode C1, Mode S1, and verification) and explicit `VerifyBoundsPolicy` (`Decoupled2047` default for **both** `FalconRound3` and `DraftFips206` third-party interop; `Strict840` opt-in via `*_with_policy`). Final NIST FIPS 206 CAVP wire header/encoding vectors remain contingent on NIST's published Draft/Final FIPS 206 specification.

### Measured End-to-End `FN-DSA` Benchmarks (`+neon` vs `-neon`, Apple M3 Max, `rustc 1.100.0 --release`)

| End-to-End Operation / Profile | Wire (`PK` / `Sig`) | `+neon` (`us` / `ops/s`) | `-neon` (`us` / `ops/s`) | Key + Live RAM Notes |
| :--- | :--- | ---: | ---: | :--- |
| `expand_secret_key_512` (Fast / Mode C1) | `897 B` / `666 B` | `722.56` / `1,383` | `718.73` / `1,391` | `256.0 / 148.0 KiB` key (`1.50×` `FPEMU`) |
| **`sign_fndsa_512` (Fast `Q64.64`)** | `897 B` / `666 B` | **`391.04`** / **`2,557`** | `389.04` / `2,570` | **`2.82×` vs `FPEMU`** (`1,102.88 us`); `256.0 KiB` key |
| **`sign_fndsa_512_compact` (Mode C1)** | `897 B` / `666 B` | **`388.42`** / **`2,574`** | `386.12` / `2,589` | **`< 256 KiB` SRAM tier** (`148.0 KiB` key; `<= 2`-ULP `Q2.62`) |
| **`sign_fndsa_512_dyn` (Mode S1 stream)** | `897 B` / `666 B` | `1,212.67` / `824` | `1,236.44` / `808` | **`< 128 KiB` SRAM tier** (`0`-bit == Fast) |
| **`verify_fndsa_512` (`Decoupled2047`)** | `897 B` / `666 B` | **`13.54`** / **`73,838`** | `16.23` / `61,601` | Precomputed mod-`12289` NTT (`2.02×` vs. on-the-fly NTT) |
| `expand_secret_key_1024` (Fast / Mode C1) | `1,793 B` / `1,280 B` | `1,500.37` / `666` | `1,507.70` / `663` | `544.0 / 312.0 KiB` key (`1.61×` `FPEMU`) |
| **`sign_fndsa_1024` (Fast `Q64.64`)** | `1,793 B` / `1,280 B` | **`792.41`** / **`1,261`** | `799.09` / `1,251` | **`2.98×` vs `FPEMU`** (`2,361.26 us`); `544.0 KiB` key |
| **`sign_fndsa_1024_compact` (Mode C1)** | `1,793 B` / `1,280 B` | **`781.60`** / **`1,279`** | `796.83` / `1,254` | `312.0 KiB` compact key (`0`-bit parity on `114/114` KATs) |
| **`sign_fndsa_1024_dyn` (Mode S1 stream)** | `1,793 B` / `1,280 B` | `2,524.75` / `396` | `2,600.06` / `384` | **`< 256 KiB` SRAM tier** (`0`-bit == Fast) |
| **`verify_fndsa_1024` (`Decoupled2047`)** | `1,793 B` / `1,280 B` | **`26.60`** / **`37,589`** | `33.83` / `29,556` | Precomputed mod-`12289` NTT (`2.12×` vs. on-the-fly NTT) |

### Measured Kernel Primitive Micro-Benchmarks (`+neon` vs `-neon`, Apple M3 Max, `rustc 1.100.0 --release`)

| Kernel Operation | Format / Domain | `+neon` | `-neon` | Verified Accuracy / Constant-Time Property |
| :--- | :--- | ---: | ---: | :--- |
| `split_fft / merge_fft_q64_64_512` | `0`-`bitrev` Option A `Q0.64` | `9.96 / 7.82 us` | `9.86 / 7.86 us` | `0`-ULP vs `Q64.64`; max `23,766` ULPs (`< 2^-49.4`) |
| `split_fft / merge_fft_q64_64_1024` | `0`-`bitrev` Option A `Q0.64` | `22.17 / 17.51 us` | `22.04 / 17.77 us` | `0`-ULP vs `Q64.64`; max `25,714` ULPs (`< 2^-49.3`) |
| `newton_recip_fused_q64_64` | Wide `Q7.120 -> Q64.64` | `48.73 ns` | `48.39 ns` | `<= 1–2` ULPs, `0` `div`, `0` branches, Ville `sup E_t <= 1.24` |
| `newton_sqrt_fused_q64_64` | Wide `Q7.120 -> Q64.64` | `286.50 ns` | `288.85 ns` | Division-free Heron/Newton + 120-bit `invSqrt2Q120`, `0` branches |
| **`minimax12_u64 + ber_exp_strict_u64`** | **Default degree-12 `Q0.64`** | **`7.88 ns`** | **`7.62 ns`** | **`4.98×` faster** than Horner-16 (`39.22 ns`), `< 2^-61`, `0` branches |
| `ber_exp_strict_q64_64` (shift + mask) | Native `BitVec 64` mask | `1.03 ns` | `1.03 ns` | Branchless `s >= 64 -> 0` shift-clamping immunity |
| `base_sampler_rcdt_ct` | 18-entry 72-bit `BitVec 128` | `4.61 ns` | `10.11 ns` | Branchless full-table scan (`sampler_z_trial` `0` branches) |

## Offline Reproduction, 256-Box Interval Cert, 114-KAT Oracle & Foundational Axiom Audit

```bash
# 1. Build all 15 Lean 4.36.0 modules and run strict zero-warning axiom audit (339/339 public thms; 63 pure [])
lake build
lake env lean -DwarningAsError=true ArcheFN/AxiomAudit.lean

# 2. Verify 0-byte SSOT golden parity between Lean emitter and Rust/Python fixture (51/51 vectors)
lake env lean --run ArcheFN/GoldenEmit.lean | diff -u rust/arche-fn-core/tests/fixtures/archefn_ssot_golden.json -

# 3. Run zero-float #![no_std] Rust 51/51 test suite (51-SSOT, 114-KATs, 32 seam probes, 9/9 + 2 Ville CT audit)
RUSTFLAGS="-D warnings" cargo test --manifest-path rust/arche-fn-core/Cargo.toml --offline --release -- --test-threads=1

# 4. Run 256-box pure-Fraction continuous bimodal interval cert & zero-shared-code 114-KAT E2E Python oracle
python3 -B scripts/verify_bimodal_continuous_interval.py
python3 -B scripts/verify_fndsa_e2e_oracle.py

# 5. Run automated 168-symbol TCHES --emit=asm CT (8/8 0-branch), zero-div, zero-FP, zeroize_ct & canary-aware doc gate
python3 -B scripts/verify_tches_artifact_gate.py --check-lean-docs
```

## Enterprise Licensing, Custom Formal Verification & Grants (`M1–M4`)

The Lean 4.36.0 formalization, `#![no_std]` Rust engine, and pure-rational Python verification suite in this repository are pure open-source software dual-licensed under `Apache-2.0 OR MIT`. Follow-on open-source Milestones `M1–M4` cover: (`M1`) on-device `#![no_std]` `NTRUSolve` key generation and final NIST FIPS 206 CAVP wire vectors; (`M2`) physical 32-bit Cortex-M4/RISC-V cycle counts and power/EM TVLA with Boolean/arithmetic masking; (`M3`) Charon/Aeneas MIR-to-Lean translation validation paired with `ct-verif`/`BINSEC/REL`; and (`M4`) `RustCrypto` `signature` traits and `libarchefn` C ABI bindings. Organizations seeking production hardening, hardware audits, or milestone sponsorship can engage **Arche Research** directly:

- **Custom Formal Verification & FIPS 206 Audits:** Zero-`sorry` Lean 4 verification for fixed-point lattice signatures, high-order Rényi security proofs, and constant-time assembly gates.
- **Embedded Silicon & Enterprise SLAs:** Production ARM Cortex-M4/RISC-V/HSM integration, side-channel masking, and commercial support agreements.
- **Contact:** [arche-research.org/#engage](https://arche-research.org/#engage) · Enterprise & Licensing: [`enterprise@arche-research.org`](mailto:enterprise@arche-research.org) · Grants: [`grants@arche-research.org`](mailto:grants@arche-research.org) · Security: [`security@arche-research.org`](mailto:security@arche-research.org)

## Citation

Metadata is provided in [`CITATION.cff`](CITATION.cff) (CFF 1.2.0):

```bibtex
@software{dong2026archefn,
  author       = {Dong, Stella Tingjin},
  title        = {{ArcheFN}: Machine-Verified Fixed-Point Specification and Constant-Time \#![no\_std] Signing Engine for Draft {NIST FIPS 206} --- Zero-Float Bimodal R\'enyi-256/512 Bounds, Pure-$\mathbb{Q}$ Weak-Triangle Composition, and 16-Arm Ville Timing Verification},
  version      = {1.1.0},
  year         = {2026},
  month        = dec,
  doi          = {10.5281/zenodo.25324737},
  url          = {https://github.com/arche-research/arche-fn},
  note         = {Arche Research, ORCID: 0009-0003-0636-4761},
  license      = {Apache-2.0 OR MIT}
}
```

## License

Copyright (c) 2026 Stella Tingjin Dong.

Dual-licensed under either the [Apache License, Version 2.0](LICENSE-APACHE) or the [MIT License](LICENSE-MIT), at your option.
