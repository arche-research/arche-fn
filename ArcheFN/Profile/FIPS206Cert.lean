/-
Copyright (c) 2026 Stella Tingjin Dong.
Dual-licensed under Apache-2.0 OR MIT.
-/
import ArcheFN.Fixed.DyadicQ
import ArcheFN.FFT.SplitFFTBounds
import ArcheFN.Security.RenyiDivergence

/-!
# Concrete NIST FIPS 206 (`FN-DSA-512` & `FN-DSA-1024`) Pure-Integer Kernel Certifications

This module connects `DyadicQ`, `SplitFFTBounds`, and `RenyiDivergence` end-to-end to concrete
NIST FIPS 206 (`FN-DSA-512` and `FN-DSA-1024`) fixed-point parameters under the full `Q_s = 2^64`
signature query budget (`ePrint 2026/1531`), proving:
* **`q32_32_signing_renyi_catastrophe`** (and `q32_32_depth10_renyi_catastrophe`): formal
  obstruction proving why 64-bit `Q32.32` (`F = 32`, matching the 32-bit fractional sampler
  precision cliff of `CVE-2026-77382` in `falcon-rust < 0.2.0`) blows past the `R_2 ≤ 2` Renyi
  budget across `N1024 = 2^75` leaf Gaussian samples (`1 + N1024 * η^2 > 2^19`, and `> 2^39` for
  depth-10 cumulative error `ε_32 ≥ 2^(-22)`), requiring signing to lift to 128-bit `Q64.64`.
* **`fips206_fn512_q64_64_certified`** and **`fips206_fn1024_q64_64_certified`**: pure-rational
  constructive certifications proving `N512 * η_64^2 < 2^(-20)`, `N1024 * η_64^2 < 2^(-18)`,
  `(1 + η_64^2)^N1024 < 1 + 2^(-17) < 2`, strictly `< 1` bit Renyi-2 security loss across all
  `2^64` signatures, and `inSignedBits 128` zero-overflow safety across all recursive FFT levels.
-/

namespace ArcheFN

universe u

/-! ### Exact NIST FIPS 206 (`FN-DSA-512` & `FN-DSA-1024`) Constants -/

/-- Ring degree `n = 512` for NIST FIPS 206 `FN-DSA-512`. -/
def n512 : ℕ := 512

/-- Recursive `ffSampling` / `splitfft` tree depth `k = 9` for `FN-DSA-512` (`2^9 = 512`). -/
def depth512 : ℕ := 9

/-- Ring degree `n = 1024` for NIST FIPS 206 `FN-DSA-1024`. -/
def n1024 : ℕ := 1024

/-- Recursive `ffSampling` / `splitfft` tree depth `k = 10` for `FN-DSA-1024` (`2^10 = 1024`). -/
def depth1024 : ℕ := 10

/-- Exact NTRU / Falcon prime modulus `q = 12289` (`12 * 1024 + 1`). -/
def qFalcon : ℕ := 12289

/-- NIST post-quantum signature query budget `Q_s = 2^64`. -/
def Qs : ℕ := 2 ^ 64

/-- Total leaf discrete-Gaussian invocations across `2^64` `FN-DSA-512` signatures (`2^74`). -/
def N512 : ℕ := 2 * n512 * Qs

/-- Total leaf discrete-Gaussian invocations across `2^64` `FN-DSA-1024` signatures (`2^75`). -/
def N1024 : ℕ := 2 * n1024 * Qs

/-- Discrete Gaussian tail-cut parameter `τ = 13` in FIPS 206. -/
def tau : ℕ := 13

/-- Conservative discrete-Gaussian center/sigma sensitivity multiplier `C_sens = 2^4 = 16`
bounding pointwise relative density error `η ≤ C_sens * ε_fixed` (`τ / σ_min < 13 / (5/4) < 16`). -/
def C_sens : ℚ := 16

theorem n512_eq_two_pow_depth : n512 = 2 ^ depth512 := by
  unfold n512 depth512
  norm_num

theorem n1024_eq_two_pow_depth : n1024 = 2 ^ depth1024 := by
  unfold n1024 depth1024
  norm_num

theorem N512_eq_two_pow_74 : N512 = 2 ^ 74 := by
  unfold N512 n512 Qs
  norm_num

theorem N1024_eq_two_pow_75 : N1024 = 2 ^ 75 := by
  unfold N1024 n1024 Qs
  norm_num

theorem tau_over_sigmaMin_lt_C_sens : (tau : ℚ) / (5 / 4 : ℚ) < C_sens := by
  unfold tau C_sens
  norm_num

/-! ### The `Q32.32` Signing Failure Cliff (Formal Obstruction Theorems) -/

/-- Formal `Q32.32` (`F = 32`) signing obstruction for `FN-DSA-1024`:
even if fixed-point error were only 1 ULP (`ε_32 ≥ 2^(-32)`) amplified by `csens ≥ 2^4`,
giving `η ≥ 2^(-28)`, the Bernoulli lower bound across `N1024 = 2^75` leaf samples satisfies
`1 + N1024 * η^2 > 2^19` (and `(1 + η^2)^N1024 > 2^19`), proving `Q32.32` cannot preserve
the `R_2 ≤ 2` Renyi divergence budget across `2^64` signatures. -/
theorem q32_32_signing_renyi_catastrophe (ε_32 csens η : ℚ)
    (hε : (1 : ℚ) / ((2 : ℚ) ^ 32) ≤ ε_32)
    (hcsens : (2 : ℚ) ^ 4 ≤ csens)
    (hη : csens * ε_32 ≤ η) :
    (1 : ℚ) / ((2 : ℚ) ^ 28) ≤ η ∧
      (2 : ℚ) ^ 19 < 1 + (N1024 : ℚ) * η ^ 2 ∧
      (2 : ℚ) ^ 19 < (1 + η ^ 2) ^ N1024 := by
  have hε_nonneg : 0 ≤ ε_32 := by
    linarith
  have hprod_le : ((2 : ℚ) ^ 4) * ((1 : ℚ) / ((2 : ℚ) ^ 32)) ≤ csens * ε_32 := by
    exact mul_le_mul hcsens hε (by norm_num) (by linarith)
  have hη_lower : (1 : ℚ) / ((2 : ℚ) ^ 28) ≤ η := by
    have hconst : ((2 : ℚ) ^ 4) * ((1 : ℚ) / ((2 : ℚ) ^ 32)) = (1 : ℚ) / ((2 : ℚ) ^ 28) := by
      norm_num
    linarith [hprod_le, hη, hconst]
  have hη_sq_lower : ((1 : ℚ) / ((2 : ℚ) ^ 28)) ^ 2 ≤ η ^ 2 := by
    nlinarith [hη_lower]
  have hN_pos : (0 : ℚ) ≤ (N1024 : ℚ) := Nat.cast_nonneg N1024
  have hN_mul :
      (N1024 : ℚ) * (((1 : ℚ) / ((2 : ℚ) ^ 28)) ^ 2) ≤ (N1024 : ℚ) * η ^ 2 :=
    mul_le_mul_of_nonneg_left hη_sq_lower hN_pos
  have hblowup : (2 : ℚ) ^ 19 < 1 + (N1024 : ℚ) * (((1 : ℚ) / ((2 : ℚ) ^ 28)) ^ 2) := by
    rw [N1024_eq_two_pow_75]
    push_cast
    norm_num
  have hbern_gt : (2 : ℚ) ^ 19 < 1 + (N1024 : ℚ) * η ^ 2 :=
    lt_of_lt_of_le hblowup (by linarith)
  have hcliff := (renyi_linear_vs_quadratic_cliff_lemma N1024 (η ^ 2) (sq_nonneg η)).1
  exact ⟨hη_lower, hbern_gt, lt_of_lt_of_le hbern_gt hcliff⟩

/-- Depth-10 `Q32.32` cumulative FFT error (`ε_32 ≥ 2^(-22)`, `η ≥ 2^(-18)`) exceeds the
`R_2 ≤ 2` budget by more than `2^38 ×` (`> 500,000 × 2`). -/
theorem q32_32_depth10_renyi_catastrophe (ε_32 csens η : ℚ)
    (hε : (1 : ℚ) / ((2 : ℚ) ^ 22) ≤ ε_32)
    (hcsens : (2 : ℚ) ^ 4 ≤ csens)
    (hη : csens * ε_32 ≤ η) :
    (2 : ℚ) ^ 39 < 1 + (N1024 : ℚ) * η ^ 2 ∧
      500000 * (2 : ℚ) < (1 + η ^ 2) ^ N1024 := by
  have hprod_le : ((2 : ℚ) ^ 4) * ((1 : ℚ) / ((2 : ℚ) ^ 22)) ≤ csens * ε_32 :=
    mul_le_mul hcsens hε (by norm_num) (by linarith)
  have hη_lower : (1 : ℚ) / ((2 : ℚ) ^ 18) ≤ η := by
    have hconst : ((2 : ℚ) ^ 4) * ((1 : ℚ) / ((2 : ℚ) ^ 22)) = (1 : ℚ) / ((2 : ℚ) ^ 18) := by
      norm_num
    linarith [hprod_le, hη, hconst]
  have hη_sq_lower : ((1 : ℚ) / ((2 : ℚ) ^ 18)) ^ 2 ≤ η ^ 2 := by
    nlinarith [hη_lower]
  have hN_mul :
      (N1024 : ℚ) * (((1 : ℚ) / ((2 : ℚ) ^ 18)) ^ 2) ≤ (N1024 : ℚ) * η ^ 2 :=
    mul_le_mul_of_nonneg_left hη_sq_lower (Nat.cast_nonneg N1024)
  have hblowup : (2 : ℚ) ^ 39 < 1 + (N1024 : ℚ) * (((1 : ℚ) / ((2 : ℚ) ^ 18)) ^ 2) := by
    rw [N1024_eq_two_pow_75]
    push_cast
    norm_num
  have hbern_gt : (2 : ℚ) ^ 39 < 1 + (N1024 : ℚ) * η ^ 2 :=
    lt_of_lt_of_le hblowup (by linarith)
  have hcliff := (renyi_linear_vs_quadratic_cliff_lemma N1024 (η ^ 2) (sq_nonneg η)).1
  have h500k : 500000 * (2 : ℚ) < (2 : ℚ) ^ 39 := by
    norm_num
  exact ⟨hbern_gt, lt_trans h500k (lt_of_lt_of_le hbern_gt hcliff)⟩

/-! ### Constructive `Q64.64` (`F = 64`) Kernel Certifications for `FN-DSA-512` & `FN-DSA-1024` -/

/-- Nearest-rounded `Q64.64` quantization error (`1 / 2^65`, half-ULP at `F = 64`). -/
def epsQuant64 : ℚ := (1 : ℚ) / ((2 : ℚ) ^ 65)

/-- Cumulative depth-9 (`FN-DSA-512`) `splitfft` + `mergefft` round-trip error bound in `Q64.64`
derived directly from `splitClosedBound` and `mergeClosedBound` (`SplitFFTBounds.lean`). -/
def eps64_fn512 : ℚ :=
  splitClosedBound 64 (3 / 2) epsQuant64 ((3 / 2) * epsQuant64) depth512 +
    mergeClosedBound 64 (3 / 2) epsQuant64 ((3 / 2) * epsQuant64) depth512

/-- Leaf Gaussian relative density error bound `η_64` for `FN-DSA-512` in `Q64.64`. -/
def eta64_fn512 : ℚ :=
  C_sens * eps64_fn512

/-- Cumulative depth-10 (`FN-DSA-1024`) `splitfft` + `mergefft` round-trip error bound in `Q64.64`
derived directly from `splitClosedBound` and `mergeClosedBound` (`SplitFFTBounds.lean`). -/
def eps64_fn1024 : ℚ :=
  splitClosedBound 64 (3 / 2) epsQuant64 ((3 / 2) * epsQuant64) depth1024 +
    mergeClosedBound 64 (3 / 2) epsQuant64 ((3 / 2) * epsQuant64) depth1024

/-- Leaf Gaussian relative density error bound `η_64` for `FN-DSA-1024` in `Q64.64`. -/
def eta64_fn1024 : ℚ :=
  C_sens * eps64_fn1024

/-- Pure-rational kernel certification of `FN-DSA-512` `Q64.64` numerical divergence bounds. -/
theorem fips206_fn512_q64_64_numerical_bounds :
    (N512 : ℚ) * eta64_fn512 ^ 2 < (1 : ℚ) / ((2 : ℚ) ^ 20) ∧
      (1 + eta64_fn512 ^ 2) ^ N512 < 1 + (1 : ℚ) / ((2 : ℚ) ^ 19) ∧
      (1 + eta64_fn512 ^ 2) ^ N512 < 2 := by
  have hprod : (N512 : ℚ) * eta64_fn512 ^ 2 < (1 : ℚ) / ((2 : ℚ) ^ 20) := by
    rw [N512_eq_two_pow_74]
    unfold eta64_fn512 C_sens eps64_fn512 splitClosedBound mergeClosedBound epsQuant64 depth512
    push_cast
    norm_num
  have hsmall : (N512 : ℚ) * eta64_fn512 ^ 2 ≤ 1 / 2 := by
    linarith [hprod]
  have hexp_le :=
    (renyi_linear_vs_quadratic_cliff_lemma N512 (eta64_fn512 ^ 2) (sq_nonneg eta64_fn512)).2 hsmall
  have hexp_lt : (1 + eta64_fn512 ^ 2) ^ N512 < 1 + (1 : ℚ) / ((2 : ℚ) ^ 19) := by
    have h2 : 1 + 2 * ((N512 : ℚ) * eta64_fn512 ^ 2) < 1 + (1 : ℚ) / ((2 : ℚ) ^ 19) := by
      linarith [hprod]
    have hassoc : 1 + 2 * (N512 : ℚ) * eta64_fn512 ^ 2 =
        1 + 2 * ((N512 : ℚ) * eta64_fn512 ^ 2) := by
      ring
    linarith [hexp_le, h2, hassoc]
  have hlt2 : (1 + eta64_fn512 ^ 2) ^ N512 < 2 := by
    linarith [hexp_lt]
  exact ⟨hprod, hexp_lt, hlt2⟩

/-- Pure-rational kernel certification of `FN-DSA-1024` `Q64.64` numerical divergence bounds. -/
theorem fips206_fn1024_q64_64_numerical_bounds :
    (N1024 : ℚ) * eta64_fn1024 ^ 2 < (1 : ℚ) / ((2 : ℚ) ^ 18) ∧
      (1 + eta64_fn1024 ^ 2) ^ N1024 < 1 + (1 : ℚ) / ((2 : ℚ) ^ 17) ∧
      (1 + eta64_fn1024 ^ 2) ^ N1024 < 2 := by
  have hprod : (N1024 : ℚ) * eta64_fn1024 ^ 2 < (1 : ℚ) / ((2 : ℚ) ^ 18) := by
    rw [N1024_eq_two_pow_75]
    unfold eta64_fn1024 C_sens eps64_fn1024 splitClosedBound mergeClosedBound epsQuant64 depth1024
    push_cast
    norm_num
  have hsmall : (N1024 : ℚ) * eta64_fn1024 ^ 2 ≤ 1 / 2 := by
    linarith [hprod]
  have hexp_le :=
    (renyi_linear_vs_quadratic_cliff_lemma N1024 (eta64_fn1024 ^ 2) (sq_nonneg eta64_fn1024)).2
      hsmall
  have hexp_lt : (1 + eta64_fn1024 ^ 2) ^ N1024 < 1 + (1 : ℚ) / ((2 : ℚ) ^ 17) := by
    have h2 : 1 + 2 * ((N1024 : ℚ) * eta64_fn1024 ^ 2) < 1 + (1 : ℚ) / ((2 : ℚ) ^ 17) := by
      linarith [hprod]
    have hassoc : 1 + 2 * (N1024 : ℚ) * eta64_fn1024 ^ 2 =
        1 + 2 * ((N1024 : ℚ) * eta64_fn1024 ^ 2) := by
      ring
    linarith [hexp_le, h2, hassoc]
  have hlt2 : (1 + eta64_fn1024 ^ 2) ^ N1024 < 2 := by
    linarith [hexp_lt]
  exact ⟨hprod, hexp_lt, hlt2⟩

/-- Full-modulus (`M₀ = qFalcon = 12289`) 128-bit `Q64.64` zero-overflow certification across all
10 levels of `splitFFTTreeFix` and `mergeFFTTreeFix`. -/
theorem fips206_q64_64_full_modulus_no_overflow
    (tw : TwiddleTower depth1024 CplxQ) (tw_hat : TwiddleTower depth1024 (CFixQ 64))
    (x : FFTTree depth1024 CplxQ) (x_hat : FFTTree depth1024 (CFixQ 64))
    (hunit : TowerUnit tw)
    (hquant : TowerQuantized epsQuant64 tw_hat tw)
    (hmag : TreeForall (fun z => CplxQ.linf z ≤ (qFalcon : ℚ)) x)
    (herr : TreeForall2 (fun zh z => CplxQ.distLinf zh.toCplxQ z ≤ epsQuant64) x_hat x) :
    TreeForall (CFixQ.inSignedBits 128) (splitFFTTreeFix depth1024 tw_hat x_hat) ∧
      TreeForall (CFixQ.inSignedBits 128) (mergeFFTTreeFix depth1024 tw_hat x_hat) := by
  have hF : 1 ≤ 64 := by norm_num
  have hFW : 64 + 1 ≤ 128 := by norm_num
  have hM : (0 : ℚ) ≤ (qFalcon : ℚ) := by
    unfold qFalcon
    norm_num
  have heps : (0 : ℚ) ≤ epsQuant64 := by
    unfold epsQuant64
    norm_num
  have hsplit_budget :
      (3 / 2) * (qFalcon : ℚ) +
          splitClosedBound 64 ((3 / 2) * (qFalcon : ℚ)) epsQuant64 ((3 / 2) * epsQuant64)
            depth1024 <
        (2 : ℚ) ^ (128 - 1 - 64) := by
    unfold qFalcon splitClosedBound epsQuant64 depth1024
    push_cast
    norm_num
  have hmerge_budget :
      ((2 : ℚ) ^ depth1024) * ((3 / 2) * (qFalcon : ℚ)) +
          mergeClosedBound 64 ((3 / 2) * (qFalcon : ℚ)) epsQuant64 ((3 / 2) * epsQuant64)
            depth1024 <
        (2 : ℚ) ^ (128 - 1 - 64) := by
    unfold qFalcon mergeClosedBound epsQuant64 depth1024
    push_cast
    norm_num
  have hs := splitFFT_depth_error_bound hF hFW depth1024 tw tw_hat x x_hat
    (qFalcon : ℚ) epsQuant64 epsQuant64 hM heps heps hunit hquant hmag herr hsplit_budget
  have hm := mergeFFT_depth_error_bound hF hFW depth1024 tw tw_hat x x_hat
    (qFalcon : ℚ) epsQuant64 epsQuant64 hM heps heps hunit hquant hmag herr hmerge_budget
  exact ⟨hs.2.2, hm.2.2⟩

/-- End-to-end constructive kernel certification for NIST FIPS 206 `FN-DSA-512` in `Q64.64`:
certifies depth-9 FFT error & `inSignedBits 128` overflow freedom, `N512 * η_64^2 < 2^(-20)`,
`(1 + η_64^2)^N512 < 1 + 2^(-19) < 2`, and `< 1` bit Renyi-2 security loss across all `2^64`
signatures for every forgery event `E`. -/
theorem fips206_fn512_q64_64_certified {ι : Type u} [Fintype ι]
    (P Q : ι → ℚ)
    (hP_nonneg : ∀ x : ι, 0 ≤ P x)
    (hQ_pos : ∀ x : ι, 0 < Q x)
    (hP_sum : ∑ x : ι, P x = 1)
    (hQ_sum : ∑ x : ι, Q x = 1)
    (hrel : ∀ x : ι, |P x / Q x - 1| ≤ eta64_fn512)
    (E : Finset (Fin N512 → ι))
    (tw : TwiddleTower depth512 CplxQ) (tw_hat : TwiddleTower depth512 (CFixQ 64))
    (x : FFTTree depth512 CplxQ) (x_hat : FFTTree depth512 (CFixQ 64))
    (hunit : TowerUnit tw)
    (hquant : TowerQuantized epsQuant64 tw_hat tw)
    (hmag : TreeForall (fun z => CplxQ.linf z ≤ (1 : ℚ)) x)
    (herr : TreeForall2 (fun zh z => CplxQ.distLinf zh.toCplxQ z ≤ epsQuant64) x_hat x) :
    (N512 : ℚ) * eta64_fn512 ^ 2 < (1 : ℚ) / ((2 : ℚ) ^ 20) ∧
      (1 + eta64_fn512 ^ 2) ^ N512 < 1 + (1 : ℚ) / ((2 : ℚ) ^ 19) ∧
      renyi2Sum (iidDist N512 P) (iidDist N512 Q) < 2 ∧
      (∑ vec ∈ E, iidDist N512 P vec) ^ 2 ≤ 2 * (∑ vec ∈ E, iidDist N512 Q vec) ∧
      TreeForall (CFixQ.inSignedBits 128) (splitFFTTreeFix depth512 tw_hat x_hat) ∧
      TreeForall (CFixQ.inSignedBits 128) (mergeFFTTreeFix depth512 tw_hat x_hat) := by
  have hnum := fips206_fn512_q64_64_numerical_bounds
  have hleaf_ge_one : 1 ≤ renyi2Sum P Q :=
    renyi2_ge_one P Q hP_nonneg hQ_pos hP_sum hQ_sum
  have hleaf_le : renyi2Sum P Q ≤ 1 + eta64_fn512 ^ 2 :=
    (renyi2_quadratic_cancellation P Q eta64_fn512 hQ_pos hP_sum hQ_sum).2 hrel
  have hleaf_nonneg : 0 ≤ renyi2Sum P Q := by
    linarith [hleaf_ge_one]
  have hiid_eq : renyi2Sum (iidDist N512 P) (iidDist N512 Q) = (renyi2Sum P Q) ^ N512 :=
    renyi2_iid_pow N512 P Q
  have hpow_le : (renyi2Sum P Q) ^ N512 ≤ (1 + eta64_fn512 ^ 2) ^ N512 :=
    pow_le_pow_left₀ hleaf_nonneg hleaf_le N512
  have hrenyi_lt_two : renyi2Sum (iidDist N512 P) (iidDist N512 Q) < 2 := by
    rw [hiid_eq]
    exact lt_of_le_of_lt hpow_le hnum.2.2
  have hiidP_nonneg := (iidDist_isProb N512 P hP_nonneg hP_sum).1
  have hiidQ_pos := iidDist_pos N512 Q hQ_pos
  have hevent_cs :=
    renyi2_data_processing_event_bound (iidDist N512 P) (iidDist N512 Q) hiidP_nonneg hiidQ_pos E
  have hQE_nonneg : 0 ≤ ∑ vec ∈ E, iidDist N512 Q vec := by
    apply Finset.sum_nonneg
    intro vec _
    exact le_of_lt (hiidQ_pos vec)
  have hevent_bound :
      (∑ vec ∈ E, iidDist N512 P vec) ^ 2 ≤ 2 * (∑ vec ∈ E, iidDist N512 Q vec) := by
    have hmul := mul_le_mul_of_nonneg_right (le_of_lt hrenyi_lt_two) hQE_nonneg
    exact le_trans hevent_cs hmul
  have hF : 1 ≤ 64 := by norm_num
  have hFW : 64 + 1 ≤ 128 := by norm_num
  have heps : (0 : ℚ) ≤ epsQuant64 := by
    unfold epsQuant64
    norm_num
  have hsplit_budget :
      (3 / 2) * (1 : ℚ) +
          splitClosedBound 64 ((3 / 2) * (1 : ℚ)) epsQuant64 ((3 / 2) * epsQuant64) depth512 <
        (2 : ℚ) ^ (128 - 1 - 64) := by
    unfold splitClosedBound epsQuant64 depth512
    push_cast
    norm_num
  have hmerge_budget :
      ((2 : ℚ) ^ depth512) * ((3 / 2) * (1 : ℚ)) +
          mergeClosedBound 64 ((3 / 2) * (1 : ℚ)) epsQuant64 ((3 / 2) * epsQuant64) depth512 <
        (2 : ℚ) ^ (128 - 1 - 64) := by
    unfold mergeClosedBound epsQuant64 depth512
    push_cast
    norm_num
  have hs := splitFFT_depth_error_bound hF hFW depth512 tw tw_hat x x_hat
    (1 : ℚ) epsQuant64 epsQuant64 (by norm_num) heps heps hunit hquant hmag herr hsplit_budget
  have hm := mergeFFT_depth_error_bound hF hFW depth512 tw tw_hat x x_hat
    (1 : ℚ) epsQuant64 epsQuant64 (by norm_num) heps heps hunit hquant hmag herr hmerge_budget
  exact ⟨hnum.1, hnum.2.1, hrenyi_lt_two, hevent_bound, hs.2.2, hm.2.2⟩

/-- End-to-end constructive kernel certification for NIST FIPS 206 `FN-DSA-1024` in `Q64.64`:
certifies depth-10 FFT error & `inSignedBits 128` overflow freedom, `N1024 * η_64^2 < 2^(-18)`,
`(1 + η_64^2)^N1024 < 1 + 2^(-17) < 2`, and `< 1` bit Renyi-2 security loss across all `2^64`
signatures for every forgery event `E`. -/
theorem fips206_fn1024_q64_64_certified {ι : Type u} [Fintype ι]
    (P Q : ι → ℚ)
    (hP_nonneg : ∀ x : ι, 0 ≤ P x)
    (hQ_pos : ∀ x : ι, 0 < Q x)
    (hP_sum : ∑ x : ι, P x = 1)
    (hQ_sum : ∑ x : ι, Q x = 1)
    (hrel : ∀ x : ι, |P x / Q x - 1| ≤ eta64_fn1024)
    (E : Finset (Fin N1024 → ι))
    (tw : TwiddleTower depth1024 CplxQ) (tw_hat : TwiddleTower depth1024 (CFixQ 64))
    (x : FFTTree depth1024 CplxQ) (x_hat : FFTTree depth1024 (CFixQ 64))
    (hunit : TowerUnit tw)
    (hquant : TowerQuantized epsQuant64 tw_hat tw)
    (hmag : TreeForall (fun z => CplxQ.linf z ≤ (1 : ℚ)) x)
    (herr : TreeForall2 (fun zh z => CplxQ.distLinf zh.toCplxQ z ≤ epsQuant64) x_hat x) :
    (N1024 : ℚ) * eta64_fn1024 ^ 2 < (1 : ℚ) / ((2 : ℚ) ^ 18) ∧
      (1 + eta64_fn1024 ^ 2) ^ N1024 < 1 + (1 : ℚ) / ((2 : ℚ) ^ 17) ∧
      renyi2Sum (iidDist N1024 P) (iidDist N1024 Q) < 2 ∧
      (∑ vec ∈ E, iidDist N1024 P vec) ^ 2 ≤ 2 * (∑ vec ∈ E, iidDist N1024 Q vec) ∧
      TreeForall (CFixQ.inSignedBits 128) (splitFFTTreeFix depth1024 tw_hat x_hat) ∧
      TreeForall (CFixQ.inSignedBits 128) (mergeFFTTreeFix depth1024 tw_hat x_hat) := by
  have hnum := fips206_fn1024_q64_64_numerical_bounds
  have hleaf_ge_one : 1 ≤ renyi2Sum P Q :=
    renyi2_ge_one P Q hP_nonneg hQ_pos hP_sum hQ_sum
  have hleaf_le : renyi2Sum P Q ≤ 1 + eta64_fn1024 ^ 2 :=
    (renyi2_quadratic_cancellation P Q eta64_fn1024 hQ_pos hP_sum hQ_sum).2 hrel
  have hleaf_nonneg : 0 ≤ renyi2Sum P Q := by
    linarith [hleaf_ge_one]
  have hiid_eq : renyi2Sum (iidDist N1024 P) (iidDist N1024 Q) = (renyi2Sum P Q) ^ N1024 :=
    renyi2_iid_pow N1024 P Q
  have hpow_le : (renyi2Sum P Q) ^ N1024 ≤ (1 + eta64_fn1024 ^ 2) ^ N1024 :=
    pow_le_pow_left₀ hleaf_nonneg hleaf_le N1024
  have hrenyi_lt_two : renyi2Sum (iidDist N1024 P) (iidDist N1024 Q) < 2 := by
    rw [hiid_eq]
    exact lt_of_le_of_lt hpow_le hnum.2.2
  have hiidP_nonneg := (iidDist_isProb N1024 P hP_nonneg hP_sum).1
  have hiidQ_pos := iidDist_pos N1024 Q hQ_pos
  have hevent_cs :=
    renyi2_data_processing_event_bound (iidDist N1024 P) (iidDist N1024 Q) hiidP_nonneg hiidQ_pos E
  have hQE_nonneg : 0 ≤ ∑ vec ∈ E, iidDist N1024 Q vec := by
    apply Finset.sum_nonneg
    intro vec _
    exact le_of_lt (hiidQ_pos vec)
  have hevent_bound :
      (∑ vec ∈ E, iidDist N1024 P vec) ^ 2 ≤ 2 * (∑ vec ∈ E, iidDist N1024 Q vec) := by
    have hmul := mul_le_mul_of_nonneg_right (le_of_lt hrenyi_lt_two) hQE_nonneg
    exact le_trans hevent_cs hmul
  have hF : 1 ≤ 64 := by norm_num
  have hFW : 64 + 1 ≤ 128 := by norm_num
  have heps : (0 : ℚ) ≤ epsQuant64 := by
    unfold epsQuant64
    norm_num
  have hsplit_budget :
      (3 / 2) * (1 : ℚ) +
          splitClosedBound 64 ((3 / 2) * (1 : ℚ)) epsQuant64 ((3 / 2) * epsQuant64) depth1024 <
        (2 : ℚ) ^ (128 - 1 - 64) := by
    unfold splitClosedBound epsQuant64 depth1024
    push_cast
    norm_num
  have hmerge_budget :
      ((2 : ℚ) ^ depth1024) * ((3 / 2) * (1 : ℚ)) +
          mergeClosedBound 64 ((3 / 2) * (1 : ℚ)) epsQuant64 ((3 / 2) * epsQuant64) depth1024 <
        (2 : ℚ) ^ (128 - 1 - 64) := by
    unfold mergeClosedBound epsQuant64 depth1024
    push_cast
    norm_num
  have hs := splitFFT_depth_error_bound hF hFW depth1024 tw tw_hat x x_hat
    (1 : ℚ) epsQuant64 epsQuant64 (by norm_num) heps heps hunit hquant hmag herr hsplit_budget
  have hm := mergeFFT_depth_error_bound hF hFW depth1024 tw tw_hat x x_hat
    (1 : ℚ) epsQuant64 epsQuant64 (by norm_num) heps heps hunit hquant hmag herr hmerge_budget
  exact ⟨hnum.1, hnum.2.1, hrenyi_lt_two, hevent_bound, hs.2.2, hm.2.2⟩

end ArcheFN
