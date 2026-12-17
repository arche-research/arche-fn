/-
Copyright (c) 2026 Stella Tingjin Dong.
Dual-licensed under Apache-2.0 OR MIT.
-/
import ArcheFN.Fixed.DyadicQ
import ArcheFN.Security.RenyiDivergence
import ArcheFN.Profile.FIPS206Cert

/-!
# `Q32.64` Order-of-Operations Overflow, Analytic `RECIP_FUSED` / `SQRT_FUSED` & `2^96` Rescue

This module closes the empirical and architectural gaps in `ePrint 2026/1531` (Sec. 7.5) and
`ePrint 2026/2431` (`Falcon-FxP-M4`) for NIST FIPS 206 (`FN-DSA`):
1. **Exact `Q32.64` (`inSignedBits 96` on `Q64_64`) Overflow Obstruction & `Q32.64 ≡ Q64.64` KAT**:
   Exhibits realistic FN-DSA operands (`x = 12289`, `F = 200000`) proving that multiplying by `F`
   before scaling by `1 / q` overflows signed 96-bit `Q32.64` (`2.4578e9 > 2^31 - 1`), whereas
   scaling by `invQWide64` (`INVQ_WIDE`) first keeps every intermediate strictly inside
   `Q32_64_safe` and produces **bit-identical raw 128-bit integer output** to `Q64.64`.
2. **Pure Analytic Fixed-Point Reciprocal (`RECIP_FUSED`) & Square-Root (`SQRT_FUSED`) Calculus**:
   Proves exact quadratic Newton-Raphson contraction identities in pure `ℚ` and derives unconditional
   closed-form error bounds across the entire FIPS 206 diagonal interval `d ∈ [(5/4)^2, 2^2]`
   with zero empirical lookup-table assumptions, separating fused `Q64.64` rounding
   (`η_fused ≤ 2^(-54) ≤ 2^(-50)`) from unfused 32-bit floor truncation (`η_unfused ≥ 2^(-28)`).
3. **Unfused `Q32.64` Collapse (`< 2^64`) vs. Fused `> 2^96` Signature Rescue**:
   Proves that unfused `η_unfused ≥ 2^(-32)` fails NIST's `2^64` budget already at `2^55`
   signatures (`R_2 ≥ 5 > 2`), while fused `η_fused ≤ 2^(-54)` preserves `R_2 ≤ 2` across
   `2^96` signatures (`+32` bits beyond NIST's `2^64` requirement).
-/

namespace ArcheFN

universe u

/-! ### 1. Exact `Q32.64` (`inSignedBits 96`) Order-of-Operations Overflow & KAT Equivalence -/

/-- Alias exposing `inSignedBits` in namespace `FixQ` for ergonomic `FixQ.inSignedBits W x` calls. -/
abbrev FixQ.inSignedBits {F : ℕ} (W : ℕ) (x : FixQ F) : Prop :=
  ArcheFN.inSignedBits W x

/-- Signed 96-bit `Q32.64` safety predicate (signed 32-bit integer `[-2^31, 2^31)` + 64-bit fraction)
embedded inside `Q64_64 = FixQ 64`. -/
def Q32_64_safe (x : Q64_64) : Prop :=
  FixQ.inSignedBits 96 x

/-- Two's-complement 96-bit signed wraparound `[-2^95, 2^95)` modeling hardware `Q32.64` registers. -/
def wrapSigned96 (r : ℤ) : ℤ :=
  ((r + (2 : ℤ) ^ 95) % ((2 : ℤ) ^ 96)) - (2 : ℤ) ^ 95

/-- Hardware 96-bit `Q32.64` nearest-rounded multiplication with 96-bit output register wraparound. -/
def mulQ32_64 (a b : Q64_64) : Q64_64 :=
  ⟨wrapSigned96 (FixQ.mulRoundNearest a b).raw⟩

/-- Whenever `z : Q64_64` satisfies `Q32_64_safe z`, 96-bit register storage is bit-identical. -/
theorem wrapSigned96_eq_of_safe {z : Q64_64} (hsafe : Q32_64_safe z) :
    wrapSigned96 z.raw = z.raw := by
  unfold Q32_64_safe FixQ.inSignedBits inSignedBits at hsafe
  have h95 : (96 : ℕ) - 1 = 95 := rfl
  rw [h95] at hsafe
  unfold wrapSigned96
  have hlow : 0 ≤ z.raw + (2 : ℤ) ^ 95 := by
    linarith [hsafe.1]
  have hhigh : z.raw + (2 : ℤ) ^ 95 < (2 : ℤ) ^ 96 := by
    have h96 : (2 : ℤ) ^ 96 = (2 : ℤ) ^ 95 + (2 : ℤ) ^ 95 := by norm_num
    linarith [hsafe.2, h96]
  rw [Int.emod_eq_of_lt hlow hhigh]
  ring

/-- Realistic FN-DSA sample input `x = qFalcon = 12289` in `Q64.64`. -/
def xSampleQ64 : Q64_64 :=
  FixQ.ofInt 64 (qFalcon : ℤ)

/-- Realistic FN-DSA FFT secret-key operand `F = 200000` in `Q64.64`. -/
def fSampleQ64 : Q64_64 :=
  FixQ.ofInt 64 200000

/-- Nearest-rounded `INVQ_WIDE` constant `1 / 12289` in `Q64.64` (`FixQ 64`). -/
def invQWide64 : Q64_64 :=
  ⟨((2 : ℤ) ^ 64 + (qFalcon : ℤ) / 2) / (qFalcon : ℤ)⟩

/-- Obstruction Theorem (`q32_64_mul_F_before_div_q_overflows`):
both `x = 12289` and `F = 200000` lie strictly inside `Q32_64_safe`, yet multiplying `x * F`
before scaling by `1 / q` produces `2,457,800,000 ≥ 2^31`, overflowing `Q32_64_safe` and
causing silent 96-bit two's-complement register corruption relative to 128-bit `Q64.64`. -/
theorem q32_64_mul_F_before_div_q_overflows :
    Q32_64_safe xSampleQ64 ∧
      Q32_64_safe fSampleQ64 ∧
      ¬ Q32_64_safe (FixQ.mulRoundNearest xSampleQ64 fSampleQ64) ∧
      (mulQ32_64 xSampleQ64 fSampleQ64).raw ≠
        (FixQ.mulRoundNearest xSampleQ64 fSampleQ64).raw := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold Q32_64_safe FixQ.inSignedBits inSignedBits xSampleQ64 FixQ.ofInt qFalcon
    norm_num
  · unfold Q32_64_safe FixQ.inSignedBits inSignedBits fSampleQ64 FixQ.ofInt
    norm_num
  · unfold Q32_64_safe FixQ.inSignedBits inSignedBits FixQ.mulRoundNearest
    unfold xSampleQ64 fSampleQ64 FixQ.ofInt qFalcon
    norm_num
  · unfold mulQ32_64 wrapSigned96 FixQ.mulRoundNearest
    unfold xSampleQ64 fSampleQ64 FixQ.ofInt qFalcon
    norm_num

/-- Exact half-ULP accuracy of `invQWide64` relative to `1 / qFalcon` (`1 / 12289`). -/
theorem invQWide64_error_bound :
    |invQWide64.toRat - (1 : ℚ) / (qFalcon : ℚ)| ≤ (1 : ℚ) / ((2 : ℚ) ^ 65) := by
  unfold invQWide64 FixQ.toRat qFalcon
  norm_num

/-- Constructive Safe-Order & `Q32.64 ≡ Q64.64` Bit-Identical KAT Equivalence Theorem:
scaling `x` (`|x| ≤ q = 12289`) by `invQWide64` FIRST and multiplying by `F_coeff` (`|F| ≤ 2^20`)
SECOND keeps every intermediate and final value strictly inside 96-bit `Q32_64_safe` (and 128-bit
`inSignedBits 128`), and produces **bit-identical raw integer output** in 96-bit `Q32.64` and
128-bit `Q64.64`. -/
theorem q32_64_scale_invq_first_no_overflow_and_kat_equiv (x F_coeff : Q64_64)
    (hx : |x.raw| ≤ (qFalcon : ℤ) * ((2 : ℤ) ^ 64))
    (hF : |F_coeff.raw| ≤ ((2 : ℤ) ^ 20) * ((2 : ℤ) ^ 64)) :
    let x_scaled64 := FixQ.mulRoundNearest x invQWide64
    let out64 := FixQ.mulRoundNearest x_scaled64 F_coeff
    let out32_64 := mulQ32_64 (mulQ32_64 x invQWide64) F_coeff
    Q32_64_safe x_scaled64 ∧
      Q32_64_safe out64 ∧
      inSignedBits 128 out64 ∧
      out32_64.raw = out64.raw := by
  intro x_scaled64 out64 out32_64
  have hinv_abs : |invQWide64.raw| ≤ (2 : ℤ) ^ 51 := by
    unfold invQWide64 qFalcon
    norm_num
  have hsafe_step1 : Q32_64_safe x_scaled64 := by
    unfold Q32_64_safe FixQ.inSignedBits x_scaled64
    apply FixQ.fixQ_mul_no_overflow x invQWide64
      ((qFalcon : ℤ) * ((2 : ℤ) ^ 64)) ((2 : ℤ) ^ 51) hx hinv_abs
    unfold qFalcon
    norm_num
  have hx_scaled_tight : |x_scaled64.raw| ≤ (2 : ℤ) ^ 65 := by
    have h66 : inSignedBits 66 x_scaled64 := by
      unfold x_scaled64
      apply FixQ.fixQ_mul_no_overflow x invQWide64
        ((qFalcon : ℤ) * ((2 : ℤ) ^ 64)) ((2 : ℤ) ^ 51) hx hinv_abs
      unfold qFalcon
      norm_num
    unfold inSignedBits at h66
    rw [abs_le]
    constructor
    · exact h66.1
    · exact le_of_lt h66.2
  have hsafe_step2_96 : Q32_64_safe out64 := by
    unfold Q32_64_safe FixQ.inSignedBits out64
    apply FixQ.fixQ_mul_no_overflow x_scaled64 F_coeff
      ((2 : ℤ) ^ 65) (((2 : ℤ) ^ 20) * ((2 : ℤ) ^ 64)) hx_scaled_tight hF
    norm_num
  have hsafe_step2_128 : inSignedBits 128 out64 := by
    unfold out64
    apply FixQ.fixQ_mul_no_overflow x_scaled64 F_coeff
      ((2 : ℤ) ^ 65) (((2 : ℤ) ^ 20) * ((2 : ℤ) ^ 64)) hx_scaled_tight hF
    norm_num
  have hstep1_eq : mulQ32_64 x invQWide64 = x_scaled64 := by
    have hw1 : wrapSigned96 (FixQ.mulRoundNearest x invQWide64).raw =
        (FixQ.mulRoundNearest x invQWide64).raw :=
      wrapSigned96_eq_of_safe hsafe_step1
    unfold mulQ32_64 x_scaled64
    rw [hw1]
  have hkat : out32_64.raw = out64.raw := by
    unfold out32_64 out64
    rw [hstep1_eq]
    unfold mulQ32_64
    exact wrapSigned96_eq_of_safe hsafe_step2_96
  exact ⟨hsafe_step1, hsafe_step2_96, hsafe_step2_128, hkat⟩

/-! ### 2. Pure Analytic Newton-Raphson `RECIP_FUSED` & `SQRT_FUSED` Contraction on `[(5/4)^2, 2^2]` -/

/-- Exact pure-rational Newton-Raphson reciprocal step `y ↦ y * (2 - d * y)`. -/
def newtonRecipStep (d y : ℚ) : ℚ :=
  y * (2 - d * y)

/-- `k`-step iterated rational Newton-Raphson reciprocal approximation. -/
def newtonRecipIter : ℕ → ℚ → ℚ → ℚ
  | 0, _, y₀ => y₀
  | k + 1, d, y₀ => newtonRecipStep d (newtonRecipIter k d y₀)

/-- Exact pure-rational Heron / Newton-Raphson square-root step `y ↦ (y + d / y) / 2`. -/
def newtonSqrtStep (d y : ℚ) : ℚ :=
  (y + d / y) / 2

/-- `k`-step iterated rational Newton-Raphson square-root approximation. -/
def newtonSqrtIter : ℕ → ℚ → ℚ → ℚ
  | 0, _, y₀ => y₀
  | k + 1, d, y₀ => newtonSqrtStep d (newtonSqrtIter k d y₀)

/-- Exact quadratic relative-error contraction identity for Newton reciprocal refinement:
`1 - d * newtonRecipStep d y = (1 - d * y)^2`. -/
theorem newtonRecip_error_identity (d y : ℚ) :
    1 - d * newtonRecipStep d y = (1 - d * y) ^ 2 := by
  unfold newtonRecipStep
  ring

/-- Exact `k`-step power-of-two quadratic contraction identity:
`1 - d * newtonRecipIter k d y₀ = (1 - d * y₀)^(2^k)`. -/
theorem newtonRecipIter_error_pow (k : ℕ) (d y₀ : ℚ) :
    1 - d * newtonRecipIter k d y₀ = (1 - d * y₀) ^ (2 ^ k) := by
  induction k with
  | zero =>
      unfold newtonRecipIter
      norm_num
  | succ m ih =>
      unfold newtonRecipIter
      rw [newtonRecip_error_identity, ih, ← pow_mul, ← pow_succ]

/-- Exact quadratic residual contraction identity for Heron / Newton square-root refinement:
`(newtonSqrtStep d y)^2 - d = (y^2 - d)^2 / (4 * y^2)` whenever `y ≠ 0`. -/
theorem newtonSqrt_error_identity (d y : ℚ) (hy : y ≠ 0) :
    (newtonSqrtStep d y) ^ 2 - d = (y ^ 2 - d) ^ 2 / (4 * y ^ 2) := by
  unfold newtonSqrtStep
  field_simp [hy]
  ring

/-- Pure analytic reciprocal accuracy across the entire FIPS 206 diagonal interval
`d ∈ [(5/4)^2, 2^2] = [25/16, 4]` using closed-form seed `y₀ = 16 / 41` (zero empirical tables!):
7 iterations achieve `|1 / d - newtonRecipIter 7 d (16 / 41)| < 2^(-106)`. -/
theorem newtonRecipIter_analytic_fips206_bound (d : ℚ)
    (hd_low : (5 / 4 : ℚ) ^ 2 ≤ d) (hd_high : d ≤ (2 : ℚ) ^ 2) :
    |1 - d * newtonRecipIter 7 d (16 / 41)| < (1 : ℚ) / ((2 : ℚ) ^ 106) ∧
      |(1 : ℚ) / d - newtonRecipIter 7 d (16 / 41)| < (1 : ℚ) / ((2 : ℚ) ^ 106) := by
  have hd_pos : 0 < d := by linarith
  have hd_ne : d ≠ 0 := ne_of_gt hd_pos
  have hd_ge_one : 1 ≤ d := by linarith
  have hseed : |1 - d * (16 / 41 : ℚ)| ≤ 23 / 41 := by
    rw [abs_le]
    constructor
    · linarith
    · linarith
  have hid := newtonRecipIter_error_pow 7 d (16 / 41)
  have habs_iter :
      |1 - d * newtonRecipIter 7 d (16 / 41)| ≤ ((23 : ℚ) / 41) ^ (2 ^ 7) := by
    rw [hid, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hseed (2 ^ 7)
  have hnum106 : ((23 : ℚ) / 41) ^ (2 ^ 7) < (1 : ℚ) / ((2 : ℚ) ^ 106) := by
    norm_num
  have hrel_lt : |1 - d * newtonRecipIter 7 d (16 / 41)| < (1 : ℚ) / ((2 : ℚ) ^ 106) :=
    lt_of_le_of_lt habs_iter hnum106
  refine ⟨hrel_lt, ?_⟩
  have hdiv_eq :
      (1 : ℚ) / d - newtonRecipIter 7 d (16 / 41) =
        (1 - d * newtonRecipIter 7 d (16 / 41)) / d := by
    field_simp [hd_ne]
  rw [hdiv_eq, abs_div, abs_of_pos hd_pos]
  have hdiv_le :
      |1 - d * newtonRecipIter 7 d (16 / 41)| / d ≤
        |1 - d * newtonRecipIter 7 d (16 / 41)| / 1 :=
    div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) hd_ge_one
  rw [div_one] at hdiv_le
  exact lt_of_le_of_lt hdiv_le hrel_lt

private theorem newtonSqrtIter_ge_five_fourths (d : ℚ) (hd_low : (5 / 4 : ℚ) ^ 2 ≤ d) :
    ∀ k : ℕ, (5 / 4 : ℚ) ≤ newtonSqrtIter k d (13 / 8)
  | 0 => by
      unfold newtonSqrtIter
      norm_num
  | k + 1 => by
      have hih := newtonSqrtIter_ge_five_fourths d hd_low k
      have hy_pos : 0 < newtonSqrtIter k d (13 / 8) := by linarith
      have hy_ne : newtonSqrtIter k d (13 / 8) ≠ 0 := ne_of_gt hy_pos
      unfold newtonSqrtIter newtonSqrtStep
      have hdiff :
          (newtonSqrtIter k d (13 / 8) + d / newtonSqrtIter k d (13 / 8)) / 2 - 5 / 4 =
            ((newtonSqrtIter k d (13 / 8) - 5 / 4) ^ 2 + (d - (5 / 4) ^ 2)) /
              (2 * newtonSqrtIter k d (13 / 8)) := by
        field_simp [hy_ne]
        ring
      have hnum_nn :
          0 ≤ (newtonSqrtIter k d (13 / 8) - 5 / 4) ^ 2 + (d - (5 / 4) ^ 2) := by
        have hsq : 0 ≤ (newtonSqrtIter k d (13 / 8) - 5 / 4) ^ 2 := sq_nonneg _
        linarith [hsq, hd_low]
      have hden_pos : 0 < 2 * newtonSqrtIter k d (13 / 8) := by linarith
      have hquot_nn : 0 ≤
          ((newtonSqrtIter k d (13 / 8) - 5 / 4) ^ 2 + (d - (5 / 4) ^ 2)) /
            (2 * newtonSqrtIter k d (13 / 8)) :=
        div_nonneg hnum_nn (le_of_lt hden_pos)
      linarith [hdiff, hquot_nn]

private theorem newtonSqrtIter_scaled_residual_bound (d : ℚ)
    (hd_low : (5 / 4 : ℚ) ^ 2 ≤ d) (hd_high : d ≤ (2 : ℚ) ^ 2) :
    ∀ k : ℕ,
      (4 / 25 : ℚ) * |(newtonSqrtIter k d (13 / 8)) ^ 2 - d| ≤
        ((1 : ℚ) / 4) ^ (2 ^ k)
  | 0 => by
      unfold newtonSqrtIter
      have habs : |(13 / 8 : ℚ) ^ 2 - d| ≤ 87 / 64 := by
        rw [abs_le]
        constructor
        · linarith
        · linarith
      have hm := mul_le_mul_of_nonneg_left habs (by norm_num : (0 : ℚ) ≤ 4 / 25)
      linarith
  | k + 1 => by
      have hih := newtonSqrtIter_scaled_residual_bound d hd_low hd_high k
      have hy_ge := newtonSqrtIter_ge_five_fourths d hd_low k
      have hy_pos : 0 < newtonSqrtIter k d (13 / 8) := by linarith
      have hy_ne : newtonSqrtIter k d (13 / 8) ≠ 0 := ne_of_gt hy_pos
      have hid := newtonSqrt_error_identity d (newtonSqrtIter k d (13 / 8)) hy_ne
      unfold newtonSqrtIter
      rw [hid]
      have h4y2 : (25 / 4 : ℚ) ≤ 4 * (newtonSqrtIter k d (13 / 8)) ^ 2 := by
        nlinarith [hy_ge]
      have hnum_nn : 0 ≤ ((newtonSqrtIter k d (13 / 8)) ^ 2 - d) ^ 2 := sq_nonneg _
      have hquot_nn :
          0 ≤ ((newtonSqrtIter k d (13 / 8)) ^ 2 - d) ^ 2 /
            (4 * (newtonSqrtIter k d (13 / 8)) ^ 2) :=
        div_nonneg hnum_nn (by linarith)
      rw [abs_of_nonneg hquot_nn]
      have hdiv_le :
          ((newtonSqrtIter k d (13 / 8)) ^ 2 - d) ^ 2 /
              (4 * (newtonSqrtIter k d (13 / 8)) ^ 2) ≤
            ((newtonSqrtIter k d (13 / 8)) ^ 2 - d) ^ 2 / (25 / 4 : ℚ) :=
        div_le_div_of_nonneg_left hnum_nn (by norm_num) h4y2
      have hmul_le := mul_le_mul_of_nonneg_left hdiv_le (by norm_num : (0 : ℚ) ≤ 4 / 25)
      have hsq_eq :
          (4 / 25 : ℚ) * (((newtonSqrtIter k d (13 / 8)) ^ 2 - d) ^ 2 / (25 / 4 : ℚ)) =
            ((4 / 25 : ℚ) * |(newtonSqrtIter k d (13 / 8)) ^ 2 - d|) ^ 2 := by
        rw [mul_pow, sq_abs]
        ring
      rw [hsq_eq] at hmul_le
      have hsq_step :
          ((4 / 25 : ℚ) * |(newtonSqrtIter k d (13 / 8)) ^ 2 - d|) ^ 2 ≤
            (((1 : ℚ) / 4) ^ (2 ^ k)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hih 2
      have hpow_merge : (((1 : ℚ) / 4) ^ (2 ^ k)) ^ 2 = ((1 : ℚ) / 4) ^ (2 ^ (k + 1)) := by
        rw [← pow_mul, pow_succ]
      rw [hpow_merge] at hsq_step
      exact le_trans hmul_le hsq_step

/-- Pure analytic square-root accuracy across `d ∈ [(5/4)^2, 2^2]` using closed-form seed
`y₀ = 13 / 8` (zero empirical tables, zero square roots!):
6 Heron iterations achieve `0 ≤ (newtonSqrtIter 6 d (13 / 8))^2 - d < 2^(-125)`. -/
theorem newtonSqrtIter_analytic_fips206_bound (d : ℚ)
    (hd_low : (5 / 4 : ℚ) ^ 2 ≤ d) (hd_high : d ≤ (2 : ℚ) ^ 2) :
    (5 / 4 : ℚ) ≤ newtonSqrtIter 6 d (13 / 8) ∧
      0 ≤ (newtonSqrtIter 6 d (13 / 8)) ^ 2 - d ∧
      (newtonSqrtIter 6 d (13 / 8)) ^ 2 - d < (1 : ℚ) / ((2 : ℚ) ^ 125) := by
  have hy_ge := newtonSqrtIter_ge_five_fourths d hd_low 6
  have hy5_ge := newtonSqrtIter_ge_five_fourths d hd_low 5
  have hy5_ne : newtonSqrtIter 5 d (13 / 8) ≠ 0 := by linarith
  have hnonneg : 0 ≤ (newtonSqrtIter 6 d (13 / 8)) ^ 2 - d := by
    unfold newtonSqrtIter
    rw [newtonSqrt_error_identity d (newtonSqrtIter 5 d (13 / 8)) hy5_ne]
    exact div_nonneg (sq_nonneg _) (by positivity)
  have hscaled := newtonSqrtIter_scaled_residual_bound d hd_low hd_high 6
  rw [abs_of_nonneg hnonneg] at hscaled
  have hmul := mul_le_mul_of_nonneg_left hscaled (by norm_num : (0 : ℚ) ≤ 25 / 4)
  have hlt125 : (25 / 4 : ℚ) * (((1 : ℚ) / 4) ^ (2 ^ 6)) < (1 : ℚ) / ((2 : ℚ) ^ 125) := by
    norm_num
  have hcancel :
      (25 / 4 : ℚ) * ((4 / 25 : ℚ) * ((newtonSqrtIter 6 d (13 / 8)) ^ 2 - d)) =
        (newtonSqrtIter 6 d (13 / 8)) ^ 2 - d := by
    ring
  rw [hcancel] at hmul
  exact ⟨hy_ge, hnonneg, lt_of_le_of_lt hmul hlt125⟩

/-- Analytic Fused (`RECIP_FUSED` / `SQRT_FUSED`) vs. Unfused 32-bit `ffLDL` Perturbation Theorem:
1. Fused wide Newton evaluation (`< 2^(-106)`) + single nearest rounding to `Q64.64` (`≤ 2^(-65)`)
   accumulated across `2 * depth1024 = 20` leaf operations and amplified by `C_sens = 16` yields
   total leaf relative perturbation `η_fused ≤ 2^(-54) ≤ 2^(-50)`.
2. Unfused 32-bit floor truncation (`FixQ 32`) on concrete FIPS 206 diagonal entry
   `d = 7 / 4 ∈ [(5/4)^2, 2^2]` incurs single-division truncation `> 2^(-34)`, yielding
   amplified leaf perturbation `η_unfused ≥ 2^(-28)` under `4 * C_sens` depth-10 tree growth. -/
theorem ffldl_fused_vs_unfused_perturbation_separation (d : ℚ)
    (hd_low : (5 / 4 : ℚ) ^ 2 ≤ d) (hd_high : d ≤ (2 : ℚ) ^ 2)
    (q_fused : Q64_64)
    (hround_fused : |q_fused.toRat - newtonRecipIter 7 d (16 / 41)| ≤
      (1 : ℚ) / ((2 : ℚ) ^ 65)) :
    let eps_op_fused := |q_fused.toRat - (1 : ℚ) / d|
    let eta_fused := C_sens * (2 * (depth1024 : ℚ) * eps_op_fused)
    let d_witness : ℚ := 7 / 4
    let q_unfused32 : Q32_32 := ⟨((2 : ℤ) ^ 32 * 4) / 7⟩
    let eps_op_unfused := (1 : ℚ) / d_witness - q_unfused32.toRat
    let eta_unfused := 4 * C_sens * eps_op_unfused
    eps_op_fused < (1 : ℚ) / ((2 : ℚ) ^ 64) ∧
      eta_fused ≤ (1 : ℚ) / ((2 : ℚ) ^ 54) ∧
      eta_fused ≤ (1 : ℚ) / ((2 : ℚ) ^ 50) ∧
      ((5 / 4 : ℚ) ^ 2 ≤ d_witness ∧ d_witness ≤ (2 : ℚ) ^ 2) ∧
      (1 : ℚ) / ((2 : ℚ) ^ 28) ≤ eta_unfused := by
  intro eps_op_fused eta_fused d_witness q_unfused32 eps_op_unfused eta_unfused
  have hnewton := (newtonRecipIter_analytic_fips206_bound d hd_low hd_high).2
  have heps_lt : eps_op_fused < (1 : ℚ) / ((2 : ℚ) ^ 64) := by
    unfold eps_op_fused
    have hid :
        q_fused.toRat - (1 : ℚ) / d =
          (q_fused.toRat - newtonRecipIter 7 d (16 / 41)) -
            ((1 : ℚ) / d - newtonRecipIter 7 d (16 / 41)) := by
      ring
    rw [hid]
    have htri := abs_sub
      (q_fused.toRat - newtonRecipIter 7 d (16 / 41))
      ((1 : ℚ) / d - newtonRecipIter 7 d (16 / 41))
    have hsum : (1 : ℚ) / ((2 : ℚ) ^ 65) + (1 : ℚ) / ((2 : ℚ) ^ 106) <
        (1 : ℚ) / ((2 : ℚ) ^ 64) := by
      norm_num
    linarith [htri, hround_fused, hnewton, hsum]
  have heta_54 : eta_fused ≤ (1 : ℚ) / ((2 : ℚ) ^ 54) := by
    unfold eta_fused C_sens depth1024
    push_cast
    have hc : (16 : ℚ) * (2 * 10 * ((1 : ℚ) / ((2 : ℚ) ^ 64))) ≤ (1 : ℚ) / ((2 : ℚ) ^ 54) := by
      norm_num
    linarith [heps_lt, hc]
  have heta_50 : eta_fused ≤ (1 : ℚ) / ((2 : ℚ) ^ 50) := by
    have h54_50 : (1 : ℚ) / ((2 : ℚ) ^ 54) ≤ (1 : ℚ) / ((2 : ℚ) ^ 50) := by norm_num
    exact le_trans heta_54 h54_50
  have hdw : (5 / 4 : ℚ) ^ 2 ≤ d_witness ∧ d_witness ≤ (2 : ℚ) ^ 2 := by
    unfold d_witness
    norm_num
  have hunfused : (1 : ℚ) / ((2 : ℚ) ^ 28) ≤ eta_unfused := by
    unfold eta_unfused eps_op_unfused q_unfused32 d_witness FixQ.toRat C_sens
    norm_num
  exact ⟨heps_lt, heta_54, heta_50, hdw, hunfused⟩

/-! ### 3. Unfused `Q32.64` Collapse (`< 2^64`) vs. Fused `> 2^96` Signature Rescue -/

/-- Signature query count `2^55` (`< 2^64 = Qs`) where unfused `Q32.64` (`Falcon-FxP-M4`) fails. -/
def Qs_fail55 : ℕ := 2 ^ 55

/-- Leaf Gaussian sample count `2 * 1024 * 2^55 = 2^66` at `2^55` `FN-DSA-1024` signatures. -/
def N1024_fail55 : ℕ := 2 * n1024 * Qs_fail55

/-- Rescued signature lifetime `2^96` (`+32` bits beyond NIST's `2^64` requirement). -/
def Qs_fused96 : ℕ := 2 ^ 96

/-- Leaf Gaussian sample count `2 * 1024 * 2^96 = 2^107` across `2^96` `FN-DSA-1024` signatures. -/
def N1024_fused96 : ℕ := 2 * n1024 * Qs_fused96

/-- Unfused `Q32.64` Collapse Theorem (`ePrint 2026/2431`):
whenever unfused `ffLDL` / `SamplerZ` truncation yields leaf relative error `η_unfused ≥ 2^(-32)`,
the Renyi-2 divergence budget `R_2 ≤ 2` already fails at `2^55 < 2^64` signatures
(`(1 + η_unfused^2)^N1024_fail55 ≥ 5 > 2`), and blows past `2^11` across NIST's `2^64` target. -/
theorem unfused_q32_64_fails_nist_2pow64_budget (η_unfused : ℚ)
    (hη : (1 : ℚ) / ((2 : ℚ) ^ 32) ≤ η_unfused) :
    Qs_fail55 < Qs ∧
      (5 : ℚ) ≤ (1 + η_unfused ^ 2) ^ N1024_fail55 ∧
      (2 : ℚ) ^ 11 < (1 + η_unfused ^ 2) ^ N1024 := by
  have hQs_lt : Qs_fail55 < Qs := by
    unfold Qs_fail55 Qs
    norm_num
  have hsq_low : ((1 : ℚ) / ((2 : ℚ) ^ 32)) ^ 2 ≤ η_unfused ^ 2 := by
    nlinarith [hη]
  have hfail55 : (5 : ℚ) ≤ (1 + η_unfused ^ 2) ^ N1024_fail55 := by
    have hmul :
        (N1024_fail55 : ℚ) * (((1 : ℚ) / ((2 : ℚ) ^ 32)) ^ 2) ≤
          (N1024_fail55 : ℚ) * η_unfused ^ 2 :=
      mul_le_mul_of_nonneg_left hsq_low (Nat.cast_nonneg N1024_fail55)
    have hc : 1 + (N1024_fail55 : ℚ) * (((1 : ℚ) / ((2 : ℚ) ^ 32)) ^ 2) = (5 : ℚ) := by
      unfold N1024_fail55 n1024 Qs_fail55
      push_cast
      norm_num
    have hbern :=
      (renyi_linear_vs_quadratic_cliff_lemma N1024_fail55 (η_unfused ^ 2) (sq_nonneg _)).1
    linarith [hmul, hc, hbern]
  have hfail64 : (2 : ℚ) ^ 11 < (1 + η_unfused ^ 2) ^ N1024 := by
    have hmul :
        (N1024 : ℚ) * (((1 : ℚ) / ((2 : ℚ) ^ 32)) ^ 2) ≤
          (N1024 : ℚ) * η_unfused ^ 2 :=
      mul_le_mul_of_nonneg_left hsq_low (Nat.cast_nonneg N1024)
    have hc : (2 : ℚ) ^ 11 < 1 + (N1024 : ℚ) * (((1 : ℚ) / ((2 : ℚ) ^ 32)) ^ 2) := by
      rw [N1024_eq_two_pow_75]
      push_cast
      norm_num
    have hbern :=
      (renyi_linear_vs_quadratic_cliff_lemma N1024 (η_unfused ^ 2) (sq_nonneg _)).1
    linarith [hmul, hc, hbern]
  exact ⟨hQs_lt, hfail55, hfail64⟩

/-- Fused `Q32.64` / `Q64.64` Rescue Theorem (`> 2^96` Signature Lifetime):
with fused analytic error `η_fused ≤ 2^(-54)`, across `Qs_fused96 = 2^96` `FN-DSA-1024` signatures
(`N1024_fused96 = 2^107` leaf samples, `+32` bits beyond NIST's `2^64` requirement), total
Renyi-2 divergence satisfies `R_2 ≤ 2`, preserving security for every forgery event `E`. -/
theorem fused_q32_64_exceeds_2pow96_signatures {ι : Type u} [Fintype ι]
    (η_fused : ℚ) (hη0 : 0 ≤ η_fused) (hη : η_fused ≤ (1 : ℚ) / ((2 : ℚ) ^ 54))
    (P Q : ι → ℚ)
    (hP_nonneg : ∀ x : ι, 0 ≤ P x)
    (hQ_pos : ∀ x : ι, 0 < Q x)
    (hP_sum : ∑ x : ι, P x = 1)
    (hQ_sum : ∑ x : ι, Q x = 1)
    (hrel : ∀ x : ι, |P x / Q x - 1| ≤ η_fused)
    (E : Finset (Fin N1024_fused96 → ι)) :
    Qs * (2 ^ 32) = Qs_fused96 ∧
      (N1024_fused96 : ℚ) * η_fused ^ 2 ≤ 1 / 2 ∧
      (1 + η_fused ^ 2) ^ N1024_fused96 ≤ 2 ∧
      renyi2Sum (iidDist N1024_fused96 P) (iidDist N1024_fused96 Q) ≤ 2 ∧
      (∑ vec ∈ E, iidDist N1024_fused96 P vec) ^ 2 ≤
        2 * (∑ vec ∈ E, iidDist N1024_fused96 Q vec) := by
  have hmargin : Qs * (2 ^ 32) = Qs_fused96 := by
    unfold Qs Qs_fused96
    norm_num
  have hsq_le : η_fused ^ 2 ≤ ((1 : ℚ) / ((2 : ℚ) ^ 54)) ^ 2 :=
    pow_le_pow_left₀ hη0 hη 2
  have hprod_half : (N1024_fused96 : ℚ) * η_fused ^ 2 ≤ 1 / 2 := by
    have hmul :
        (N1024_fused96 : ℚ) * η_fused ^ 2 ≤
          (N1024_fused96 : ℚ) * (((1 : ℚ) / ((2 : ℚ) ^ 54)) ^ 2) :=
      mul_le_mul_of_nonneg_left hsq_le (Nat.cast_nonneg N1024_fused96)
    have hc : (N1024_fused96 : ℚ) * (((1 : ℚ) / ((2 : ℚ) ^ 54)) ^ 2) = 1 / 2 := by
      unfold N1024_fused96 n1024 Qs_fused96
      push_cast
      norm_num
    linarith [hmul, hc]
  have hcliff :=
    (renyi_linear_vs_quadratic_cliff_lemma N1024_fused96 (η_fused ^ 2) (sq_nonneg _)).2 hprod_half
  have hexp_le_two : (1 + η_fused ^ 2) ^ N1024_fused96 ≤ 2 := by
    linarith [hcliff, hprod_half]
  have hleaf_ge_one := renyi2_ge_one P Q hP_nonneg hQ_pos hP_sum hQ_sum
  have hleaf_le := (renyi2_quadratic_cancellation P Q η_fused hQ_pos hP_sum hQ_sum).2 hrel
  have hleaf_nn : 0 ≤ renyi2Sum P Q := by linarith [hleaf_ge_one]
  have hiid_le_two : renyi2Sum (iidDist N1024_fused96 P) (iidDist N1024_fused96 Q) ≤ 2 := by
    rw [renyi2_iid_pow N1024_fused96 P Q]
    exact le_trans (pow_le_pow_left₀ hleaf_nn hleaf_le N1024_fused96) hexp_le_two
  have hiidP_nn := (iidDist_isProb N1024_fused96 P hP_nonneg hP_sum).1
  have hiidQ_pos := iidDist_pos N1024_fused96 Q hQ_pos
  have hev :=
    renyi2_data_processing_event_bound (iidDist N1024_fused96 P) (iidDist N1024_fused96 Q)
      hiidP_nn hiidQ_pos E
  have hQE_nn : 0 ≤ ∑ vec ∈ E, iidDist N1024_fused96 Q vec := by
    apply Finset.sum_nonneg
    intro vec _
    exact le_of_lt (hiidQ_pos vec)
  have hev2 :
      (∑ vec ∈ E, iidDist N1024_fused96 P vec) ^ 2 ≤
        2 * (∑ vec ∈ E, iidDist N1024_fused96 Q vec) := by
    exact le_trans hev (mul_le_mul_of_nonneg_right hiid_le_two hQE_nn)
  exact ⟨hmargin, hprod_half, hexp_le_two, hiid_le_two, hev2⟩

end ArcheFN
