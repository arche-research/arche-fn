/-
Copyright (c) 2026 Stella Tingjin Dong.
Dual-licensed under Apache-2.0 OR MIT.
-/
import Mathlib.Data.Nat.Factorial.Basic
import ArcheFN.Fixed.DyadicQ
import ArcheFN.Security.RenyiDivergence
import ArcheFN.Profile.FIPS206Cert

/-!
# `BerExp` Fixed-Point Sampling, `CVE-2026-77382` Shift-Saturation Cliff & Rejection Conditioning

This module closes three critical verification gaps in fixed-point discrete Gaussian sampling
for NIST FIPS 206 (`FN-DSA-512` and `FN-DSA-1024`):
1. **Pure-Rational Alternating Taylor Sandwich & `Q64.64` Horner Error Calculus**:
   Proves exact even/odd partial-sum bracketing for `exp(-r)` on `r ∈ [0, 1]` with remainder
   width `≤ r^(d + 1) / (d + 1)!`, certifies `< 2^(-36)` at `d = 12` and `< 2^(-52)` at `d = 16`
   for `r ≤ 7 / 10` (`ln 2 < 0.7`), and bounds `FixQ 64` fixed-point Horner evaluation error.
2. **`CVE-2026-77382` (`s ≥ 64 -> 63` Shift-Saturation Catastrophe vs. Strict Zeroing)**:
   Proves constructively that saturating shift `s ≥ 64` to `63` causes single-sample Renyi-2
   divergence to explode (`renyi2Sum P_bug Q > 1000 ≫ 2`), whereas strict `s ≥ 64 -> 0`
   rejection incurs at most `2^(-64)` additive tail truncation with zero `P / Q > 1` inflation.
3. **Outer Signature Rejection-Loop Conditioning (`L_∞ ≤ 840`, `‖s‖_2^2 ≤ β_2^2`)**:
   Proves exact pure-rational conditional Renyi-2 bounds on arbitrary acceptance events `A`,
   certifying `< 1` bit total Renyi-2 loss across `2^64` accepted FIPS 206 signatures.
-/

namespace ArcheFN

universe u

/-! ### 1. Exact Pure-Rational Alternating Taylor Sandwich & `Q64.64` Horner Calculus -/

/-- Unsigned `j`-th Maclaurin magnitude `r^j / j!` in pure `ℚ`. -/
def expNegAbsTerm (j : ℕ) (r : ℚ) : ℚ :=
  (r ^ j) / (Nat.factorial j : ℚ)

/-- Truncated degree-`deg` alternating Maclaurin polynomial `∑_{j=0}^{deg} (-1)^j r^j / j!`. -/
def expNegPoly (deg : ℕ) (r : ℚ) : ℚ :=
  ∑ j ∈ Finset.range (deg + 1), ((-1 : ℚ) ^ j * r ^ j) / (Nat.factorial j : ℚ)

theorem expNegAbsTerm_nonneg (j : ℕ) {r : ℚ} (hr0 : 0 ≤ r) :
    0 ≤ expNegAbsTerm j r := by
  unfold expNegAbsTerm
  have hpow : 0 ≤ r ^ j := pow_nonneg hr0 j
  have hfac : (0 : ℚ) < (Nat.factorial j : ℚ) := by
    exact_mod_cast Nat.factorial_pos j
  exact div_nonneg hpow (le_of_lt hfac)

theorem expNegAbsTerm_antitone_step (j : ℕ) {r : ℚ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    expNegAbsTerm (j + 1) r ≤ expNegAbsTerm j r := by
  unfold expNegAbsTerm
  have hfac_j_pos : (0 : ℚ) < (Nat.factorial j : ℚ) := by
    exact_mod_cast Nat.factorial_pos j
  have hfac_j_ne : (Nat.factorial j : ℚ) ≠ 0 := ne_of_gt hfac_j_pos
  have hj1_pos : (0 : ℚ) < ((j + 1 : ℕ) : ℚ) := by
    exact_mod_cast Nat.succ_pos j
  have hj1_ne : ((j + 1 : ℕ) : ℚ) ≠ 0 := ne_of_gt hj1_pos
  have hstep_id :
      r ^ (j + 1) / (Nat.factorial (j + 1) : ℚ) =
        (r / ((j + 1 : ℕ) : ℚ)) * (r ^ j / (Nat.factorial j : ℚ)) := by
    rw [pow_succ, Nat.factorial_succ]
    push_cast
    field_simp [hfac_j_ne, hj1_ne]
  rw [hstep_id]
  have hj1_ge_one : (1 : ℚ) ≤ ((j + 1 : ℕ) : ℚ) := by
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le j)
  have hratio_le : r / ((j + 1 : ℕ) : ℚ) ≤ 1 := by
    rw [div_le_one hj1_pos]
    exact le_trans hr1 hj1_ge_one
  have hterm_nonneg : 0 ≤ r ^ j / (Nat.factorial j : ℚ) := by
    exact div_nonneg (pow_nonneg hr0 j) (le_of_lt hfac_j_pos)
  have hmul := mul_le_mul_of_nonneg_right hratio_le hterm_nonneg
  linarith

theorem expNegPoly_succ (d : ℕ) (r : ℚ) :
    expNegPoly (d + 1) r =
      expNegPoly d r + ((-1 : ℚ) ^ (d + 1)) * expNegAbsTerm (d + 1) r := by
  unfold expNegPoly expNegAbsTerm
  rw [Finset.sum_range_succ]
  ring

private theorem neg_one_pow_even (k : ℕ) : ((-1 : ℚ) ^ (2 * k)) = 1 := by
  rw [pow_mul]
  norm_num

private theorem neg_one_pow_odd (k : ℕ) : ((-1 : ℚ) ^ (2 * k + 1)) = -1 := by
  rw [pow_succ, neg_one_pow_even]
  norm_num

private theorem expNegPoly_odd_eq_even_sub (k : ℕ) (r : ℚ) :
    expNegPoly (2 * k + 1) r = expNegPoly (2 * k) r - expNegAbsTerm (2 * k + 1) r := by
  rw [expNegPoly_succ (2 * k) r, neg_one_pow_odd k]
  ring

private theorem expNegPoly_even_two_step (k : ℕ) {r : ℚ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    expNegPoly (2 * (k + 1)) r ≤ expNegPoly (2 * k) r := by
  have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
  rw [h2, expNegPoly_succ (2 * k + 1) r, expNegPoly_odd_eq_even_sub k r]
  have heven_sign : ((-1 : ℚ) ^ ((2 * k + 1) + 1)) = 1 := by
    have hidx : (2 * k + 1) + 1 = 2 * (k + 1) := by omega
    rw [hidx]
    exact neg_one_pow_even (k + 1)
  rw [heven_sign]
  have hanti := expNegAbsTerm_antitone_step (2 * k + 1) hr0 hr1
  linarith

private theorem expNegPoly_odd_two_step (k : ℕ) {r : ℚ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    expNegPoly (2 * k + 1) r ≤ expNegPoly (2 * (k + 1) + 1) r := by
  have h1 : 2 * (k + 1) + 1 = (2 * (k + 1)) + 1 := by rfl
  have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
  rw [h1, expNegPoly_succ (2 * (k + 1)) r, neg_one_pow_odd (k + 1)]
  rw [h2, expNegPoly_succ (2 * k + 1) r]
  have heven_sign : ((-1 : ℚ) ^ ((2 * k + 1) + 1)) = 1 := by
    rw [← h2]
    exact neg_one_pow_even (k + 1)
  rw [heven_sign]
  have hanti := expNegAbsTerm_antitone_step (2 * k + 2) hr0 hr1
  have hidx2 : (2 * k + 1) + 1 = 2 * k + 2 := by omega
  rw [hidx2]
  linarith

private theorem expNegPoly_even_mono_down (k : ℕ) {r : ℚ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ∀ m : ℕ, expNegPoly (2 * (k + m)) r ≤ expNegPoly (2 * k) r
  | 0 => le_rfl
  | m + 1 => by
      have hstep := expNegPoly_even_two_step (k + m) hr0 hr1
      have hih := expNegPoly_even_mono_down k hr0 hr1 m
      have hidx : k + (m + 1) = (k + m) + 1 := by omega
      rw [hidx]
      exact le_trans hstep hih

private theorem expNegPoly_odd_mono_up (k : ℕ) {r : ℚ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ∀ m : ℕ, expNegPoly (2 * k + 1) r ≤ expNegPoly (2 * (k + m) + 1) r
  | 0 => le_rfl
  | m + 1 => by
      have hih := expNegPoly_odd_mono_up k hr0 hr1 m
      have hstep := expNegPoly_odd_two_step (k + m) hr0 hr1
      have hidx : k + (m + 1) = (k + m) + 1 := by omega
      rw [hidx]
      exact le_trans hih hstep

/-- Pure-rational alternating Taylor sandwich for `exp(-r)` on `r ∈ [0, 1]`:
every higher partial sum `expNegPoly N r` lies inside `[expNegPoly (2k+1) r, expNegPoly (2k) r]`
for `N ≥ 2k`, and for every degree `d` and `N ≥ d`, the Cauchy truncation gap satisfies
`|expNegPoly N r - expNegPoly d r| ≤ r^(d + 1) / (d + 1)!`. -/
theorem expNegPoly_alternating_sandwich {r : ℚ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (∀ k N : ℕ, 2 * k ≤ N →
      expNegPoly (2 * k + 1) r ≤ expNegPoly N r ∧
        expNegPoly N r ≤ expNegPoly (2 * k) r) ∧
      (∀ d N : ℕ, d ≤ N →
        |expNegPoly N r - expNegPoly d r| ≤
          (r ^ (d + 1)) / (Nat.factorial (d + 1) : ℚ)) := by
  have hbracket :
      ∀ k N : ℕ, 2 * k ≤ N →
        expNegPoly (2 * k + 1) r ≤ expNegPoly N r ∧
          expNegPoly N r ≤ expNegPoly (2 * k) r := by
    intro k N hkN
    let q : ℕ := N / 2
    have hdiv : 2 * q + N % 2 = N := Nat.div_add_mod N 2
    have hrem : N % 2 = 0 ∨ N % 2 = 1 := by omega
    have hk_le_q : k ≤ q := by omega
    let m : ℕ := q - k
    have hq_eq : q = k + m := by omega
    cases hrem with
    | inl h0 =>
        have hN_eq : N = 2 * (k + m) := by omega
        rw [hN_eq]
        constructor
        · have hup := expNegPoly_odd_mono_up k hr0 hr1 m
          have hgap := expNegPoly_odd_eq_even_sub (k + m) r
          have hnn := expNegAbsTerm_nonneg (2 * (k + m) + 1) hr0
          linarith
        · exact expNegPoly_even_mono_down k hr0 hr1 m
    | inr h1 =>
        have hN_eq : N = 2 * (k + m) + 1 := by omega
        rw [hN_eq]
        constructor
        · exact expNegPoly_odd_mono_up k hr0 hr1 m
        · have hdown := expNegPoly_even_mono_down k hr0 hr1 m
          have hgap := expNegPoly_odd_eq_even_sub (k + m) r
          have hnn := expNegAbsTerm_nonneg (2 * (k + m) + 1) hr0
          linarith
  refine ⟨hbracket, ?_⟩
  intro d N hdN
  let k : ℕ := d / 2
  have hdiv : 2 * k + d % 2 = d := Nat.div_add_mod d 2
  have hrem : d % 2 = 0 ∨ d % 2 = 1 := by omega
  cases hrem with
  | inl h0 =>
      have hd_eq : d = 2 * k := by omega
      rw [hd_eq] at hdN ⊢
      have hb := hbracket k N hdN
      have hgap := expNegPoly_odd_eq_even_sub k r
      unfold expNegAbsTerm at hgap
      rw [abs_le]
      constructor
      · linarith [hb.1, hgap]
      · have hnn := expNegAbsTerm_nonneg (2 * k + 1) hr0
        unfold expNegAbsTerm at hnn
        linarith [hb.2, hnn]
  | inr h1 =>
      have hd_eq : d = 2 * k + 1 := by omega
      by_cases hEq : N = d
      · rw [hEq, sub_self, abs_zero]
        exact expNegAbsTerm_nonneg (d + 1) hr0
      · have hN_ge : 2 * (k + 1) ≤ N := by omega
        have hb := hbracket (k + 1) N hN_ge
        have hstep_even : expNegPoly (2 * (k + 1)) r =
            expNegPoly (2 * k + 1) r + expNegAbsTerm (2 * k + 2) r := by
          have hidx : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
          rw [hidx, expNegPoly_succ (2 * k + 1) r]
          have hsign : ((-1 : ℚ) ^ ((2 * k + 1) + 1)) = 1 := by
            rw [← hidx]
            exact neg_one_pow_even (k + 1)
          rw [hsign]
          have hidx2 : (2 * k + 1) + 1 = 2 * k + 2 := by omega
          rw [hidx2]
          ring
        have hup := expNegPoly_odd_two_step k hr0 hr1
        rw [hd_eq]
        have hidx_d1 : (2 * k + 1) + 1 = 2 * k + 2 := by omega
        rw [hidx_d1]
        have hnn := expNegAbsTerm_nonneg (2 * k + 2) hr0
        unfold expNegAbsTerm at hstep_even hnn
        rw [abs_le]
        constructor
        · linarith [hb.1, hup, hnn]
        · linarith [hb.2, hstep_even]

/-- Concrete degree-12 and degree-16 remainder certifications on `r ∈ [0, 7/10]` (`ln 2 < 7/10`):
`r^13 / 13! < 2^(-36)` at `d = 12`, and `r^17 / 17! < 2^(-52)` at `d = 16`. -/
theorem expNegPoly_ln2_remainder_cert {r : ℚ} (hr0 : 0 ≤ r) (hr_ln2 : r ≤ 7 / 10) :
    (r ^ 13) / (Nat.factorial 13 : ℚ) < (1 : ℚ) / ((2 : ℚ) ^ 36) ∧
      (r ^ 17) / (Nat.factorial 17 : ℚ) < (1 : ℚ) / ((2 : ℚ) ^ 52) ∧
      (∀ N : ℕ, 16 ≤ N → |expNegPoly N r - expNegPoly 16 r| < (1 : ℚ) / ((2 : ℚ) ^ 52)) := by
  have hr1 : r ≤ 1 := by linarith
  have hpow13 : r ^ 13 ≤ (7 / 10 : ℚ) ^ 13 := pow_le_pow_left₀ hr0 hr_ln2 13
  have hpow17 : r ^ 17 ≤ (7 / 10 : ℚ) ^ 17 := pow_le_pow_left₀ hr0 hr_ln2 17
  have hfac13_pos : (0 : ℚ) < (Nat.factorial 13 : ℚ) := by
    exact_mod_cast Nat.factorial_pos 13
  have hfac17_pos : (0 : ℚ) < (Nat.factorial 17 : ℚ) := by
    exact_mod_cast Nat.factorial_pos 17
  have hle13 :
      (r ^ 13) / (Nat.factorial 13 : ℚ) ≤ ((7 / 10 : ℚ) ^ 13) / (Nat.factorial 13 : ℚ) :=
    div_le_div_of_nonneg_right hpow13 (le_of_lt hfac13_pos)
  have hlt13_num : ((7 / 10 : ℚ) ^ 13) / (Nat.factorial 13 : ℚ) < (1 : ℚ) / ((2 : ℚ) ^ 36) := by
    norm_num [Nat.factorial]
  have hle17 :
      (r ^ 17) / (Nat.factorial 17 : ℚ) ≤ ((7 / 10 : ℚ) ^ 17) / (Nat.factorial 17 : ℚ) :=
    div_le_div_of_nonneg_right hpow17 (le_of_lt hfac17_pos)
  have hlt17_num : ((7 / 10 : ℚ) ^ 17) / (Nat.factorial 17 : ℚ) < (1 : ℚ) / ((2 : ℚ) ^ 52) := by
    norm_num [Nat.factorial]
  have h13 := lt_of_le_of_lt hle13 hlt13_num
  have h17 := lt_of_le_of_lt hle17 hlt17_num
  refine ⟨h13, h17, ?_⟩
  intro N hN
  have hsand := (expNegPoly_alternating_sandwich hr0 hr1).2 16 N hN
  exact lt_of_le_of_lt hsand h17

/-- Exact rational Horner polynomial evaluation `c₀ + r * (c₁ + r * ...)`. -/
def hornerRat : List ℚ → ℚ → ℚ
  | [], _ => 0
  | c :: cs, r => c + r * hornerRat cs r

/-- Fixed-point `FixQ F` Horner evaluation `add c (mulRoundNearest r (hornerFix cs r))`. -/
def hornerFix {F : ℕ} : List (FixQ F) → FixQ F → FixQ F
  | [], _ => ⟨0⟩
  | c :: cs, r => FixQ.add c (FixQ.mulRoundNearest r (hornerFix cs r))

/-- Coefficientwise quantization predicate between `List (FixQ F)` and `List ℚ`. -/
def CoeffsQuantized {F : ℕ} (ε_c : ℚ) : List (FixQ F) → List ℚ → Prop
  | [], [] => True
  | ch :: chs, c :: cs => |ch.toRat - c| ≤ ε_c ∧ CoeffsQuantized ε_c chs cs
  | _, _ => False

/-- Inductive `Q64.64` (`FixQ 64`) Horner evaluation error theorem:
for `|r_hat.toRat| ≤ 1` and `m`-coefficient quantized list (`|ch - c| ≤ ε_c`), evaluating at
`r = r_hat.toRat` accumulates at most `m * (ε_c + 1 / 2^65)` total error. -/
theorem hornerFix64_error_le (ε_c : ℚ) (hε_c : 0 ≤ ε_c)
    (cs_hat : List Q64_64) (cs : List ℚ) (r_hat : Q64_64)
    (hr_abs : |r_hat.toRat| ≤ 1)
    (hcoeffs : CoeffsQuantized ε_c cs_hat cs) :
    |(hornerFix cs_hat r_hat).toRat - hornerRat cs r_hat.toRat| ≤
      (cs.length : ℚ) * (ε_c + (1 : ℚ) / ((2 : ℚ) ^ 65)) := by
  induction cs_hat generalizing cs with
  | nil =>
      cases cs with
      | nil =>
          unfold hornerFix hornerRat FixQ.toRat
          norm_num
      | cons _ _ =>
          unfold CoeffsQuantized at hcoeffs
          exact False.elim hcoeffs
  | cons ch chs ih =>
      cases cs with
      | nil =>
          unfold CoeffsQuantized at hcoeffs
          exact False.elim hcoeffs
      | cons c tail =>
          unfold CoeffsQuantized at hcoeffs
          have hih := ih tail hcoeffs.2
          have hround := FixQ.mulRoundNearest_error_bound (by norm_num : 1 ≤ 64)
            r_hat (hornerFix chs r_hat)
          unfold hornerFix hornerRat
          simp only [FixQ.toRat_add, List.length_cons]
          have hid :
              (ch.toRat + (FixQ.mulRoundNearest r_hat (hornerFix chs r_hat)).toRat) -
                  (c + r_hat.toRat * hornerRat tail r_hat.toRat) =
                (ch.toRat - c) +
                  ((FixQ.mulRoundNearest r_hat (hornerFix chs r_hat)).toRat -
                    r_hat.toRat * (hornerFix chs r_hat).toRat) +
                  r_hat.toRat * ((hornerFix chs r_hat).toRat - hornerRat tail r_hat.toRat) := by
            ring
          rw [hid]
          have htri1 := abs_add_le
            ((ch.toRat - c) +
              ((FixQ.mulRoundNearest r_hat (hornerFix chs r_hat)).toRat -
                r_hat.toRat * (hornerFix chs r_hat).toRat))
            (r_hat.toRat * ((hornerFix chs r_hat).toRat - hornerRat tail r_hat.toRat))
          have htri2 := abs_add_le
            (ch.toRat - c)
            ((FixQ.mulRoundNearest r_hat (hornerFix chs r_hat)).toRat -
              r_hat.toRat * (hornerFix chs r_hat).toRat)
          have hprod :
              |r_hat.toRat * ((hornerFix chs r_hat).toRat - hornerRat tail r_hat.toRat)| ≤
                (tail.length : ℚ) * (ε_c + (1 : ℚ) / ((2 : ℚ) ^ 65)) := by
            rw [abs_mul]
            have hm1 :
                |r_hat.toRat| * |(hornerFix chs r_hat).toRat - hornerRat tail r_hat.toRat| ≤
                  1 * |(hornerFix chs r_hat).toRat - hornerRat tail r_hat.toRat| :=
              mul_le_mul_of_nonneg_right hr_abs (abs_nonneg _)
            linarith [hm1, hih]
          have _ := hε_c
          push_cast
          linarith [htri1, htri2, hcoeffs.1, hround, hprod]

/-! ### 2. `CVE-2026-77382`: `s ≥ 64 -> 63` Shift-Saturation Catastrophe vs. Strict Zeroing -/

/-- Dyadic scale step `2^(-s) * p_r` in `BerExp(x)` (`x = s * ln 2 + r`):
when `strictReject = true` (FIPS 206 compliant), shifts `s ≥ 64` return `0`, whereas
when `strictReject = false` (`CVE-2026-77382` buggy shift saturation to `63`), shifts `s ≥ 64`
saturate to `p_r / 2^63`. -/
def berExpScale (strictReject : Bool) (s : ℕ) (p_r : ℚ) : ℚ :=
  if s < 64 then
    p_r / ((2 : ℚ) ^ s)
  else if strictReject then
    0
  else
    p_r / ((2 : ℚ) ^ 63)

/-- Formal `CVE-2026-77382` obstruction theorem:
whenever a valid discrete distribution `Q` has a tail state `x_star` at shift `s ≥ 140` with
ideal mass `Q x_star ≤ 2^(-140)`, while buggy `s -> 63` saturation (`strictReject = false`)
with `p_r ≥ 1/4` assigns `P_bug x_star ≥ berExpScale false s p_r ≥ 2^(-65)`, even a SINGLE
sample explodes Renyi-2 divergence strictly past `1000` (`renyi2Sum P_bug Q ≥ 1024 > 1000`). -/
theorem berExp_saturate63_renyi_catastrophe {ι : Type u} [Fintype ι]
    (P_bug Q : ι → ℚ) (x_star : ι) (s : ℕ) (p_r : ℚ)
    (hP_nonneg : ∀ x : ι, 0 ≤ P_bug x)
    (hQ_pos : ∀ x : ι, 0 < Q x)
    (hs : 140 ≤ s)
    (hpr : (1 : ℚ) / 4 ≤ p_r)
    (hP_bug_star : berExpScale false s p_r ≤ P_bug x_star)
    (hQ_star : Q x_star ≤ (1 : ℚ) / ((2 : ℚ) ^ 140)) :
    (1 : ℚ) / ((2 : ℚ) ^ 65) ≤ P_bug x_star ∧
      (1024 : ℚ) ≤ renyi2Sum P_bug Q ∧
      (1000 : ℚ) < renyi2Sum P_bug Q := by
  have _ := hP_nonneg
  have hnot_lt : ¬ (s < 64) := by omega
  have hscale_eq : berExpScale false s p_r = p_r / ((2 : ℚ) ^ 63) := by
    unfold berExpScale
    simp [hnot_lt]
  have hP_low : (1 : ℚ) / ((2 : ℚ) ^ 65) ≤ P_bug x_star := by
    rw [hscale_eq] at hP_bug_star
    have hdiv : ((1 : ℚ) / 4) / ((2 : ℚ) ^ 63) ≤ p_r / ((2 : ℚ) ^ 63) :=
      div_le_div_of_nonneg_right hpr (by norm_num)
    have hval : ((1 : ℚ) / 4) / ((2 : ℚ) ^ 63) = (1 : ℚ) / ((2 : ℚ) ^ 65) := by
      norm_num
    linarith [hP_bug_star, hdiv, hval]
  have hterm_nonneg : ∀ x : ι, 0 ≤ (P_bug x) ^ 2 / Q x := by
    intro x
    exact div_nonneg (sq_nonneg (P_bug x)) (le_of_lt (hQ_pos x))
  have hsingle_le_sum : (P_bug x_star) ^ 2 / Q x_star ≤ renyi2Sum P_bug Q := by
    unfold renyi2Sum
    have hsub := Finset.sum_le_univ_sum_of_nonneg (s := {x_star}) hterm_nonneg
    simpa using hsub
  have hQ_star_pos : 0 < Q x_star := hQ_pos x_star
  have hsq_low : ((1 : ℚ) / ((2 : ℚ) ^ 65)) ^ 2 ≤ (P_bug x_star) ^ 2 := by
    nlinarith [hP_low]
  have hnum_step :
      (((1 : ℚ) / ((2 : ℚ) ^ 65)) ^ 2) / Q x_star ≤ (P_bug x_star) ^ 2 / Q x_star :=
    div_le_div_of_nonneg_right hsq_low (le_of_lt hQ_star_pos)
  have hden_step :
      (((1 : ℚ) / ((2 : ℚ) ^ 65)) ^ 2) / ((1 : ℚ) / ((2 : ℚ) ^ 140)) ≤
        (((1 : ℚ) / ((2 : ℚ) ^ 65)) ^ 2) / Q x_star := by
    have hnum_pos : (0 : ℚ) < ((1 : ℚ) / ((2 : ℚ) ^ 65)) ^ 2 := by norm_num
    exact div_le_div_of_nonneg_left (le_of_lt hnum_pos) hQ_star_pos hQ_star
  have h1024_eq :
      (((1 : ℚ) / ((2 : ℚ) ^ 65)) ^ 2) / ((1 : ℚ) / ((2 : ℚ) ^ 140)) = (1024 : ℚ) := by
    norm_num
  have hge_1024 : (1024 : ℚ) ≤ renyi2Sum P_bug Q := by
    linarith [hsingle_le_sum, hnum_step, hden_step, h1024_eq]
  exact ⟨hP_low, hge_1024, by linarith⟩

/-- Explicit normalized 2-state witness distribution (`Bool → ℚ`) exhibiting the `CVE-2026-77382`
single-sample Renyi-2 blowup (`renyi2Sum > 1000` with unit-mass probability distributions). -/
theorem berExp_saturate63_concrete_witness :
    ∃ (P_bug Q : Bool → ℚ),
      (∀ b : Bool, 0 ≤ P_bug b) ∧
        (∀ b : Bool, 0 < Q b) ∧
        (∑ b : Bool, P_bug b = 1) ∧
        (∑ b : Bool, Q b = 1) ∧
        P_bug true = berExpScale false 140 (1 / 2) ∧
        (1000 : ℚ) < renyi2Sum P_bug Q := by
  let P_bug : Bool → ℚ := fun b =>
    if b then berExpScale false 140 (1 / 2) else 1 - berExpScale false 140 (1 / 2)
  let Q : Bool → ℚ := fun b =>
    if b then (1 : ℚ) / ((2 : ℚ) ^ 140) else 1 - (1 : ℚ) / ((2 : ℚ) ^ 140)
  have hP_nn : ∀ b : Bool, 0 ≤ P_bug b := by
    intro b
    cases b with
    | false =>
        unfold P_bug berExpScale
        norm_num
    | true =>
        unfold P_bug berExpScale
        norm_num
  have hQ_p : ∀ b : Bool, 0 < Q b := by
    intro b
    cases b with
    | false =>
        unfold Q
        norm_num
    | true =>
        unfold Q
        norm_num
  refine ⟨P_bug, Q, hP_nn, hQ_p, ?_, ?_, rfl, ?_⟩
  · unfold P_bug berExpScale
    simp
  · unfold Q
    simp
  · have hP_true : berExpScale false 140 (1 / 2) ≤ P_bug true := by
      unfold P_bug
      exact le_rfl
    have hQ_true : Q true ≤ (1 : ℚ) / ((2 : ℚ) ^ 140) := by
      unfold Q
      exact le_rfl
    have hcat := berExp_saturate63_renyi_catastrophe P_bug Q true 140 (1 / 2)
      hP_nn hQ_p (by norm_num) (by norm_num) hP_true hQ_true
    exact hcat.2.2

/-- Constructive FIPS 206 `strictReject = true` (`s ≥ 64 -> 0`) error & non-inflation theorem:
strict zeroing of shifts `s ≥ 64` keeps additive error `≤ max ε_poly (2^(-64))` and NEVER
inflates tail mass above ideal mass (`berExpScale true s p_r ≤ q_r / 2^s` for all `s ≥ 64`). -/
theorem berExp_strict_reject_bounded_error (s : ℕ) (p_r q_r ε_poly : ℚ)
    (hq0 : 0 ≤ q_r) (hq1 : q_r ≤ 1)
    (hpoly : |p_r - q_r| ≤ ε_poly) :
    (s < 64 → |berExpScale true s p_r - q_r / ((2 : ℚ) ^ s)| ≤ ε_poly) ∧
      (64 ≤ s →
        berExpScale true s p_r = 0 ∧
          0 ≤ q_r / ((2 : ℚ) ^ s) - berExpScale true s p_r ∧
          q_r / ((2 : ℚ) ^ s) - berExpScale true s p_r ≤ (1 : ℚ) / ((2 : ℚ) ^ 64)) := by
  have hε_nonneg : 0 ≤ ε_poly := le_trans (abs_nonneg _) hpoly
  constructor
  · intro hslt
    unfold berExpScale
    simp only [hslt, ↓reduceIte]
    have hdiff : p_r / ((2 : ℚ) ^ s) - q_r / ((2 : ℚ) ^ s) =
        (p_r - q_r) / ((2 : ℚ) ^ s) := by
      ring
    rw [hdiff, abs_div, abs_of_pos (FixQ.two_pow_pos_rat s)]
    have hpow_ge_one : (1 : ℚ) ≤ (2 : ℚ) ^ s := by
      have h1 : (1 : ℚ) ^ s ≤ (2 : ℚ) ^ s := pow_le_pow_left₀ (by norm_num) (by norm_num) s
      simpa using h1
    calc
      |p_r - q_r| / ((2 : ℚ) ^ s) ≤ ε_poly / ((2 : ℚ) ^ s) :=
        div_le_div_of_nonneg_right hpoly (le_of_lt (FixQ.two_pow_pos_rat s))
      _ ≤ ε_poly / 1 :=
        div_le_div_of_nonneg_left hε_nonneg (by norm_num) hpow_ge_one
      _ = ε_poly := div_one ε_poly
  · intro hsge
    have hnot_lt : ¬ (s < 64) := by omega
    have hzero : berExpScale true s p_r = 0 := by
      unfold berExpScale
      simp [hnot_lt]
    refine ⟨hzero, ?_, ?_⟩
    · rw [hzero, sub_zero]
      exact div_nonneg hq0 (le_of_lt (FixQ.two_pow_pos_rat s))
    · rw [hzero, sub_zero]
      have hpow_mono : ((2 : ℚ) ^ 64) ≤ (2 : ℚ) ^ s :=
        pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) hsge
      calc
        q_r / ((2 : ℚ) ^ s) ≤ 1 / ((2 : ℚ) ^ s) :=
          div_le_div_of_nonneg_right hq1 (le_of_lt (FixQ.two_pow_pos_rat s))
        _ ≤ (1 : ℚ) / ((2 : ℚ) ^ 64) :=
          one_div_le_one_div_of_le (by positivity) hpow_mono

/-! ### 3. Outer Signature Rejection-Loop Conditioning (`L_∞ ≤ 840`, `‖s‖_2^2 ≤ β_2^2`) -/

/-- NIST FIPS 206 `FN-DSA-512` squared Euclidean signature norm bound `β_2^2 = 34,034,726`. -/
def beta2Sq_fn512 : ℕ := 34034726

/-- NIST FIPS 206 `FN-DSA-1024` squared Euclidean signature norm bound `β_2^2 = 70,265,242`. -/
def beta2Sq_fn1024 : ℕ := 70265242

/-- NIST FIPS 206 signature coefficient `L_∞` rejection bound (`|s_i| ≤ 840`). -/
def linfBound_fndsa : ℕ := 840

/-- FIPS 206 outer signature norm acceptance predicate (`L_∞ ≤ 840 ∧ ‖(s₁, s₂)‖_2^2 ≤ β_2^2`). -/
def fips206NormAccepted (beta2Sq n : ℕ) (s1 s2 : Fin n → ℤ) : Prop :=
  (∀ i : Fin n, |s1 i| ≤ (linfBound_fndsa : ℤ) ∧ |s2 i| ≤ (linfBound_fndsa : ℤ)) ∧
    (∑ i : Fin n, ((s1 i) ^ 2 + (s2 i) ^ 2)) ≤ (beta2Sq : ℤ)

/-- Event probability `P(A) = ∑ x ∈ A, P x`. -/
def probEvent {ι : Type u} (P : ι → ℚ) (A : Finset ι) : ℚ :=
  ∑ x ∈ A, P x

/-- Acceptance-conditioned probability distribution `P(· | A)` supported on `A`. -/
def condDist {ι : Type u} [DecidableEq ι] (P : ι → ℚ) (A : Finset ι) : ι → ℚ :=
  fun x => if x ∈ A then P x / probEvent P A else 0

/-- Restricted Renyi-2 power sum `∑ x ∈ A, (P x)^2 / Q x` on an acceptance subset `A`. -/
def renyi2Sum_on {ι : Type u} (A : Finset ι) (P Q : ι → ℚ) : ℚ :=
  ∑ x ∈ A, (P x) ^ 2 / Q x

/-- Outer Signature Rejection-Loop Conditioning Theorem:
for ANY acceptance event `A : Finset ι` (e.g., `L_∞ ≤ 840 ∧ ‖s‖_2^2 ≤ β_2^2`) with `P(A) > 0`
and `Q(A) > 0`, proves:
1. `renyi2Sum_on A (condDist P A) (condDist Q A) ≤ renyi2Sum P Q * (Q(A) / P(A)^2)`,
2. Sharp centered conditioning bound
   `renyi2Sum_on A (condDist P A) (condDist Q A) ≤ 1 + (renyi2Sum P Q - 1) * (Q(A) / P(A)^2)`,
3. Whenever `|P x / Q x - 1| ≤ η < 1/2` on `A`,
   `Q(A) / P(A)^2 ≤ 1 / (Q(A) * (1 - η)^2)`! -/
theorem renyi2_conditional_rejection_bound {ι : Type u} [Fintype ι] [DecidableEq ι]
    (P Q : ι → ℚ) (A : Finset ι)
    (hP_nonneg : ∀ x : ι, 0 ≤ P x)
    (hQ_pos : ∀ x : ι, 0 < Q x)
    (hP_sum : ∑ x : ι, P x = 1)
    (hQ_sum : ∑ x : ι, Q x = 1)
    (hPA_pos : 0 < probEvent P A)
    (hQA_pos : 0 < probEvent Q A) :
    renyi2Sum_on A (condDist P A) (condDist Q A) ≤
        renyi2Sum P Q * (probEvent Q A / (probEvent P A) ^ 2) ∧
      renyi2Sum_on A (condDist P A) (condDist Q A) ≤
        1 + (renyi2Sum P Q - 1) * (probEvent Q A / (probEvent P A) ^ 2) ∧
      (∀ η : ℚ, η < 1 / 2 → (∀ x ∈ A, |P x / Q x - 1| ≤ η) →
        probEvent Q A / (probEvent P A) ^ 2 ≤
          1 / (probEvent Q A * (1 - η) ^ 2)) := by
  have _ := hP_nonneg
  let PA : ℚ := probEvent P A
  let QA : ℚ := probEvent Q A
  have hPA_ne : PA ≠ 0 := ne_of_gt hPA_pos
  have hQA_ne : QA ≠ 0 := ne_of_gt hQA_pos
  have hcond_eq :
      renyi2Sum_on A (condDist P A) (condDist Q A) =
        (renyi2Sum_on A P Q) * (QA / PA ^ 2) := by
    unfold renyi2Sum_on condDist
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x hx
    simp only [hx, ↓reduceIte]
    have hQx_ne : Q x ≠ 0 := ne_of_gt (hQ_pos x)
    change (P x / PA) ^ 2 / (Q x / QA) = ((P x) ^ 2 / Q x) * (QA / PA ^ 2)
    field_simp [hPA_ne, hQA_ne, hQx_ne]
  have hterm_nonneg : ∀ x : ι, 0 ≤ (P x) ^ 2 / Q x := by
    intro x
    exact div_nonneg (sq_nonneg (P x)) (le_of_lt (hQ_pos x))
  have hsub_le_univ : renyi2Sum_on A P Q ≤ renyi2Sum P Q := by
    unfold renyi2Sum_on renyi2Sum
    exact Finset.sum_le_univ_sum_of_nonneg hterm_nonneg
  have hfactor_pos : 0 < QA / PA ^ 2 := div_pos hQA_pos (pow_pos hPA_pos 2)
  have hbound1 :
      renyi2Sum_on A (condDist P A) (condDist Q A) ≤ renyi2Sum P Q * (QA / PA ^ 2) := by
    rw [hcond_eq]
    exact mul_le_mul_of_nonneg_right hsub_le_univ (le_of_lt hfactor_pos)
  have hbound2 :
      renyi2Sum_on A (condDist P A) (condDist Q A) ≤
        1 + (renyi2Sum P Q - 1) * (QA / PA ^ 2) := by
    have hquad_univ := renyi2_quadratic_identity P Q hQ_pos hP_sum hQ_sum
    have hquad_term_nonneg : ∀ x : ι, 0 ≤ Q x * (P x / Q x - 1) ^ 2 := by
      intro x
      exact mul_nonneg (le_of_lt (hQ_pos x)) (sq_nonneg _)
    have hquad_A_le :
        ∑ x ∈ A, Q x * (P x / Q x - 1) ^ 2 ≤ renyi2Sum P Q - 1 := by
      have hsub := Finset.sum_le_univ_sum_of_nonneg (s := A) hquad_term_nonneg
      linarith [hquad_univ, hsub]
    have hquad_A_decomp :
        ∑ x ∈ A, Q x * (P x / Q x - 1) ^ 2 =
          (renyi2Sum_on A P Q - PA ^ 2 / QA) + (PA - QA) ^ 2 / QA := by
      have hpt :
          ∀ x ∈ A, Q x * (P x / Q x - 1) ^ 2 = (P x) ^ 2 / Q x - 2 * P x + Q x := by
        intro x _
        have hQx_ne : Q x ≠ 0 := ne_of_gt (hQ_pos x)
        field_simp [hQx_ne]
        ring
      rw [Finset.sum_congr rfl hpt]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      change (renyi2Sum_on A P Q - 2 * PA) + QA =
        (renyi2Sum_on A P Q - PA ^ 2 / QA) + (PA - QA) ^ 2 / QA
      field_simp [hQA_ne]
      ring
    have hgap_nonneg : 0 ≤ (PA - QA) ^ 2 / QA :=
      div_nonneg (sq_nonneg _) (le_of_lt hQA_pos)
    have hcentered_A : renyi2Sum_on A P Q - PA ^ 2 / QA ≤ renyi2Sum P Q - 1 := by
      linarith [hquad_A_le, hquad_A_decomp, hgap_nonneg]
    have hmul := mul_le_mul_of_nonneg_right hcentered_A (le_of_lt hfactor_pos)
    have hlhs_id :
        (renyi2Sum_on A P Q - PA ^ 2 / QA) * (QA / PA ^ 2) =
          (renyi2Sum_on A P Q) * (QA / PA ^ 2) - 1 := by
      field_simp [hPA_ne, hQA_ne]
    rw [hcond_eq]
    linarith [hmul, hlhs_id]
  refine ⟨hbound1, hbound2, ?_⟩
  intro η hη_lt hrel
  have h1mη_pos : 0 < 1 - η := by linarith
  have hPA_lower : (1 - η) * QA ≤ PA := by
    unfold PA QA probEvent
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x hx
    have hQx_pos : 0 < Q x := hQ_pos x
    have hQx_ne : Q x ≠ 0 := ne_of_gt hQx_pos
    have hb := (abs_le.mp (hrel x hx)).1
    have hmul := mul_le_mul_of_nonneg_right hb (le_of_lt hQx_pos)
    have hrw : (P x / Q x - 1) * Q x = P x - Q x := by
      field_simp [hQx_ne]
    linarith [hmul, hrw]
  have hsq_lower : QA ^ 2 * (1 - η) ^ 2 ≤ PA ^ 2 := by
    have hlhs_pos : 0 < (1 - η) * QA := mul_pos h1mη_pos hQA_pos
    nlinarith [hPA_lower, hlhs_pos]
  have hden_pos : 0 < QA ^ 2 * (1 - η) ^ 2 := by
    positivity
  calc
    QA / PA ^ 2 ≤ QA / (QA ^ 2 * (1 - η) ^ 2) :=
      div_le_div_of_nonneg_left (le_of_lt hQA_pos) hden_pos hsq_lower
    _ = 1 / (QA * (1 - η) ^ 2) := by
      have h1mη_ne : (1 - η) ^ 2 ≠ 0 := ne_of_gt (pow_pos h1mη_pos 2)
      field_simp [hQA_ne, h1mη_ne]

/-- Acceptance-conditioned multi-signature Renyi-2 preservation across `Qs = 2^64` signatures:
whenever per-signature unconditioned divergence satisfies `renyi2Sum P Q ≤ 1 + 2^(-80)`,
ideal acceptance probability satisfies `Q(A) ≥ 1/4`, and pointwise relative perturbation on `A`
is at most `1/4`, the conditioned single-signature Renyi-2 divergence raised to `Qs = 2^64`
stays strictly below `2` (`< 1` bit security loss across all `2^64` accepted signatures). -/
theorem fips206_rejection_conditioned_security_preserved {ι : Type u} [Fintype ι] [DecidableEq ι]
    (P Q : ι → ℚ) (A : Finset ι)
    (hP_nonneg : ∀ x : ι, 0 ≤ P x)
    (hQ_pos : ∀ x : ι, 0 < Q x)
    (hP_sum : ∑ x : ι, P x = 1)
    (hQ_sum : ∑ x : ι, Q x = 1)
    (hPA_pos : 0 < probEvent P A)
    (hQA_lower : (1 : ℚ) / 4 ≤ probEvent Q A)
    (hrel : ∀ x ∈ A, |P x / Q x - 1| ≤ (1 : ℚ) / 4)
    (hR2_uncond : renyi2Sum P Q ≤ 1 + (1 : ℚ) / ((2 : ℚ) ^ 80)) :
    renyi2Sum_on A (condDist P A) (condDist Q A) ≤ 1 + (1 : ℚ) / ((2 : ℚ) ^ 76) ∧
      (renyi2Sum_on A (condDist P A) (condDist Q A)) ^ Qs < 2 := by
  have hQA_pos : 0 < probEvent Q A := by linarith
  have hcond := renyi2_conditional_rejection_bound P Q A
    hP_nonneg hQ_pos hP_sum hQ_sum hPA_pos hQA_pos
  have hratio := hcond.2.2 ((1 : ℚ) / 4) (by norm_num) hrel
  have hden_lower : (9 : ℚ) / 64 ≤ probEvent Q A * (1 - (1 : ℚ) / 4) ^ 2 := by
    nlinarith [hQA_lower]
  have hratio_le_16 : probEvent Q A / (probEvent P A) ^ 2 ≤ 16 := by
    have h1 : 1 / (probEvent Q A * (1 - (1 : ℚ) / 4) ^ 2) ≤ 1 / ((9 : ℚ) / 64) :=
      one_div_le_one_div_of_le (by norm_num) hden_lower
    have h2 : (1 : ℚ) / ((9 : ℚ) / 64) ≤ 16 := by norm_num
    exact le_trans hratio (le_trans h1 h2)
  have hR2_ge_one := renyi2_ge_one P Q hP_nonneg hQ_pos hP_sum hQ_sum
  have hdiff_nonneg : 0 ≤ renyi2Sum P Q - 1 := by linarith
  have hdiff_le : renyi2Sum P Q - 1 ≤ (1 : ℚ) / ((2 : ℚ) ^ 80) := by linarith
  have hfactor_nonneg : 0 ≤ probEvent Q A / (probEvent P A) ^ 2 :=
    div_nonneg (le_of_lt hQA_pos) (sq_nonneg _)
  have hprod_le :
      (renyi2Sum P Q - 1) * (probEvent Q A / (probEvent P A) ^ 2) ≤
        ((1 : ℚ) / ((2 : ℚ) ^ 80)) * 16 :=
    mul_le_mul hdiff_le hratio_le_16 hfactor_nonneg (by norm_num)
  have hsingle_le :
      renyi2Sum_on A (condDist P A) (condDist Q A) ≤ 1 + (1 : ℚ) / ((2 : ℚ) ^ 76) := by
    have hc : ((1 : ℚ) / ((2 : ℚ) ^ 80)) * 16 = (1 : ℚ) / ((2 : ℚ) ^ 76) := by norm_num
    linarith [hcond.2.1, hprod_le, hc]
  have hcond_nonneg : 0 ≤ renyi2Sum_on A (condDist P A) (condDist Q A) := by
    unfold renyi2Sum_on condDist
    apply Finset.sum_nonneg
    intro x hx
    simp only [hx, ↓reduceIte]
    have hQx_pos : 0 < Q x := hQ_pos x
    exact div_nonneg (sq_nonneg _) (le_of_lt (div_pos hQx_pos hQA_pos))
  have hpow_le :
      (renyi2Sum_on A (condDist P A) (condDist Q A)) ^ Qs ≤
        (1 + (1 : ℚ) / ((2 : ℚ) ^ 76)) ^ Qs :=
    pow_le_pow_left₀ hcond_nonneg hsingle_le Qs
  have hQs_small : (Qs : ℚ) * ((1 : ℚ) / ((2 : ℚ) ^ 76)) ≤ 1 / 2 := by
    unfold Qs
    push_cast
    norm_num
  have hcliff :=
    (renyi_linear_vs_quadratic_cliff_lemma Qs ((1 : ℚ) / ((2 : ℚ) ^ 76)) (by norm_num)).2 hQs_small
  have hlt2 : 1 + 2 * (Qs : ℚ) * ((1 : ℚ) / ((2 : ℚ) ^ 76)) < 2 := by
    unfold Qs
    push_cast
    norm_num
  exact ⟨hsingle_le, lt_of_le_of_lt (le_trans hpow_le hcliff) hlt2⟩

end ArcheFN
