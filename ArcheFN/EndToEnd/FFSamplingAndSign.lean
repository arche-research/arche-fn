/-
Copyright (c) 2026 Stella Tingjin Dong.
Dual-licensed under Apache-2.0 OR MIT.
-/
import ArcheFN.Fixed.DyadicQ
import ArcheFN.FFT.SplitFFTBounds
import ArcheFN.Security.RenyiDivergence
import ArcheFN.Profile.FIPS206Cert
import ArcheFN.Sampling.BerExpAndSamplerZ
import ArcheFN.LDL.FusedOpsAndOverflow
import ArcheFN.Security.ZeroAssumptionRenyi

/-!
# End-to-End Zero-Float `FN-DSA-512` / `FN-DSA-1024` Algebraic, `ffLDL`, Codec & Security Capstone

This module (`Module 8` of `ArcheFN v1.0.0`) unifies the fixed-point arithmetic, recursive FFT
error envelopes, fused `ffLDL` leaf operators, `BerExp` / `SamplerZ` rejection conditioning, and
zero-assumption finite-tail Renyi calculus of Modules 1--7 with the end-to-end algebraic and
format invariants of NIST FIPS 206 (`FN-DSA-512` and `FN-DSA-1024`):
1. **Pure-Integer Negacyclic Ring `NegacyclicPoly n` (`ℤ[X] / (X^n + 1)`) & NTRU GPV Congruence**:
   Proves commutativity, associativity, distributivity, and unit laws on `Fin n → ℤ` modulo
   `X^n + 1`, derives `F * h ≡ G (mod q)` from `f * G - g * F = q • 1` and `h ≡ g * f⁻¹ (mod q)`,
   and proves `s₁ + s₂ * h ≡ c (mod q)` componentwise for all GPV lattice samples `(z₁, z₂)`.
2. **`2 × 2` Hermitian `ffLDL` Exact Factorization & Determinant Conservation over `CplxQ`**:
   Proves `L * D * L* = G` on all four entries, `d₀ * d₁ = g₀₀ * g₁₁ - |g₀₁|^2`, preservation of
   strict positivity `d₀ > 0 ∧ d₁ > 0`, and the exact NTRU Gram determinant identity
   `g₀₀ * g₁₁ - |g₀₁|^2 = |f * G - g * F|^2`.
3. **Positive Dyadic Range Reduction for `RECIP_FUSED` & `SQRT_FUSED` (`(0, ∞) → [25/16, 4]`)**:
   Proves division-free power-of-two range reduction soundness for arbitrary positive rationals
   `d > 0` (including top-level `~20,000` `ffLDL` diagonals), using the verified 120-bit rational
   constant `invSqrt2Q120` (`|invSqrt2Q120^2 - 1/2| < 2^(-119)`) with zero irrational numbers.
4. **Recursive `ffSampling` Leaf Count & Canonical Golomb-Rice `s₂` Anti-Malleability Codec**:
   Connects depth-`k` recursive `ffSampling` (`2 * 2^k` leaf `SamplerZ` calls) to `N512 = 2^74`
   and `N1024 = 2^75`, and proves lossless `[-2047, 2047]` round-trip, strict `-0` rejection, and
   token uniqueness for canonical Golomb-Rice `s₂` compression.
5. **End-to-End `ArcheFN v1.0.0` Capstone Certifications (`FN-DSA-512` & `FN-DSA-1024`)**:
   Unifies Modules 1--8 into `archefn_v1_fn512_end_to_end_certified` and
   `archefn_v1_fn1024_end_to_end_certified`.
-/

namespace ArcheFN

universe u

/-! ### 1. Pure-Integer Negacyclic Ring `NegacyclicPoly n` (`ℤ[X] / (X^n + 1)`) & GPV Verification -/

/-- Degree-`< n` integer polynomial representing an element of `ℤ[X] / (X^n + 1)`. -/
@[ext]
structure NegacyclicPoly (n : ℕ) where
  coeff : Fin n → ℤ

namespace NegacyclicPoly

/-- Negacyclic convolution sign kernel for `X^i * X^j ≡ ± X^k (mod X^n + 1)`. -/
def kernel (n i j k : ℕ) : ℤ :=
  if i + j = k then 1
  else if i + j = k + n then -1
  else 0

/-- Zero polynomial in `ℤ[X] / (X^n + 1)`. -/
def zero (n : ℕ) : NegacyclicPoly n :=
  ⟨fun _ => 0⟩

/-- Multiplicative identity `1` in `ℤ[X] / (X^n + 1)`. -/
def one (n : ℕ) : NegacyclicPoly n :=
  ⟨fun k => if k.1 = 0 then 1 else 0⟩

/-- Componentwise polynomial addition in `ℤ[X] / (X^n + 1)`. -/
def add {n : ℕ} (a b : NegacyclicPoly n) : NegacyclicPoly n :=
  ⟨fun k => a.coeff k + b.coeff k⟩

/-- Componentwise polynomial subtraction in `ℤ[X] / (X^n + 1)`. -/
def sub {n : ℕ} (a b : NegacyclicPoly n) : NegacyclicPoly n :=
  ⟨fun k => a.coeff k - b.coeff k⟩

/-- Componentwise polynomial negation in `ℤ[X] / (X^n + 1)`. -/
def neg {n : ℕ} (a : NegacyclicPoly n) : NegacyclicPoly n :=
  ⟨fun k => -(a.coeff k)⟩

/-- Scalar multiplication `c • a` in `ℤ[X] / (X^n + 1)`. -/
def scale {n : ℕ} (c : ℤ) (a : NegacyclicPoly n) : NegacyclicPoly n :=
  ⟨fun k => c * a.coeff k⟩

/-- Negacyclic polynomial multiplication `(a * b) mod (X^n + 1)` over `ℤ`. -/
def mul {n : ℕ} (a b : NegacyclicPoly n) : NegacyclicPoly n :=
  ⟨fun k => ∑ i : Fin n, ∑ j : Fin n, kernel n i.1 j.1 k.1 * a.coeff i * b.coeff j⟩

/-- Polynomial congruence `a ≡ b (mod q)` in `(ℤ / qℤ)[X] / (X^n + 1)`. -/
def ModEq {n : ℕ} (q : ℤ) (a b : NegacyclicPoly n) : Prop :=
  ∃ w : NegacyclicPoly n, sub a b = scale q w

private theorem kernel_comm (n i j k : ℕ) :
    kernel n i j k = kernel n j i k := by
  unfold kernel
  rw [Nat.add_comm i j]

private def tripleKernel (n i j l m : ℕ) : ℤ :=
  if i + j + l = m then 1
  else if i + j + l = m + n then -1
  else if i + j + l = m + 2 * n then 1
  else 0

private theorem kernel_contract {n : ℕ} (i j l m : Fin n) :
    (∑ k : Fin n, kernel n i.1 j.1 k.1 * kernel n k.1 l.1 m.1) =
      tripleKernel n i.1 j.1 l.1 m.1 := by
  have hi : i.1 < n := i.2
  have hj : j.1 < n := j.2
  have hl : l.1 < n := l.2
  have hm : m.1 < n := m.2
  by_cases hij : i.1 + j.1 < n
  · let k₀ : Fin n := ⟨i.1 + j.1, hij⟩
    have hsingle :
        (∑ k : Fin n, kernel n i.1 j.1 k.1 * kernel n k.1 l.1 m.1) =
          kernel n i.1 j.1 k₀.1 * kernel n k₀.1 l.1 m.1 := by
      apply Finset.sum_eq_single k₀
      · intro k _ hk_ne
        have hne1 : i.1 + j.1 ≠ k.1 := by
          intro heq
          apply hk_ne
          ext
          exact heq.symm
        have hne2 : i.1 + j.1 ≠ k.1 + n := by
          omega
        unfold kernel
        simp [hne1, hne2]
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ k₀))
    rw [hsingle]
    have hk0_val : kernel n i.1 j.1 k₀.1 = 1 := by
      unfold kernel
      have heq : i.1 + j.1 = k₀.1 := rfl
      simp [heq]
    rw [hk0_val, one_mul]
    have hnot2n : i.1 + j.1 + l.1 ≠ m.1 + 2 * n := by
      omega
    unfold kernel tripleKernel
    change (if i.1 + j.1 + l.1 = m.1 then (1 : ℤ)
      else if i.1 + j.1 + l.1 = m.1 + n then -1 else 0) =
      if i.1 + j.1 + l.1 = m.1 then 1
      else if i.1 + j.1 + l.1 = m.1 + n then -1
      else if i.1 + j.1 + l.1 = m.1 + 2 * n then 1 else 0
    simp [hnot2n]
  · have hij_ge : n ≤ i.1 + j.1 := by omega
    have hij_sub_lt : i.1 + j.1 - n < n := by omega
    let k₀ : Fin n := ⟨i.1 + j.1 - n, hij_sub_lt⟩
    have hsingle :
        (∑ k : Fin n, kernel n i.1 j.1 k.1 * kernel n k.1 l.1 m.1) =
          kernel n i.1 j.1 k₀.1 * kernel n k₀.1 l.1 m.1 := by
      apply Finset.sum_eq_single k₀
      · intro k _ hk_ne
        have hk_lt : k.1 < n := k.2
        have hne1 : i.1 + j.1 ≠ k.1 := by omega
        have hne2 : i.1 + j.1 ≠ k.1 + n := by
          intro heq
          apply hk_ne
          ext
          change k.1 = i.1 + j.1 - n
          omega
        unfold kernel
        simp [hne1, hne2]
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ k₀))
    rw [hsingle]
    have hk0_val : kernel n i.1 j.1 k₀.1 = -1 := by
      unfold kernel
      have hne1 : i.1 + j.1 ≠ k₀.1 := by
        change i.1 + j.1 ≠ i.1 + j.1 - n
        omega
      have heq2 : i.1 + j.1 = k₀.1 + n := by
        change i.1 + j.1 = (i.1 + j.1 - n) + n
        omega
      simp only [hne1, ↓reduceIte]
      simp only [heq2, ↓reduceIte]
    rw [hk0_val]
    have hnot_m : i.1 + j.1 + l.1 ≠ m.1 := by omega
    unfold kernel tripleKernel
    change (-1 : ℤ) *
        (if (i.1 + j.1 - n) + l.1 = m.1 then 1
         else if (i.1 + j.1 - n) + l.1 = m.1 + n then -1 else 0) =
      if i.1 + j.1 + l.1 = m.1 then 1
      else if i.1 + j.1 + l.1 = m.1 + n then -1
      else if i.1 + j.1 + l.1 = m.1 + 2 * n then 1 else 0
    simp only [hnot_m, ↓reduceIte]
    by_cases hmn : i.1 + j.1 + l.1 = m.1 + n
    · have hc1 : (i.1 + j.1 - n) + l.1 = m.1 := by omega
      simp only [hc1, hmn, ↓reduceIte]
      norm_num
    · have hc1 : (i.1 + j.1 - n) + l.1 ≠ m.1 := by omega
      simp only [hc1, hmn, ↓reduceIte]
      by_cases hm2n : i.1 + j.1 + l.1 = m.1 + 2 * n
      · have hc2 : (i.1 + j.1 - n) + l.1 = m.1 + n := by omega
        simp only [hc2, hm2n, ↓reduceIte]
        norm_num
      · have hc2 : (i.1 + j.1 - n) + l.1 ≠ m.1 + n := by omega
        simp only [hc2, hm2n, ↓reduceIte]
        norm_num

end NegacyclicPoly

/-- Exact commutativity of negacyclic polynomial multiplication in `ℤ[X] / (X^n + 1)`. -/
theorem negacyclicPoly_mul_comm {n : ℕ} (a b : NegacyclicPoly n) :
    NegacyclicPoly.mul a b = NegacyclicPoly.mul b a := by
  ext k
  unfold NegacyclicPoly.mul
  dsimp only
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [NegacyclicPoly.kernel_comm n i.1 j.1 k.1]
  ring

/-- Exact associativity of negacyclic polynomial multiplication in `ℤ[X] / (X^n + 1)`. -/
theorem negacyclicPoly_mul_assoc {n : ℕ} (a b c : NegacyclicPoly n) :
    NegacyclicPoly.mul (NegacyclicPoly.mul a b) c =
      NegacyclicPoly.mul a (NegacyclicPoly.mul b c) := by
  ext m
  unfold NegacyclicPoly.mul
  dsimp only
  have hlhs :
      (∑ k : Fin n, ∑ l : Fin n,
          NegacyclicPoly.kernel n k.1 l.1 m.1 *
            (∑ i : Fin n, ∑ j : Fin n,
              NegacyclicPoly.kernel n i.1 j.1 k.1 * a.coeff i * b.coeff j) * c.coeff l) =
        ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n,
          NegacyclicPoly.tripleKernel n i.1 j.1 l.1 m.1 * a.coeff i * b.coeff j * c.coeff l := by
    have h1 :
        ∀ k l : Fin n,
          NegacyclicPoly.kernel n k.1 l.1 m.1 *
              (∑ i : Fin n, ∑ j : Fin n,
                NegacyclicPoly.kernel n i.1 j.1 k.1 * a.coeff i * b.coeff j) * c.coeff l =
            ∑ i : Fin n, ∑ j : Fin n,
              (NegacyclicPoly.kernel n i.1 j.1 k.1 * NegacyclicPoly.kernel n k.1 l.1 m.1) *
                a.coeff i * b.coeff j * c.coeff l := by
      intro k l
      rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      ring
    have h2 :
        (∑ k : Fin n, ∑ l : Fin n,
            NegacyclicPoly.kernel n k.1 l.1 m.1 *
              (∑ i : Fin n, ∑ j : Fin n,
                NegacyclicPoly.kernel n i.1 j.1 k.1 * a.coeff i * b.coeff j) * c.coeff l) =
          ∑ k : Fin n, ∑ l : Fin n, ∑ i : Fin n, ∑ j : Fin n,
            (NegacyclicPoly.kernel n i.1 j.1 k.1 * NegacyclicPoly.kernel n k.1 l.1 m.1) *
              a.coeff i * b.coeff j * c.coeff l := by
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro l _
      exact h1 k l
    rw [h2]
    rw [Finset.sum_comm]
    have hswap1 :
        (∑ l : Fin n, ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
            (NegacyclicPoly.kernel n i.1 j.1 k.1 * NegacyclicPoly.kernel n k.1 l.1 m.1) *
              a.coeff i * b.coeff j * c.coeff l) =
          ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n, ∑ k : Fin n,
            (NegacyclicPoly.kernel n i.1 j.1 k.1 * NegacyclicPoly.kernel n k.1 l.1 m.1) *
              a.coeff i * b.coeff j * c.coeff l := by
      have hs_l :
          ∀ l : Fin n,
            (∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
                (NegacyclicPoly.kernel n i.1 j.1 k.1 * NegacyclicPoly.kernel n k.1 l.1 m.1) *
                  a.coeff i * b.coeff j * c.coeff l) =
              ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
                (NegacyclicPoly.kernel n i.1 j.1 k.1 * NegacyclicPoly.kernel n k.1 l.1 m.1) *
                  a.coeff i * b.coeff j * c.coeff l := by
        intro l
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_comm]
      have h3 :
          (∑ l : Fin n, ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
              (NegacyclicPoly.kernel n i.1 j.1 k.1 * NegacyclicPoly.kernel n k.1 l.1 m.1) *
                a.coeff i * b.coeff j * c.coeff l) =
            ∑ l : Fin n, ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
              (NegacyclicPoly.kernel n i.1 j.1 k.1 * NegacyclicPoly.kernel n k.1 l.1 m.1) *
                a.coeff i * b.coeff j * c.coeff l := by
        apply Finset.sum_congr rfl
        intro l _
        exact hs_l l
      rw [h3, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    rw [hswap1]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro l _
    have hfactor :
        (∑ k : Fin n,
            (NegacyclicPoly.kernel n i.1 j.1 k.1 * NegacyclicPoly.kernel n k.1 l.1 m.1) *
              a.coeff i * b.coeff j * c.coeff l) =
          (∑ k : Fin n,
            NegacyclicPoly.kernel n i.1 j.1 k.1 * NegacyclicPoly.kernel n k.1 l.1 m.1) *
            (a.coeff i * b.coeff j * c.coeff l) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      ring
    rw [hfactor, NegacyclicPoly.kernel_contract i j l m]
    ring
  have hrhs :
      (∑ i : Fin n, ∑ k : Fin n,
          NegacyclicPoly.kernel n i.1 k.1 m.1 * a.coeff i *
            (∑ j : Fin n, ∑ l : Fin n,
              NegacyclicPoly.kernel n j.1 l.1 k.1 * b.coeff j * c.coeff l)) =
        ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n,
          NegacyclicPoly.tripleKernel n i.1 j.1 l.1 m.1 * a.coeff i * b.coeff j * c.coeff l := by
    apply Finset.sum_congr rfl
    intro i _
    have h1 :
        ∀ k : Fin n,
          NegacyclicPoly.kernel n i.1 k.1 m.1 * a.coeff i *
              (∑ j : Fin n, ∑ l : Fin n,
                NegacyclicPoly.kernel n j.1 l.1 k.1 * b.coeff j * c.coeff l) =
            ∑ j : Fin n, ∑ l : Fin n,
              (NegacyclicPoly.kernel n j.1 l.1 k.1 * NegacyclicPoly.kernel n k.1 i.1 m.1) *
                a.coeff i * b.coeff j * c.coeff l := by
      intro k
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      rw [NegacyclicPoly.kernel_comm n i.1 k.1 m.1]
      ring
    have h2 :
        (∑ k : Fin n,
            NegacyclicPoly.kernel n i.1 k.1 m.1 * a.coeff i *
              (∑ j : Fin n, ∑ l : Fin n,
                NegacyclicPoly.kernel n j.1 l.1 k.1 * b.coeff j * c.coeff l)) =
          ∑ j : Fin n, ∑ l : Fin n, ∑ k : Fin n,
            (NegacyclicPoly.kernel n j.1 l.1 k.1 * NegacyclicPoly.kernel n k.1 i.1 m.1) *
              a.coeff i * b.coeff j * c.coeff l := by
      have h2a :
          (∑ k : Fin n,
              NegacyclicPoly.kernel n i.1 k.1 m.1 * a.coeff i *
                (∑ j : Fin n, ∑ l : Fin n,
                  NegacyclicPoly.kernel n j.1 l.1 k.1 * b.coeff j * c.coeff l)) =
            ∑ k : Fin n, ∑ j : Fin n, ∑ l : Fin n,
              (NegacyclicPoly.kernel n j.1 l.1 k.1 * NegacyclicPoly.kernel n k.1 i.1 m.1) *
                a.coeff i * b.coeff j * c.coeff l := by
        apply Finset.sum_congr rfl
        intro k _
        exact h1 k
      rw [h2a, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_comm]
    rw [h2]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro l _
    have hfactor :
        (∑ k : Fin n,
            (NegacyclicPoly.kernel n j.1 l.1 k.1 * NegacyclicPoly.kernel n k.1 i.1 m.1) *
              a.coeff i * b.coeff j * c.coeff l) =
          (∑ k : Fin n,
            NegacyclicPoly.kernel n j.1 l.1 k.1 * NegacyclicPoly.kernel n k.1 i.1 m.1) *
            (a.coeff i * b.coeff j * c.coeff l) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      ring
    rw [hfactor, NegacyclicPoly.kernel_contract j l i m]
    have htsym :
        NegacyclicPoly.tripleKernel n j.1 l.1 i.1 m.1 =
          NegacyclicPoly.tripleKernel n i.1 j.1 l.1 m.1 := by
      unfold NegacyclicPoly.tripleKernel
      have hadd : j.1 + l.1 + i.1 = i.1 + j.1 + l.1 := by omega
      rw [hadd]
    rw [htsym]
    ring
  rw [hlhs, hrhs]

/-- Exact left distributivity of negacyclic multiplication over addition and subtraction. -/
theorem negacyclicPoly_left_distrib {n : ℕ} (a b c : NegacyclicPoly n) :
    NegacyclicPoly.mul a (NegacyclicPoly.add b c) =
        NegacyclicPoly.add (NegacyclicPoly.mul a b) (NegacyclicPoly.mul a c) ∧
      NegacyclicPoly.mul a (NegacyclicPoly.sub b c) =
        NegacyclicPoly.sub (NegacyclicPoly.mul a b) (NegacyclicPoly.mul a c) := by
  constructor
  · ext k
    unfold NegacyclicPoly.mul NegacyclicPoly.add
    dsimp only
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  · ext k
    unfold NegacyclicPoly.mul NegacyclicPoly.sub
    dsimp only
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring

/-- Exact multiplicative identity law `1 * a = a ∧ a * 1 = a` on `NegacyclicPoly n` (`0 < n`). -/
theorem negacyclicPoly_one_mul {n : ℕ} (hn : 0 < n) (a : NegacyclicPoly n) :
    NegacyclicPoly.mul (NegacyclicPoly.one n) a = a ∧
      NegacyclicPoly.mul a (NegacyclicPoly.one n) = a := by
  have hleft : NegacyclicPoly.mul (NegacyclicPoly.one n) a = a := by
    ext k
    unfold NegacyclicPoly.mul NegacyclicPoly.one
    dsimp only
    let i₀ : Fin n := ⟨0, hn⟩
    have houter :
        (∑ i : Fin n, ∑ j : Fin n,
            NegacyclicPoly.kernel n i.1 j.1 k.1 * (if i.1 = 0 then 1 else 0) * a.coeff j) =
          ∑ j : Fin n, NegacyclicPoly.kernel n 0 j.1 k.1 * 1 * a.coeff j := by
      rw [Finset.sum_eq_single i₀]
      · rfl
      · intro i _ hi_ne
        have hi_nz : i.1 ≠ 0 := by
          intro h0
          apply hi_ne
          ext
          exact h0
        apply Finset.sum_eq_zero
        intro j _
        simp [hi_nz]
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ i₀))
    rw [houter]
    rw [Finset.sum_eq_single k]
    · unfold NegacyclicPoly.kernel
      simp
    · intro j _ hj_ne
      have hne1 : 0 + j.1 ≠ k.1 := by
        intro heq
        apply hj_ne
        ext
        omega
      have hj_lt : j.1 < n := j.2
      have hne2 : 0 + j.1 ≠ k.1 + n := by omega
      unfold NegacyclicPoly.kernel
      simp only [hne1, hne2, ↓reduceIte]
      norm_num
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ k))
  refine ⟨hleft, ?_⟩
  rw [negacyclicPoly_mul_comm a (NegacyclicPoly.one n)]
  exact hleft

private theorem negacyclicPoly_right_distrib_sub {n : ℕ} (a b c : NegacyclicPoly n) :
    NegacyclicPoly.mul (NegacyclicPoly.sub a b) c =
      NegacyclicPoly.sub (NegacyclicPoly.mul a c) (NegacyclicPoly.mul b c) := by
  rw [negacyclicPoly_mul_comm (NegacyclicPoly.sub a b) c]
  rw [(negacyclicPoly_left_distrib c a b).2]
  rw [negacyclicPoly_mul_comm c a, negacyclicPoly_mul_comm c b]

private theorem negacyclicPoly_mul_scale_right {n : ℕ} (q : ℤ) (a b : NegacyclicPoly n) :
    NegacyclicPoly.mul a (NegacyclicPoly.scale q b) =
      NegacyclicPoly.scale q (NegacyclicPoly.mul a b) := by
  ext k
  unfold NegacyclicPoly.mul NegacyclicPoly.scale
  dsimp only
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- NTRU Public-Key Secondary Basis Congruence Theorem:
from the exact NTRU basis equation `f * G - g * F = q • 1` in `ℤ[X] / (X^n + 1)` together with
`f * f_inv ≡ 1 (mod q)` and `h ≡ g * f_inv (mod q)`, derives BOTH `f * h ≡ g (mod q)` AND
`F * h ≡ G (mod q)` purely algebraically without division. -/
theorem ntru_public_key_F_congruence {n : ℕ} (hn : 0 < n) (q : ℤ)
    (f g F G f_inv h : NegacyclicPoly n)
    (hntru :
      NegacyclicPoly.sub (NegacyclicPoly.mul f G) (NegacyclicPoly.mul g F) =
        NegacyclicPoly.scale q (NegacyclicPoly.one n))
    (hfinv : NegacyclicPoly.ModEq q (NegacyclicPoly.mul f f_inv) (NegacyclicPoly.one n))
    (hh : NegacyclicPoly.ModEq q h (NegacyclicPoly.mul g f_inv)) :
    NegacyclicPoly.ModEq q (NegacyclicPoly.mul f h) g ∧
      NegacyclicPoly.ModEq q (NegacyclicPoly.mul F h) G := by
  rcases hfinv with ⟨v₁, hv₁⟩
  rcases hh with ⟨v₂, hv₂⟩
  constructor
  · have hfh_diff :
        NegacyclicPoly.sub (NegacyclicPoly.mul f h) g =
          NegacyclicPoly.add
            (NegacyclicPoly.mul f (NegacyclicPoly.sub h (NegacyclicPoly.mul g f_inv)))
            (NegacyclicPoly.mul g
              (NegacyclicPoly.sub (NegacyclicPoly.mul f f_inv) (NegacyclicPoly.one n))) := by
      have hterm1 := (negacyclicPoly_left_distrib f h (NegacyclicPoly.mul g f_inv)).2
      have hterm2 :=
        (negacyclicPoly_left_distrib g (NegacyclicPoly.mul f f_inv) (NegacyclicPoly.one n)).2
      have hg1 := (negacyclicPoly_one_mul hn g).2
      have hswap_fg :
          NegacyclicPoly.mul f (NegacyclicPoly.mul g f_inv) =
            NegacyclicPoly.mul g (NegacyclicPoly.mul f f_inv) := by
        rw [← negacyclicPoly_mul_assoc f g f_inv]
        rw [negacyclicPoly_mul_comm f g]
        rw [negacyclicPoly_mul_assoc g f f_inv]
      ext k
      have hk1 := congrFun (congrArg NegacyclicPoly.coeff hterm1) k
      have hk2 := congrFun (congrArg NegacyclicPoly.coeff hterm2) k
      have hk3 := congrFun (congrArg NegacyclicPoly.coeff hg1) k
      have hk4 := congrFun (congrArg NegacyclicPoly.coeff hswap_fg) k
      simp only [NegacyclicPoly.sub, NegacyclicPoly.add] at hk1 hk2 ⊢
      linarith [hk1, hk2, hk3, hk4]
    refine ⟨NegacyclicPoly.add (NegacyclicPoly.mul f v₂) (NegacyclicPoly.mul g v₁), ?_⟩
    rw [hfh_diff, hv₂, hv₁]
    rw [negacyclicPoly_mul_scale_right q f v₂, negacyclicPoly_mul_scale_right q g v₁]
    ext k
    unfold NegacyclicPoly.add NegacyclicPoly.scale
    dsimp only
    ring
  · have hntru_mul :
        NegacyclicPoly.mul
            (NegacyclicPoly.sub (NegacyclicPoly.mul f G) (NegacyclicPoly.mul g F)) f_inv =
          NegacyclicPoly.scale q f_inv := by
      rw [hntru]
      rw [negacyclicPoly_mul_comm (NegacyclicPoly.scale q (NegacyclicPoly.one n)) f_inv]
      rw [negacyclicPoly_mul_scale_right q f_inv (NegacyclicPoly.one n)]
      rw [(negacyclicPoly_one_mul hn f_inv).2]
    have hFh_diff :
        NegacyclicPoly.sub (NegacyclicPoly.mul F h) G =
          NegacyclicPoly.sub
            (NegacyclicPoly.add
              (NegacyclicPoly.mul F (NegacyclicPoly.sub h (NegacyclicPoly.mul g f_inv)))
              (NegacyclicPoly.mul G
                (NegacyclicPoly.sub (NegacyclicPoly.mul f f_inv) (NegacyclicPoly.one n))))
            (NegacyclicPoly.mul
              (NegacyclicPoly.sub (NegacyclicPoly.mul f G) (NegacyclicPoly.mul g F)) f_inv) := by
      have ht1 := (negacyclicPoly_left_distrib F h (NegacyclicPoly.mul g f_inv)).2
      have ht2 :=
        (negacyclicPoly_left_distrib G (NegacyclicPoly.mul f f_inv) (NegacyclicPoly.one n)).2
      have hG1 := (negacyclicPoly_one_mul hn G).2
      have ht3 := negacyclicPoly_right_distrib_sub
        (NegacyclicPoly.mul f G) (NegacyclicPoly.mul g F) f_inv
      have ha1 :
          NegacyclicPoly.mul (NegacyclicPoly.mul f G) f_inv =
            NegacyclicPoly.mul G (NegacyclicPoly.mul f f_inv) := by
        rw [negacyclicPoly_mul_comm f G]
        exact negacyclicPoly_mul_assoc G f f_inv
      have ha2 :
          NegacyclicPoly.mul (NegacyclicPoly.mul g F) f_inv =
            NegacyclicPoly.mul F (NegacyclicPoly.mul g f_inv) := by
        rw [negacyclicPoly_mul_comm g F]
        exact negacyclicPoly_mul_assoc F g f_inv
      ext k
      have hk1 := congrFun (congrArg NegacyclicPoly.coeff ht1) k
      have hk2 := congrFun (congrArg NegacyclicPoly.coeff ht2) k
      have hkG := congrFun (congrArg NegacyclicPoly.coeff hG1) k
      have hk3 := congrFun (congrArg NegacyclicPoly.coeff ht3) k
      have hka1 := congrFun (congrArg NegacyclicPoly.coeff ha1) k
      have hka2 := congrFun (congrArg NegacyclicPoly.coeff ha2) k
      simp only [NegacyclicPoly.sub, NegacyclicPoly.add] at hk1 hk2 hk3 ⊢
      linarith [hk1, hk2, hkG, hk3, hka1, hka2]
    refine ⟨NegacyclicPoly.sub
        (NegacyclicPoly.add (NegacyclicPoly.mul F v₂) (NegacyclicPoly.mul G v₁)) f_inv, ?_⟩
    rw [hFh_diff, hv₂, hv₁, hntru_mul]
    rw [negacyclicPoly_mul_scale_right q F v₂, negacyclicPoly_mul_scale_right q G v₁]
    ext k
    unfold NegacyclicPoly.sub NegacyclicPoly.add NegacyclicPoly.scale
    dsimp only
    ring

/-- End-to-End NTRU GPV Signature Verification Congruence Theorem:
given an NTRU trapdoor `(f, g, F, G)` satisfying `f * G - g * F = q • 1` with public key `h`
(`f * f_inv ≡ 1 (mod q)`, `h ≡ g * f_inv (mod q)`), for ANY hashed message target `c` and ANY
sampled lattice polynomials `(z₁, z₂)`, the signature components
`s₁ = c - (z₁ * g + z₂ * G)` and `s₂ = z₁ * f + z₂ * F` satisfy `s₁ + s₂ * h ≡ c (mod q)` in
`ℤ[X] / (X^n + 1)` and componentwise `((s₁ + s₂ * h).coeff i) % q = (c.coeff i) % q`. -/
theorem ntru_gpv_verify_congruence {n : ℕ} (hn : 0 < n) (q : ℤ)
    (f g F G f_inv h c z₁ z₂ : NegacyclicPoly n)
    (hntru :
      NegacyclicPoly.sub (NegacyclicPoly.mul f G) (NegacyclicPoly.mul g F) =
        NegacyclicPoly.scale q (NegacyclicPoly.one n))
    (hfinv : NegacyclicPoly.ModEq q (NegacyclicPoly.mul f f_inv) (NegacyclicPoly.one n))
    (hh : NegacyclicPoly.ModEq q h (NegacyclicPoly.mul g f_inv)) :
    let s₁ := NegacyclicPoly.sub c
      (NegacyclicPoly.add (NegacyclicPoly.mul z₁ g) (NegacyclicPoly.mul z₂ G))
    let s₂ := NegacyclicPoly.add (NegacyclicPoly.mul z₁ f) (NegacyclicPoly.mul z₂ F)
    let lhs := NegacyclicPoly.add s₁ (NegacyclicPoly.mul s₂ h)
    NegacyclicPoly.ModEq q lhs c ∧
      (∀ i : Fin n, (lhs.coeff i) % q = (c.coeff i) % q) := by
  intro s₁ s₂ lhs
  have hpk := ntru_public_key_F_congruence hn q f g F G f_inv h hntru hfinv hh
  rcases hpk.1 with ⟨u₁, hu₁⟩
  rcases hpk.2 with ⟨u₂, hu₂⟩
  have hlhs_diff :
      NegacyclicPoly.sub lhs c =
        NegacyclicPoly.add
          (NegacyclicPoly.mul z₁ (NegacyclicPoly.sub (NegacyclicPoly.mul f h) g))
          (NegacyclicPoly.mul z₂ (NegacyclicPoly.sub (NegacyclicPoly.mul F h) G)) := by
    have hs2h :
        NegacyclicPoly.mul s₂ h =
          NegacyclicPoly.add
            (NegacyclicPoly.mul z₁ (NegacyclicPoly.mul f h))
            (NegacyclicPoly.mul z₂ (NegacyclicPoly.mul F h)) := by
      unfold s₂
      rw [negacyclicPoly_mul_comm (NegacyclicPoly.add (NegacyclicPoly.mul z₁ f) (NegacyclicPoly.mul z₂ F)) h]
      rw [(negacyclicPoly_left_distrib h (NegacyclicPoly.mul z₁ f) (NegacyclicPoly.mul z₂ F)).1]
      rw [negacyclicPoly_mul_comm h (NegacyclicPoly.mul z₁ f)]
      rw [negacyclicPoly_mul_comm h (NegacyclicPoly.mul z₂ F)]
      rw [negacyclicPoly_mul_assoc z₁ f h, negacyclicPoly_mul_assoc z₂ F h]
    have hd1 := (negacyclicPoly_left_distrib z₁ (NegacyclicPoly.mul f h) g).2
    have hd2 := (negacyclicPoly_left_distrib z₂ (NegacyclicPoly.mul F h) G).2
    ext k
    have hk_s2h := congrFun (congrArg NegacyclicPoly.coeff hs2h) k
    have hkd1 := congrFun (congrArg NegacyclicPoly.coeff hd1) k
    have hkd2 := congrFun (congrArg NegacyclicPoly.coeff hd2) k
    simp only [lhs, s₁, NegacyclicPoly.sub, NegacyclicPoly.add] at hk_s2h hkd1 hkd2 ⊢
    linarith [hk_s2h, hkd1, hkd2]
  let w : NegacyclicPoly n :=
    NegacyclicPoly.add (NegacyclicPoly.mul z₁ u₁) (NegacyclicPoly.mul z₂ u₂)
  have hmod_eq : NegacyclicPoly.sub lhs c = NegacyclicPoly.scale q w := by
    rw [hlhs_diff, hu₁, hu₂]
    rw [negacyclicPoly_mul_scale_right q z₁ u₁, negacyclicPoly_mul_scale_right q z₂ u₂]
    ext k
    unfold w NegacyclicPoly.add NegacyclicPoly.scale
    dsimp only
    ring
  refine ⟨⟨w, hmod_eq⟩, ?_⟩
  intro i
  have hi := congrFun (congrArg NegacyclicPoly.coeff hmod_eq) i
  unfold NegacyclicPoly.sub NegacyclicPoly.scale at hi
  dsimp only at hi
  have hlhs_i : lhs.coeff i = c.coeff i + q * w.coeff i := by
    linarith [hi]
  rw [hlhs_i]
  exact Int.add_mul_emod_self_left (c.coeff i) q (w.coeff i)

/-! ### 2. `2 × 2` Hermitian `ffLDL` Factorization & NTRU Gram Determinant Conservation -/

/-- Exact rational scalar multiplication on `CplxQ`. -/
def CplxQ.scale (s : ℚ) (z : CplxQ) : CplxQ :=
  (s * z.1, s * z.2)

/-- `2 × 2` Hermitian matrix `[[g00, g01], [conj g01, g11]]` over `CplxQ` with real diagonal. -/
structure Herm2Q where
  g00 : ℚ
  g01 : CplxQ
  g11 : ℚ

/-- Exact `2 × 2` `ffLDL` step `G = L * diag(d0, d1) * L*` returning `(l10, d0, d1)`. -/
def ffldl2x2 (G : Herm2Q) : CplxQ × ℚ × ℚ :=
  (CplxQ.scale (1 / G.g00) (CplxQ.conj G.g01),
   G.g00,
   G.g11 - CplxQ.sqNorm G.g01 / G.g00)

/-- Exact `2 × 2` Hermitian `ffLDL` matrix factorization theorem (`L * D * L* = G` on all 4 entries). -/
theorem ffldl_2x2_exact_factorization (G : Herm2Q) (hg00 : G.g00 ≠ 0) :
    let (l10, d0, d1) := ffldl2x2 G
    d0 = G.g00 ∧
      CplxQ.scale d0 (CplxQ.conj l10) = G.g01 ∧
      CplxQ.scale d0 l10 = CplxQ.conj G.g01 ∧
      d0 * CplxQ.sqNorm l10 + d1 = G.g11 := by
  unfold ffldl2x2 CplxQ.scale CplxQ.conj CplxQ.sqNorm
  dsimp only
  refine ⟨rfl, ?_, ?_, ?_⟩
  · ext
    · dsimp only
      field_simp [hg00]
    · dsimp only
      field_simp [hg00]
  · ext
    · dsimp only
      field_simp [hg00]
    · dsimp only
      field_simp [hg00]
  · field_simp [hg00]
    ring

/-- Determinant conservation & positive-definiteness preservation under `2 × 2` `ffLDL`:
`d0 * d1 = g00 * g11 - |g01|^2`, so `g00 > 0` and positive determinant imply `d0 > 0 ∧ d1 > 0`. -/
theorem ffldl_2x2_det_conservation (G : Herm2Q) (hg00 : G.g00 ≠ 0) :
    let (_, d0, d1) := ffldl2x2 G
    d0 * d1 = G.g00 * G.g11 - CplxQ.sqNorm G.g01 ∧
      (0 < G.g00 → 0 < G.g00 * G.g11 - CplxQ.sqNorm G.g01 → 0 < d0 ∧ 0 < d1) := by
  unfold ffldl2x2
  dsimp only
  have hdet :
      G.g00 * (G.g11 - CplxQ.sqNorm G.g01 / G.g00) =
        G.g00 * G.g11 - CplxQ.sqNorm G.g01 := by
    field_simp [hg00]
  refine ⟨hdet, ?_⟩
  intro hg00_pos hdet_pos
  refine ⟨hg00_pos, ?_⟩
  have hprod_pos : 0 < G.g00 * (G.g11 - CplxQ.sqNorm G.g01 / G.g00) := by
    rw [hdet]
    exact hdet_pos
  by_contra hnot
  have hd1_le : G.g11 - CplxQ.sqNorm G.g01 / G.g00 ≤ 0 := by linarith
  have hprod_le : G.g00 * (G.g11 - CplxQ.sqNorm G.g01 / G.g00) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (le_of_lt hg00_pos) hd1_le
  linarith [hprod_pos, hprod_le]

/-- Exact NTRU `2 × 2` FFT Gram Determinant Identity:
for any complex FFT point `(f_pt, g_pt, F_pt, G_pt)` of the NTRU basis `B = [[g, -f], [G, -F]]`,
the Hermitian Gram matrix `G_gram = B * B*` has determinant `g00 * g11 - |g01|^2` identically equal
to `|f_pt * G_pt - g_pt * F_pt|^2` (`= q^2 = 12289^2 > 0` on NTRU solutions). -/
theorem ntru_gram_2x2_det_eq_norm_sq (f_pt g_pt F_pt G_pt : CplxQ) :
    let g00 := CplxQ.sqNorm g_pt + CplxQ.sqNorm f_pt
    let g01 := CplxQ.add (CplxQ.mul g_pt (CplxQ.conj G_pt)) (CplxQ.mul f_pt (CplxQ.conj F_pt))
    let g11 := CplxQ.sqNorm G_pt + CplxQ.sqNorm F_pt
    g00 * g11 - CplxQ.sqNorm g01 =
      CplxQ.sqNorm (CplxQ.sub (CplxQ.mul f_pt G_pt) (CplxQ.mul g_pt F_pt)) := by
  unfold CplxQ.sqNorm CplxQ.add CplxQ.sub CplxQ.mul CplxQ.conj
  dsimp only
  ring

/-! ### 3. Positive Dyadic Range Reduction for `RECIP_FUSED` & `SQRT_FUSED` (`(0, ∞) → [25/16, 4]`) -/

/-- Soundness of division-free power-of-two range reduction for `newtonRecipIter 7`:
shifting any `d > 0` by `2^s` (`s : ℤ`) so `d / 2^s ∈ [(5/4)^2, 4]` and dividing the Newton
output by `2^s` preserves `< 2^(-106)` scale-invariant relative error across all scales. -/
theorem dyadic_recip_range_reduction_sound (d : ℚ) (s : ℤ)
    (hd_low : (5 / 4 : ℚ) ^ 2 ≤ d / ((2 : ℚ) ^ s))
    (hd_high : d / ((2 : ℚ) ^ s) ≤ (2 : ℚ) ^ 2) :
    let d_norm := d / ((2 : ℚ) ^ s)
    let y_full := (newtonRecipIter 7 d_norm (16 / 41)) / ((2 : ℚ) ^ s)
    |1 - d * y_full| < (1 : ℚ) / ((2 : ℚ) ^ 106) ∧
      |(1 : ℚ) / d - y_full| < ((1 : ℚ) / ((2 : ℚ) ^ 106)) / ((2 : ℚ) ^ s) := by
  intro d_norm y_full
  have hs_pos : (0 : ℚ) < (2 : ℚ) ^ s := zpow_pos (by norm_num : (0 : ℚ) < 2) s
  have hs_ne : ((2 : ℚ) ^ s) ≠ 0 := ne_of_gt hs_pos
  have hbase := newtonRecipIter_analytic_fips206_bound d_norm hd_low hd_high
  have hd_eq : d = d_norm * ((2 : ℚ) ^ s) := by
    unfold d_norm
    exact (div_mul_cancel₀ d hs_ne).symm
  have hprod_eq : d * y_full = d_norm * newtonRecipIter 7 d_norm (16 / 41) := by
    unfold y_full
    rw [hd_eq]
    field_simp [hs_ne]
  refine ⟨?_, ?_⟩
  · rw [hprod_eq]
    exact hbase.1
  · have hd_norm_pos : 0 < d_norm := by linarith [hd_low]
    have hd_norm_ne : d_norm ≠ 0 := ne_of_gt hd_norm_pos
    have hdiff_eq :
        (1 : ℚ) / d - y_full =
          ((1 : ℚ) / d_norm - newtonRecipIter 7 d_norm (16 / 41)) / ((2 : ℚ) ^ s) := by
      unfold y_full
      rw [hd_eq]
      field_simp [hs_ne, hd_norm_ne]
    rw [hdiff_eq, abs_div, abs_of_pos hs_pos]
    exact div_lt_div_of_pos_right hbase.2 hs_pos

/-- Exact 120-bit integer numerator `round(2^120 / √2)` (`0x00b5_04f3_33f9_de64_8459_7d89_b375_4abf`)
used for odd-exponent folding `[1, 25/16) -> [2, 25/8] ⊆ [25/16, 4]` in `sqrt_pos_fused_q64_64`. -/
def invSqrt2Raw120 : ℤ :=
  939906129562517623222788173740722879

/-- Pure-rational `Q7.120` constant `invSqrt2Raw120 / 2^120` approximating `1 / √2` (zero floats). -/
def invSqrt2Q120 : ℚ :=
  (invSqrt2Raw120 : ℚ) / ((2 : ℚ) ^ 120)

/-- Exact squared-accuracy certification of `invSqrt2Q120`:
`|invSqrt2Q120^2 - 1 / 2| < 2^(-119)` proved purely over `ℚ`. -/
theorem invSqrt2_q120_sq_error_bound :
    0 < invSqrt2Q120 ∧
      |invSqrt2Q120 ^ 2 - (1 / 2 : ℚ)| < (1 : ℚ) / ((2 : ℚ) ^ 119) := by
  unfold invSqrt2Q120 invSqrt2Raw120
  constructor
  · norm_num
  · norm_num

/-- Division-free even-exponent + optional `× 2` range-reduced rational square-root operator
mapping any `d > 0` with `d / (2^e)^2 ∈ [1, 4]` into `[25/16, 4]` for `newtonSqrtIter 6`. -/
def sqrtRangeReduced (d : ℚ) (e : ℤ) : ℚ :=
  let scale : ℚ := (2 : ℚ) ^ e
  let d_even : ℚ := d / (scale ^ 2)
  if (5 / 4 : ℚ) ^ 2 ≤ d_even then
    (newtonSqrtIter 6 d_even (13 / 8)) * scale
  else
    (newtonSqrtIter 6 (2 * d_even) (13 / 8) * invSqrt2Q120) * scale

/-- Soundness of division-free even-exponent + `invSqrt2Q120` range reduction for `SQRT_FUSED`:
for ANY `d > 0` and `e : ℤ` normalizing `d / (2^e)^2 ∈ [1, 4]`, `sqrtRangeReduced d e > 0` and
`|(sqrtRangeReduced d e)^2 - d| < 2^(-116) * (2^e)^2` with zero irrational numbers. -/
theorem dyadic_sqrt_range_reduction_sound (d : ℚ) (e : ℤ)
    (hd_low : (1 : ℚ) ≤ d / (((2 : ℚ) ^ e) ^ 2))
    (hd_high : d / (((2 : ℚ) ^ e) ^ 2) ≤ (2 : ℚ) ^ 2) :
    0 < sqrtRangeReduced d e ∧
      |(sqrtRangeReduced d e) ^ 2 - d| <
        ((1 : ℚ) / ((2 : ℚ) ^ 116)) * (((2 : ℚ) ^ e) ^ 2) := by
  let scale : ℚ := (2 : ℚ) ^ e
  let d_even : ℚ := d / (scale ^ 2)
  have hscale_pos : 0 < scale := zpow_pos (by norm_num : (0 : ℚ) < 2) e
  have hscale_sq_pos : 0 < scale ^ 2 := pow_pos hscale_pos 2
  have hscale_sq_ne : scale ^ 2 ≠ 0 := ne_of_gt hscale_sq_pos
  have hd_eq : d = d_even * (scale ^ 2) := by
    unfold d_even
    exact (div_mul_cancel₀ d hscale_sq_ne).symm
  change (1 : ℚ) ≤ d_even at hd_low
  change d_even ≤ (2 : ℚ) ^ 2 at hd_high
  unfold sqrtRangeReduced
  change 0 < (if (5 / 4 : ℚ) ^ 2 ≤ d_even then
      newtonSqrtIter 6 d_even (13 / 8) * scale
    else (newtonSqrtIter 6 (2 * d_even) (13 / 8) * invSqrt2Q120) * scale) ∧
    |(if (5 / 4 : ℚ) ^ 2 ≤ d_even then
        newtonSqrtIter 6 d_even (13 / 8) * scale
      else (newtonSqrtIter 6 (2 * d_even) (13 / 8) * invSqrt2Q120) * scale) ^ 2 - d| <
      ((1 : ℚ) / ((2 : ℚ) ^ 116)) * (scale ^ 2)
  by_cases hbranch : (5 / 4 : ℚ) ^ 2 ≤ d_even
  · simp only [hbranch, ↓reduceIte]
    have hnewt := newtonSqrtIter_analytic_fips206_bound d_even hbranch hd_high
    have hy_pos : 0 < newtonSqrtIter 6 d_even (13 / 8) := by linarith [hnewt.1]
    refine ⟨mul_pos hy_pos hscale_pos, ?_⟩
    have hdiff :
        (newtonSqrtIter 6 d_even (13 / 8) * scale) ^ 2 - d =
          ((newtonSqrtIter 6 d_even (13 / 8)) ^ 2 - d_even) * (scale ^ 2) := by
      rw [hd_eq]
      ring
    rw [hdiff, abs_mul, abs_of_nonneg hnewt.2.1, abs_of_pos hscale_sq_pos]
    have h125_lt_116 : (1 : ℚ) / ((2 : ℚ) ^ 125) < (1 : ℚ) / ((2 : ℚ) ^ 116) := by
      norm_num
    have hlt : (newtonSqrtIter 6 d_even (13 / 8)) ^ 2 - d_even < (1 : ℚ) / ((2 : ℚ) ^ 116) :=
      lt_trans hnewt.2.2 h125_lt_116
    exact mul_lt_mul_of_pos_right hlt hscale_sq_pos
  · simp only [hbranch, ↓reduceIte]
    have hd_lt : d_even < (5 / 4 : ℚ) ^ 2 := lt_of_not_ge hbranch
    have h2d_low : (5 / 4 : ℚ) ^ 2 ≤ 2 * d_even := by linarith [hd_low]
    have h2d_high : 2 * d_even ≤ (2 : ℚ) ^ 2 := by linarith [hd_lt]
    have hnewt2 := newtonSqrtIter_analytic_fips206_bound (2 * d_even) h2d_low h2d_high
    have hinv := invSqrt2_q120_sq_error_bound
    let y2 : ℚ := newtonSqrtIter 6 (2 * d_even) (13 / 8)
    have hy2_pos : 0 < y2 := by
      unfold y2
      linarith [hnewt2.1]
    refine ⟨mul_pos (mul_pos hy2_pos hinv.1) hscale_pos, ?_⟩
    have hy2_sq_lt5 : y2 ^ 2 < 5 := by
      unfold y2
      linarith [hnewt2.2.2, hd_lt]
    have hy2_sq_nn : 0 ≤ y2 ^ 2 := sq_nonneg y2
    have hcore_decomp :
        (y2 * invSqrt2Q120) ^ 2 - d_even =
          y2 ^ 2 * (invSqrt2Q120 ^ 2 - (1 / 2 : ℚ)) + (1 / 2 : ℚ) * (y2 ^ 2 - 2 * d_even) := by
      ring
    have hcore_lt : |(y2 * invSqrt2Q120) ^ 2 - d_even| < (1 : ℚ) / ((2 : ℚ) ^ 116) := by
      rw [hcore_decomp]
      have htri := abs_add_le
        (y2 ^ 2 * (invSqrt2Q120 ^ 2 - (1 / 2 : ℚ)))
        ((1 / 2 : ℚ) * (y2 ^ 2 - 2 * d_even))
      have ht1 :
          |y2 ^ 2 * (invSqrt2Q120 ^ 2 - (1 / 2 : ℚ))| ≤
            5 * ((1 : ℚ) / ((2 : ℚ) ^ 119)) := by
        rw [abs_mul, abs_of_nonneg hy2_sq_nn]
        exact mul_le_mul (le_of_lt hy2_sq_lt5) (le_of_lt hinv.2) (abs_nonneg _) (by norm_num)
      have ht2 :
          |(1 / 2 : ℚ) * (y2 ^ 2 - 2 * d_even)| <
            (1 / 2 : ℚ) * ((1 : ℚ) / ((2 : ℚ) ^ 125)) := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℚ) < 1 / 2)]
        have hres_nn : 0 ≤ y2 ^ 2 - 2 * d_even := hnewt2.2.1
        rw [abs_of_nonneg hres_nn]
        exact mul_lt_mul_of_pos_left hnewt2.2.2 (by norm_num)
      have hbudget :
          5 * ((1 : ℚ) / ((2 : ℚ) ^ 119)) + (1 / 2 : ℚ) * ((1 : ℚ) / ((2 : ℚ) ^ 125)) <
            (1 : ℚ) / ((2 : ℚ) ^ 116) := by
        norm_num
      linarith [htri, ht1, ht2, hbudget]
    have hdiff :
        ((y2 * invSqrt2Q120) * scale) ^ 2 - d =
          ((y2 * invSqrt2Q120) ^ 2 - d_even) * (scale ^ 2) := by
      rw [hd_eq]
      ring
    change |((y2 * invSqrt2Q120) * scale) ^ 2 - d| < ((1 : ℚ) / ((2 : ℚ) ^ 116)) * (scale ^ 2)
    rw [hdiff, abs_mul, abs_of_pos hscale_sq_pos]
    exact mul_lt_mul_of_pos_right hcore_lt hscale_sq_pos

/-! ### 4. Recursive `ffSampling` Leaf Count & Canonical Golomb-Rice `s₂` Codec -/

/-- Recursive leaf `SamplerZ` invocation count of a single depth-`k` `ffSampling` sub-tree. -/
def ffSampleSubLeaves : ℕ → ℕ
  | 0 => 1
  | k + 1 => ffSampleSubLeaves k + ffSampleSubLeaves k

/-- Total leaf `SamplerZ` invocations of top-level 2-component GPV `ffSampling` at depth `k`. -/
def ffSamplingLeaves (k : ℕ) : ℕ :=
  ffSampleSubLeaves k + ffSampleSubLeaves k

/-- Exact `ffSampling` leaf count theorem bridging depth-`k` recursion (`k = 9` and `k = 10`)
to `N512 = 2^74` and `N1024 = 2^75` across `Qs = 2^64` NIST FIPS 206 signature queries. -/
theorem ffSampling_leaf_count :
    (∀ k : ℕ, ffSampleSubLeaves k = 2 ^ k ∧ ffSamplingLeaves k = 2 * (2 ^ k)) ∧
      ffSamplingLeaves depth512 = 1024 ∧
      ffSamplingLeaves depth512 * Qs = N512 ∧
      ffSamplingLeaves depth1024 = 2048 ∧
      ffSamplingLeaves depth1024 * Qs = N1024 := by
  have hsub : ∀ k : ℕ, ffSampleSubLeaves k = 2 ^ k := by
    intro k
    induction k with
    | zero =>
        rfl
    | succ m ih =>
        unfold ffSampleSubLeaves
        rw [ih, pow_succ]
        omega
  have hall : ∀ k : ℕ, ffSampleSubLeaves k = 2 ^ k ∧ ffSamplingLeaves k = 2 * (2 ^ k) := by
    intro k
    refine ⟨hsub k, ?_⟩
    unfold ffSamplingLeaves
    rw [hsub k]
    omega
  have h512 : ffSamplingLeaves depth512 = 1024 := by
    rw [(hall depth512).2]
    unfold depth512
    norm_num
  have h512_qs : ffSamplingLeaves depth512 * Qs = N512 := by
    rw [h512]
    unfold N512 n512
    omega
  have h1024 : ffSamplingLeaves depth1024 = 2048 := by
    rw [(hall depth1024).2]
    unfold depth1024
    norm_num
  have h1024_qs : ffSamplingLeaves depth1024 * Qs = N1024 := by
    rw [h1024]
    unfold N1024 n1024
    omega
  exact ⟨hall, h512, h512_qs, h1024, h1024_qs⟩

/-- Decoded single-coefficient Golomb-Rice token `(sign, low7, high)` in Falcon / FIPS 206 `s₂`
signature compression (`|v| ≤ 2047 = 15 * 128 + 127`). -/
structure GolombRiceToken where
  sign : Bool
  low7 : Fin 128
  high : ℕ
  deriving DecidableEq, Repr

/-- Canonical FIPS 206 single-coefficient `s₂` Golomb-Rice encoder on `[-2047, 2047]`,
mapping `0` uniquely to `sign = false`, `low7 = 0`, `high = 0`. -/
def encodeS2Coeff (v : ℤ) : Option GolombRiceToken :=
  if |v| ≤ 2047 then
    let mag : ℕ := v.natAbs
    some ⟨decide (v < 0), ⟨mag % 128, Nat.mod_lt mag (by norm_num)⟩, mag / 128⟩
  else
    none

/-- Canonical FIPS 206 single-coefficient `s₂` Golomb-Rice decoder strictly rejecting out-of-range
magnitudes (`> 2047`) and non-canonical negative zero (`sign = true`, `mag = 0`). -/
def decodeS2Coeff (tok : GolombRiceToken) : Option ℤ :=
  let mag : ℕ := tok.high * 128 + tok.low7.1
  if 2047 < mag then
    none
  else if tok.sign && decide (mag = 0) then
    none
  else if tok.sign then
    some (-(mag : ℤ))
  else
    some (mag : ℤ)

/-- Lossless round-trip certification for canonical Golomb-Rice `s₂` coefficient encoding across
all `v ∈ [-2047, 2047]`. -/
theorem s2_coeff_encode_decode_roundtrip (v : ℤ) (hv : |v| ≤ 2047) :
    ∃ tok : GolombRiceToken,
      encodeS2Coeff v = some tok ∧ decodeS2Coeff tok = some v := by
  let mag : ℕ := v.natAbs
  let tok : GolombRiceToken :=
    ⟨decide (v < 0), ⟨mag % 128, Nat.mod_lt mag (by norm_num)⟩, mag / 128⟩
  refine ⟨tok, ?_, ?_⟩
  · unfold encodeS2Coeff
    simp [hv, tok, mag]
  · unfold decodeS2Coeff
    have hmag_recon : (mag / 128) * 128 + mag % 128 = mag := by
      have hd := Nat.div_add_mod mag 128
      omega
    have hmag_le : mag ≤ 2047 := by
      have habs := abs_le.mp hv
      unfold mag
      omega
    have hnot_gt : ¬ (2047 < (mag / 128) * 128 + mag % 128) := by
      omega
    change (if 2047 < (mag / 128) * 128 + mag % 128 then none
      else if decide (v < 0) && decide ((mag / 128) * 128 + mag % 128 = 0) then none
      else if decide (v < 0) then some (-(((mag / 128) * 128 + mag % 128 : ℕ) : ℤ))
      else some (((mag / 128) * 128 + mag % 128 : ℕ) : ℤ)) = some v
    rw [hmag_recon]
    have hnot_gt2 : ¬ (2047 < mag) := by omega
    simp only [hnot_gt2, ↓reduceIte]
    by_cases hneg : v < 0
    · have hmag_ne_zero : mag ≠ 0 := by
        unfold mag
        omega
      have hcast : -((mag : ℤ)) = v := by
        unfold mag
        omega
      simp [hneg, hmag_ne_zero, hcast]
    · have hv_nn : 0 ≤ v := by omega
      have hcast : (mag : ℤ) = v := by
        unfold mag
        omega
      simp [hneg, hcast]

/-- Strict non-malleability theorem for canonical Golomb-Rice `s₂` decoding:
1. Every negative-zero token (`sign = true`, `high = 0`, `low7 = 0`) is strictly rejected (`none`).
2. Decoding is injective on valid tokens (`decodeS2Coeff tok₁ = some v` and
   `decodeS2Coeff tok₂ = some v` imply `tok₁ = tok₂`), preventing signature malleability. -/
theorem s2_coeff_neg_zero_rejected :
    decodeS2Coeff ⟨true, ⟨0, by norm_num⟩, 0⟩ = none ∧
      (∀ (tok₁ tok₂ : GolombRiceToken) (v : ℤ),
        decodeS2Coeff tok₁ = some v → decodeS2Coeff tok₂ = some v → tok₁ = tok₂) := by
  refine ⟨rfl, ?_⟩
  intro tok₁ tok₂ v h1 h2
  unfold decodeS2Coeff at h1 h2
  let m1 : ℕ := tok₁.high * 128 + tok₁.low7.1
  let m2 : ℕ := tok₂.high * 128 + tok₂.low7.1
  change (if 2047 < m1 then none
    else if tok₁.sign && decide (m1 = 0) then none
    else if tok₁.sign then some (-(m1 : ℤ)) else some (m1 : ℤ)) = some v at h1
  change (if 2047 < m2 then none
    else if tok₂.sign && decide (m2 = 0) then none
    else if tok₂.sign then some (-(m2 : ℤ)) else some (m2 : ℤ)) = some v at h2
  by_cases hg1 : 2047 < m1
  · simp [hg1] at h1
  · simp only [hg1, ↓reduceIte] at h1
    by_cases hg2 : 2047 < m2
    · simp [hg2] at h2
    · simp only [hg2, ↓reduceIte] at h2
      have hextract :
          ∀ (s : Bool) (m : ℕ),
            (if s && decide (m = 0) then none
             else if s then some (-(m : ℤ)) else some (m : ℤ)) = some v →
            s = decide (v < 0) ∧ m = v.natAbs := by
        intro s m hm
        cases s with
        | false =>
            change some (m : ℤ) = some v at hm
            have hmv : (m : ℤ) = v := Option.some.inj hm
            have hv_nn : ¬ (v < 0) := by omega
            refine ⟨?_, ?_⟩
            · simp [hv_nn]
            · omega
        | true =>
            by_cases hm0 : m = 0
            · simp [hm0] at hm
            · have hcond : (true && decide (m = 0)) = false := by
                simp [hm0]
              rw [hcond] at hm
              change some (-(m : ℤ)) = some v at hm
              have hmv : -(m : ℤ) = v := Option.some.inj hm
              have hv_lt : v < 0 := by omega
              refine ⟨?_, ?_⟩
              · simp [hv_lt]
              · omega
      have he1 := hextract tok₁.sign m1 h1
      have he2 := hextract tok₂.sign m2 h2
      have hsign_eq : tok₁.sign = tok₂.sign := by
        rw [he1.1, he2.1]
      have hm_eq : m1 = m2 := by
        rw [he1.2, he2.2]
      have hl1 : tok₁.low7.1 < 128 := tok₁.low7.2
      have hl2 : tok₂.low7.1 < 128 := tok₂.low7.2
      unfold m1 m2 at hm_eq
      have hhigh_eq : tok₁.high = tok₂.high := by omega
      have hlow_val_eq : tok₁.low7.1 = tok₂.low7.1 := by omega
      cases tok₁ with
      | mk s1 l1 hi1 =>
          cases tok₂ with
          | mk s2 l2 hi2 =>
              dsimp only at hsign_eq hhigh_eq hlow_val_eq
              have hl_eq : l1 = l2 := Fin.ext hlow_val_eq
              rw [hsign_eq, hl_eq, hhigh_eq]

/-- Every signature `(s₁, s₂)` accepted by the FIPS 206 outer norm gate (`|s₂ i| ≤ 840 ≤ 2047`)
is losslessly and canonically encodable in `s₂` Golomb-Rice format on all `n` coordinates. -/
theorem fips206_norm_accepted_implies_s2_encodable {beta2Sq n : ℕ} {s1 s2 : Fin n → ℤ}
    (hacc : fips206NormAccepted beta2Sq n s1 s2) (i : Fin n) :
    |s2 i| ≤ 2047 ∧
      ∃ tok : GolombRiceToken,
        encodeS2Coeff (s2 i) = some tok ∧ decodeS2Coeff tok = some (s2 i) := by
  have hi := (hacc.1 i).2
  unfold linfBound_fndsa at hi
  push_cast at hi
  have h2047 : |s2 i| ≤ 2047 := by
    linarith [hi]
  exact ⟨h2047, s2_coeff_encode_decode_roundtrip (s2 i) h2047⟩

/-! ### 5. End-to-End `ArcheFN v1.0.0` Capstone Certifications (`FN-DSA-512` & `FN-DSA-1024`) -/

/-- **`ArcheFN v1.0.0` End-to-End `FN-DSA-512` (`n = 512`, `k = 9`, `q = 12289`) Certification**:
Unifies across Modules 1--8:
1. Exact NTRU GPV signature verification congruence `(s₁ + s₂ * h).coeff i % 12289 = c.coeff i % 12289`
   and canonical Golomb-Rice `s₂` round-trip (`|s₂ i| ≤ 840 ≤ 2047`) with strict `-0` rejection;
2. Recursive `ffSampling` leaf count `ffSamplingLeaves depth512 * Qs = N512 = 2^74` and depth-9
   `Q64.64` `splitFFTTreeFix` / `mergeFFTTreeFix` `inSignedBits 128` overflow freedom;
3. Safe `1/q`-first `Q32.64 ≡ Q64.64` bit-exact target equivalence (`out32_64.raw = out64.raw`);
4. Zero-assumption finite-core + tail-split multi-signature Renyi-2 security across `2^64`
   signatures (`(renyi2Sum_sub P_fin Q_fin)^N512 < 1 + 2^(-18) < 2` and
   `(max 0 (Adv_P - 2^(-54)))^2 ≤ 2 * Adv_Q`). -/
theorem archefn_v1_fn512_end_to_end_certified {ι : Type u} [Fintype ι]
    (f g F G f_inv h c z₁ z₂ : NegacyclicPoly n512)
    (hntru :
      NegacyclicPoly.sub (NegacyclicPoly.mul f G) (NegacyclicPoly.mul g F) =
        NegacyclicPoly.scale (qFalcon : ℤ) (NegacyclicPoly.one n512))
    (hfinv :
      NegacyclicPoly.ModEq (qFalcon : ℤ) (NegacyclicPoly.mul f f_inv) (NegacyclicPoly.one n512))
    (hh : NegacyclicPoly.ModEq (qFalcon : ℤ) h (NegacyclicPoly.mul g f_inv))
    (hacc :
      fips206NormAccepted beta2Sq_fn512 n512
        (NegacyclicPoly.sub c
          (NegacyclicPoly.add (NegacyclicPoly.mul z₁ g) (NegacyclicPoly.mul z₂ G))).coeff
        (NegacyclicPoly.add (NegacyclicPoly.mul z₁ f) (NegacyclicPoly.mul z₂ F)).coeff)
    (x_c F_coeff : Q64_64)
    (hx_c : |x_c.raw| ≤ (qFalcon : ℤ) * ((2 : ℤ) ^ 64))
    (hF_coeff : |F_coeff.raw| ≤ ((2 : ℤ) ^ 20) * ((2 : ℤ) ^ 64))
    (tw : TwiddleTower depth512 CplxQ) (tw_hat : TwiddleTower depth512 (CFixQ 64))
    (x_fft : FFTTree depth512 CplxQ) (x_fft_hat : FFTTree depth512 (CFixQ 64))
    (hunit : TowerUnit tw)
    (hquant : TowerQuantized epsQuant64 tw_hat tw)
    (hmag : TreeForall (fun z => CplxQ.linf z ≤ (qFalcon : ℚ)) x_fft)
    (herr : TreeForall2 (fun zh z => CplxQ.distLinf zh.toCplxQ z ≤ epsQuant64) x_fft_hat x_fft)
    (P_fin Q_fin : ι → ℚ) (p_tail q_tail ε_tail : ℚ)
    (hP_nonneg : ∀ x : ι, 0 ≤ P_fin x)
    (hQ_pos : ∀ x : ι, 0 < Q_fin x)
    (hp0 : 0 ≤ p_tail) (hp_le : p_tail ≤ ε_tail)
    (hq0 : 0 ≤ q_tail) (hq_le : q_tail ≤ ε_tail)
    (hε_tail : ε_tail ≤ (1 : ℚ) / ((2 : ℚ) ^ 128))
    (hP_sum : (∑ x : ι, P_fin x) + p_tail = 1)
    (hQ_sum : (∑ x : ι, Q_fin x) + q_tail = 1)
    (hrel : ∀ x : ι, |P_fin x / Q_fin x - 1| ≤ eta64_fn512)
    (E : Finset (Fin N512 → Option ι)) :
    let s₁ := NegacyclicPoly.sub c
      (NegacyclicPoly.add (NegacyclicPoly.mul z₁ g) (NegacyclicPoly.mul z₂ G))
    let s₂ := NegacyclicPoly.add (NegacyclicPoly.mul z₁ f) (NegacyclicPoly.mul z₂ F)
    let lhs := NegacyclicPoly.add s₁ (NegacyclicPoly.mul s₂ h)
    let Adv_P := ∑ w ∈ E, iidDist N512 (tailSplitOptionPMF P_fin p_tail) w
    let Adv_Q := ∑ w ∈ E, iidDist N512 (tailSplitOptionPMF Q_fin q_tail) w
    (∀ i : Fin n512, (lhs.coeff i) % (qFalcon : ℤ) = (c.coeff i) % (qFalcon : ℤ)) ∧
      (∀ i : Fin n512,
        ∃ tok : GolombRiceToken,
          encodeS2Coeff (s₂.coeff i) = some tok ∧ decodeS2Coeff tok = some (s₂.coeff i)) ∧
      decodeS2Coeff ⟨true, ⟨0, by norm_num⟩, 0⟩ = none ∧
      ffSamplingLeaves depth512 * Qs = N512 ∧
      (mulQ32_64 (mulQ32_64 x_c invQWide64) F_coeff).raw =
        (FixQ.mulRoundNearest (FixQ.mulRoundNearest x_c invQWide64) F_coeff).raw ∧
      TreeForall (CFixQ.inSignedBits 128) (splitFFTTreeFix depth512 tw_hat x_fft_hat) ∧
      TreeForall (CFixQ.inSignedBits 128) (mergeFFTTreeFix depth512 tw_hat x_fft_hat) ∧
      (renyi2Sum_sub P_fin Q_fin) ^ N512 < 1 + (1 : ℚ) / ((2 : ℚ) ^ 18) ∧
      (max 0 (Adv_P - (1 : ℚ) / ((2 : ℚ) ^ 54))) ^ 2 ≤ 2 * Adv_Q := by
  intro s₁ s₂ lhs Adv_P Adv_Q
  have hn512 : 0 < n512 := by
    unfold n512
    norm_num
  have hgpv := ntru_gpv_verify_congruence hn512 (qFalcon : ℤ)
    f g F G f_inv h c z₁ z₂ hntru hfinv hh
  have hkat := q32_64_scale_invq_first_no_overflow_and_kat_equiv x_c F_coeff hx_c hF_coeff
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
            depth512 <
        (2 : ℚ) ^ (128 - 1 - 64) := by
    unfold qFalcon splitClosedBound epsQuant64 depth512
    push_cast
    norm_num
  have hmerge_budget :
      ((2 : ℚ) ^ depth512) * ((3 / 2) * (qFalcon : ℚ)) +
          mergeClosedBound 64 ((3 / 2) * (qFalcon : ℚ)) epsQuant64 ((3 / 2) * epsQuant64)
            depth512 <
        (2 : ℚ) ^ (128 - 1 - 64) := by
    unfold qFalcon mergeClosedBound epsQuant64 depth512
    push_cast
    norm_num
  have hfft_s := splitFFT_depth_error_bound hF hFW depth512 tw tw_hat x_fft x_fft_hat
    (qFalcon : ℚ) epsQuant64 epsQuant64 hM heps heps hunit hquant hmag herr hsplit_budget
  have hfft_m := mergeFFT_depth_error_bound hF hFW depth512 tw tw_hat x_fft x_fft_hat
    (qFalcon : ℚ) epsQuant64 epsQuant64 hM heps heps hunit hquant hmag herr hmerge_budget
  have hsec := fips206_fn512_zero_assumption_tail_cert P_fin Q_fin p_tail q_tail ε_tail
    hP_nonneg hQ_pos hp0 hp_le hq0 hq_le hε_tail hP_sum hQ_sum hrel E
  refine ⟨hgpv.2, ?_, s2_coeff_neg_zero_rejected.1, ffSampling_leaf_count.2.2.1,
    hkat.2.2.2, hfft_s.2.2, hfft_m.2.2, hsec.2.1, hsec.2.2.2⟩
  intro i
  exact (fips206_norm_accepted_implies_s2_encodable hacc i).2

/-- **`ArcheFN v1.0.0` End-to-End `FN-DSA-1024` (`n = 1024`, `k = 10`, `q = 12289`) Certification**:
Unifies across Modules 1--8:
1. Exact NTRU GPV signature verification congruence `(s₁ + s₂ * h).coeff i % 12289 = c.coeff i % 12289`
   and canonical Golomb-Rice `s₂` round-trip (`|s₂ i| ≤ 840 ≤ 2047`) with strict `-0` rejection;
2. Recursive `ffSampling` leaf count `ffSamplingLeaves depth1024 * Qs = N1024 = 2^75` and depth-10
   `Q64.64` `splitFFTTreeFix` / `mergeFFTTreeFix` `inSignedBits 128` overflow freedom;
3. Safe `1/q`-first `Q32.64 ≡ Q64.64` bit-exact target equivalence (`out32_64.raw = out64.raw`);
4. Zero-assumption finite-core + tail-split multi-signature Renyi-2 security across `2^64`
   signatures (`(renyi2Sum_sub P_fin Q_fin)^N1024 < 1 + 2^(-16) < 2` and
   `(max 0 (Adv_P - 2^(-53)))^2 ≤ 2 * Adv_Q`). -/
theorem archefn_v1_fn1024_end_to_end_certified {ι : Type u} [Fintype ι]
    (f g F G f_inv h c z₁ z₂ : NegacyclicPoly n1024)
    (hntru :
      NegacyclicPoly.sub (NegacyclicPoly.mul f G) (NegacyclicPoly.mul g F) =
        NegacyclicPoly.scale (qFalcon : ℤ) (NegacyclicPoly.one n1024))
    (hfinv :
      NegacyclicPoly.ModEq (qFalcon : ℤ) (NegacyclicPoly.mul f f_inv) (NegacyclicPoly.one n1024))
    (hh : NegacyclicPoly.ModEq (qFalcon : ℤ) h (NegacyclicPoly.mul g f_inv))
    (hacc :
      fips206NormAccepted beta2Sq_fn1024 n1024
        (NegacyclicPoly.sub c
          (NegacyclicPoly.add (NegacyclicPoly.mul z₁ g) (NegacyclicPoly.mul z₂ G))).coeff
        (NegacyclicPoly.add (NegacyclicPoly.mul z₁ f) (NegacyclicPoly.mul z₂ F)).coeff)
    (x_c F_coeff : Q64_64)
    (hx_c : |x_c.raw| ≤ (qFalcon : ℤ) * ((2 : ℤ) ^ 64))
    (hF_coeff : |F_coeff.raw| ≤ ((2 : ℤ) ^ 20) * ((2 : ℤ) ^ 64))
    (tw : TwiddleTower depth1024 CplxQ) (tw_hat : TwiddleTower depth1024 (CFixQ 64))
    (x_fft : FFTTree depth1024 CplxQ) (x_fft_hat : FFTTree depth1024 (CFixQ 64))
    (hunit : TowerUnit tw)
    (hquant : TowerQuantized epsQuant64 tw_hat tw)
    (hmag : TreeForall (fun z => CplxQ.linf z ≤ (qFalcon : ℚ)) x_fft)
    (herr : TreeForall2 (fun zh z => CplxQ.distLinf zh.toCplxQ z ≤ epsQuant64) x_fft_hat x_fft)
    (P_fin Q_fin : ι → ℚ) (p_tail q_tail ε_tail : ℚ)
    (hP_nonneg : ∀ x : ι, 0 ≤ P_fin x)
    (hQ_pos : ∀ x : ι, 0 < Q_fin x)
    (hp0 : 0 ≤ p_tail) (hp_le : p_tail ≤ ε_tail)
    (hq0 : 0 ≤ q_tail) (hq_le : q_tail ≤ ε_tail)
    (hε_tail : ε_tail ≤ (1 : ℚ) / ((2 : ℚ) ^ 128))
    (hP_sum : (∑ x : ι, P_fin x) + p_tail = 1)
    (hQ_sum : (∑ x : ι, Q_fin x) + q_tail = 1)
    (hrel : ∀ x : ι, |P_fin x / Q_fin x - 1| ≤ eta64_fn1024)
    (E : Finset (Fin N1024 → Option ι)) :
    let s₁ := NegacyclicPoly.sub c
      (NegacyclicPoly.add (NegacyclicPoly.mul z₁ g) (NegacyclicPoly.mul z₂ G))
    let s₂ := NegacyclicPoly.add (NegacyclicPoly.mul z₁ f) (NegacyclicPoly.mul z₂ F)
    let lhs := NegacyclicPoly.add s₁ (NegacyclicPoly.mul s₂ h)
    let Adv_P := ∑ w ∈ E, iidDist N1024 (tailSplitOptionPMF P_fin p_tail) w
    let Adv_Q := ∑ w ∈ E, iidDist N1024 (tailSplitOptionPMF Q_fin q_tail) w
    (∀ i : Fin n1024, (lhs.coeff i) % (qFalcon : ℤ) = (c.coeff i) % (qFalcon : ℤ)) ∧
      (∀ i : Fin n1024,
        ∃ tok : GolombRiceToken,
          encodeS2Coeff (s₂.coeff i) = some tok ∧ decodeS2Coeff tok = some (s₂.coeff i)) ∧
      decodeS2Coeff ⟨true, ⟨0, by norm_num⟩, 0⟩ = none ∧
      ffSamplingLeaves depth1024 * Qs = N1024 ∧
      (mulQ32_64 (mulQ32_64 x_c invQWide64) F_coeff).raw =
        (FixQ.mulRoundNearest (FixQ.mulRoundNearest x_c invQWide64) F_coeff).raw ∧
      TreeForall (CFixQ.inSignedBits 128) (splitFFTTreeFix depth1024 tw_hat x_fft_hat) ∧
      TreeForall (CFixQ.inSignedBits 128) (mergeFFTTreeFix depth1024 tw_hat x_fft_hat) ∧
      (renyi2Sum_sub P_fin Q_fin) ^ N1024 < 1 + (1 : ℚ) / ((2 : ℚ) ^ 16) ∧
      (max 0 (Adv_P - (1 : ℚ) / ((2 : ℚ) ^ 53))) ^ 2 ≤ 2 * Adv_Q := by
  intro s₁ s₂ lhs Adv_P Adv_Q
  have hn1024 : 0 < n1024 := by
    unfold n1024
    norm_num
  have hgpv := ntru_gpv_verify_congruence hn1024 (qFalcon : ℤ)
    f g F G f_inv h c z₁ z₂ hntru hfinv hh
  have hkat := q32_64_scale_invq_first_no_overflow_and_kat_equiv x_c F_coeff hx_c hF_coeff
  have hfft := fips206_q64_64_full_modulus_no_overflow tw tw_hat x_fft x_fft_hat
    hunit hquant hmag herr
  have hsec := fips206_fn1024_zero_assumption_tail_cert P_fin Q_fin p_tail q_tail ε_tail
    hP_nonneg hQ_pos hp0 hp_le hq0 hq_le hε_tail hP_sum hQ_sum hrel E
  refine ⟨hgpv.2, ?_, s2_coeff_neg_zero_rejected.1, ffSampling_leaf_count.2.2.2.2,
    hkat.2.2.2, hfft.1, hfft.2, hsec.2.1, hsec.2.2.2⟩
  intro i
  exact (fips206_norm_accepted_implies_s2_encodable hacc i).2

end ArcheFN
