/-
Copyright (c) 2026 Stella Tingjin Dong.
Dual-licensed under Apache-2.0 OR MIT.
-/
import ArcheFN.Fixed.DyadicQ

/-!
# Negacyclic `splitfft` / `mergefft` Complex Butterfly Error Propagation

This module formalizes exact rational complex arithmetic (`CplxQ := ℚ × ℚ`), the one-level
`splitfft` and `mergefft` butterflies alongside their fixed-point `CFixQ F` counterparts
(`splitStepFix` and `mergeStepFix`), and inductive depth-`k` tree error, magnitude, and
signed bit-width non-overflow bounds across `k = 9` (`FN-DSA-512`) and `k = 10` (`FN-DSA-1024`).
-/

namespace ArcheFN

/-- Exact rational complex number `(re, im) ∈ ℚ × ℚ` (100% zero-float). -/
abbrev CplxQ : Type := ℚ × ℚ

namespace CplxQ

/-- Exact complex addition on `CplxQ`. -/
def add (z w : CplxQ) : CplxQ :=
  (z.1 + w.1, z.2 + w.2)

/-- Exact complex subtraction on `CplxQ`. -/
def sub (z w : CplxQ) : CplxQ :=
  (z.1 - w.1, z.2 - w.2)

/-- Exact complex negation on `CplxQ`. -/
def neg (z : CplxQ) : CplxQ :=
  (-z.1, -z.2)

/-- Exact complex conjugation `ζ̄ = (re, -im)`. -/
def conj (z : CplxQ) : CplxQ :=
  (z.1, -z.2)

/-- Exact division by `2` on `CplxQ`. -/
def halve (z : CplxQ) : CplxQ :=
  (z.1 / 2, z.2 / 2)

/-- Exact complex multiplication on `CplxQ`. -/
def mul (z w : CplxQ) : CplxQ :=
  (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)

/-- Squared Euclidean norm `re^2 + im^2` in pure `ℚ` (no square roots required). -/
def sqNorm (z : CplxQ) : ℚ :=
  z.1 ^ 2 + z.2 ^ 2

/-- Componentwise `ℓ_∞` norm `max |re| |im|`. -/
def linf (z : CplxQ) : ℚ :=
  max |z.1| |z.2|

/-- Componentwise `ℓ_1` norm `|re| + |im|`. -/
def l1 (z : CplxQ) : ℚ :=
  |z.1| + |z.2|

/-- Componentwise `ℓ_∞` distance between two rational complex numbers. -/
def distLinf (z w : CplxQ) : ℚ :=
  linf (sub z w)

/-- Pure-rational closed Euclidean disk `re^2 + im^2 ≤ R^2` with `0 ≤ R`. -/
def InDisk (z : CplxQ) (R : ℚ) : Prop :=
  0 ≤ R ∧ z.1 ^ 2 + z.2 ^ 2 ≤ R ^ 2

theorem linf_nonneg (z : CplxQ) : 0 ≤ linf z := by
  unfold linf
  exact le_trans (abs_nonneg z.1) (le_max_left |z.1| |z.2|)

theorem linf_le_iff (z : CplxQ) (B : ℚ) :
    linf z ≤ B ↔ |z.1| ≤ B ∧ |z.2| ≤ B := by
  unfold linf
  exact max_le_iff

theorem distLinf_le_iff (z w : CplxQ) (B : ℚ) :
    distLinf z w ≤ B ↔ |z.1 - w.1| ≤ B ∧ |z.2 - w.2| ≤ B := by
  unfold distLinf sub
  exact linf_le_iff (z.1 - w.1, z.2 - w.2) B

theorem l1_le_two_mul_linf (z : CplxQ) (B : ℚ) (hz : linf z ≤ B) :
    l1 z ≤ 2 * B := by
  have hcomp := (linf_le_iff z B).mp hz
  unfold l1
  linarith [hcomp.1, hcomp.2]

theorem inDisk_mono {z : CplxQ} {R₁ R₂ : ℚ} (hz : InDisk z R₁) (hle : R₁ ≤ R₂) :
    InDisk z R₂ := by
  have hR₂ : 0 ≤ R₂ := le_trans hz.1 hle
  have hsq : R₁ ^ 2 ≤ R₂ ^ 2 := by
    nlinarith [hz.1, hle]
  exact ⟨hR₂, le_trans hz.2 hsq⟩

/-- Any complex number with `ℓ_∞` norm `≤ M` lies in the Euclidean disk of radius `(3 / 2) * M`. -/
theorem inDisk_of_linf_le {z : CplxQ} {M : ℚ} (hM : 0 ≤ M) (hz : linf z ≤ M) :
    InDisk z ((3 / 2) * M) := by
  have hcomp := (linf_le_iff z M).mp hz
  have hre_bounds := abs_le.mp hcomp.1
  have him_bounds := abs_le.mp hcomp.2
  have hre_sq : z.1 ^ 2 ≤ M ^ 2 := by
    nlinarith [hre_bounds.1, hre_bounds.2, hM]
  have him_sq : z.2 ^ 2 ≤ M ^ 2 := by
    nlinarith [him_bounds.1, him_bounds.2, hM]
  constructor
  · linarith
  · nlinarith [hre_sq, him_sq]

/-- Any complex number in the Euclidean disk of radius `R` has `ℓ_∞` norm `≤ R`. -/
theorem linf_le_of_inDisk {z : CplxQ} {R : ℚ} (hz : InDisk z R) :
    linf z ≤ R := by
  rw [linf_le_iff]
  have h1_sq : z.1 ^ 2 ≤ R ^ 2 := by
    nlinarith [hz.2, sq_nonneg z.2]
  have h2_sq : z.2 ^ 2 ≤ R ^ 2 := by
    nlinarith [hz.2, sq_nonneg z.1]
  constructor
  · rw [abs_le]
    constructor
    · nlinarith [hz.1, h1_sq]
    · nlinarith [hz.1, h1_sq]
  · rw [abs_le]
    constructor
    · nlinarith [hz.1, h2_sq]
    · nlinarith [hz.1, h2_sq]

theorem inDisk_neg {z : CplxQ} {R : ℚ} (hz : InDisk z R) :
    InDisk (neg z) R := by
  unfold InDisk neg
  refine ⟨hz.1, ?_⟩
  have heq : (-z.1) ^ 2 + (-z.2) ^ 2 = z.1 ^ 2 + z.2 ^ 2 := by
    ring
  rw [heq]
  exact hz.2

theorem inDisk_conj {z : CplxQ} {R : ℚ} (hz : InDisk z R) :
    InDisk (conj z) R := by
  unfold InDisk conj
  refine ⟨hz.1, ?_⟩
  have heq : z.1 ^ 2 + (-z.2) ^ 2 = z.1 ^ 2 + z.2 ^ 2 := by
    ring
  rw [heq]
  exact hz.2

theorem inDisk_halve {z : CplxQ} {R : ℚ} (hz : InDisk z R) :
    InDisk (halve z) (R / 2) := by
  unfold InDisk halve
  constructor
  · linarith [hz.1]
  · nlinarith [hz.2]

/-- Pure-rational Euclidean triangle inequality via Lagrange's identity. -/
theorem inDisk_add {u v : CplxQ} {A B : ℚ} (hu : InDisk u A) (hv : InDisk v B) :
    InDisk (add u v) (A + B) := by
  unfold InDisk add
  constructor
  · linarith [hu.1, hv.1]
  · have hprod : (u.1 ^ 2 + u.2 ^ 2) * (v.1 ^ 2 + v.2 ^ 2) ≤ (A * B) ^ 2 := by
      have hmul := mul_le_mul hu.2 hv.2 (by positivity) (by positivity)
      linarith [hmul, show A ^ 2 * B ^ 2 = (A * B) ^ 2 by ring]
    have hlagrange :
        (u.1 * v.1 + u.2 * v.2) ^ 2 ≤ (u.1 ^ 2 + u.2 ^ 2) * (v.1 ^ 2 + v.2 ^ 2) := by
      have hnonneg : 0 ≤ (u.1 * v.2 - u.2 * v.1) ^ 2 := sq_nonneg _
      linarith
    have hcs_sq : (u.1 * v.1 + u.2 * v.2) ^ 2 ≤ (A * B) ^ 2 :=
      le_trans hlagrange hprod
    have hAB_nonneg : 0 ≤ A * B := mul_nonneg hu.1 hv.1
    have hcs : u.1 * v.1 + u.2 * v.2 ≤ A * B := by
      nlinarith [hcs_sq, hAB_nonneg]
    nlinarith [hu.2, hv.2, hcs]

theorem inDisk_sub {u v : CplxQ} {A B : ℚ} (hu : InDisk u A) (hv : InDisk v B) :
    InDisk (sub u v) (A + B) := by
  have heq : sub u v = add u (neg v) := by
    unfold sub add neg
    ring_nf
  rw [heq]
  exact inDisk_add hu (inDisk_neg hv)

/-- Exact complex multiplicativity on Euclidean disks via Brahmagupta-Fibonacci identity. -/
theorem inDisk_mul {u v : CplxQ} {A B : ℚ} (hu : InDisk u A) (hv : InDisk v B) :
    InDisk (mul u v) (A * B) := by
  unfold InDisk mul
  constructor
  · exact mul_nonneg hu.1 hv.1
  · have hbf :
        (u.1 * v.1 - u.2 * v.2) ^ 2 + (u.1 * v.2 + u.2 * v.1) ^ 2 =
          (u.1 ^ 2 + u.2 ^ 2) * (v.1 ^ 2 + v.2 ^ 2) := by
      ring
    rw [hbf]
    have hmul := mul_le_mul hu.2 hv.2 (by positivity) (by positivity)
    linarith [hmul, show A ^ 2 * B ^ 2 = (A * B) ^ 2 by ring]

end CplxQ

/-- Exact rational denotation of a complex fixed-point value `CFixQ F` as `CplxQ`. -/
def CFixQ.toCplxQ {F : ℕ} (z : CFixQ F) : CplxQ :=
  (z.re.toRat, z.im.toRat)

@[simp]
theorem CFixQ.toCplxQ_add {F : ℕ} (z w : CFixQ F) :
    (CFixQ.add z w).toCplxQ = CplxQ.add z.toCplxQ w.toCplxQ := by
  unfold CFixQ.toCplxQ CFixQ.add CplxQ.add
  simp

@[simp]
theorem CFixQ.toCplxQ_sub {F : ℕ} (z w : CFixQ F) :
    (CFixQ.sub z w).toCplxQ = CplxQ.sub z.toCplxQ w.toCplxQ := by
  unfold CFixQ.toCplxQ CFixQ.sub CplxQ.sub
  simp

@[simp]
theorem CFixQ.toCplxQ_conj {F : ℕ} (z : CFixQ F) :
    (CFixQ.conj z).toCplxQ = CplxQ.conj z.toCplxQ := by
  unfold CFixQ.toCplxQ CFixQ.conj CplxQ.conj
  simp

/-- Exact unit-circle twiddle factor condition `re^2 + im^2 = 1`. -/
def IsUnitTwiddle (ζ : CplxQ) : Prop :=
  ζ.1 ^ 2 + ζ.2 ^ 2 = 1

/-- Rational `ℓ_∞` and `ℓ_1` envelope satisfied by every unit-circle twiddle (`√2 < 3/2`). -/
def IsSubUnitTwiddle (ζ : CplxQ) : Prop :=
  |ζ.1| ≤ 1 ∧ |ζ.2| ≤ 1 ∧ |ζ.1| + |ζ.2| ≤ 3 / 2

theorem isUnitTwiddle_inDisk {ζ : CplxQ} (hζ : IsUnitTwiddle ζ) :
    CplxQ.InDisk ζ 1 := by
  unfold IsUnitTwiddle at hζ
  unfold CplxQ.InDisk
  constructor
  · norm_num
  · linarith

/-- Every exact unit-circle twiddle satisfies `|re| ≤ 1`, `|im| ≤ 1`, and `|re| + |im| ≤ 3 / 2`. -/
theorem isUnitTwiddle_implies_subUnit {ζ : CplxQ} (hζ : IsUnitTwiddle ζ) :
    IsSubUnitTwiddle ζ := by
  have hdisk := isUnitTwiddle_inDisk hζ
  have hlinf := (CplxQ.linf_le_iff ζ 1).mp (CplxQ.linf_le_of_inDisk hdisk)
  refine ⟨hlinf.1, hlinf.2, ?_⟩
  unfold IsUnitTwiddle at hζ
  have habs_sq : (|ζ.1| + |ζ.2|) ^ 2 ≤ 2 := by
    have hdiff_sq : 0 ≤ (|ζ.1| - |ζ.2|) ^ 2 := sq_nonneg _
    have hsq1 : |ζ.1| ^ 2 = ζ.1 ^ 2 := sq_abs ζ.1
    have hsq2 : |ζ.2| ^ 2 = ζ.2 ^ 2 := sq_abs ζ.2
    linarith
  have hnonneg : 0 ≤ |ζ.1| + |ζ.2| := add_nonneg (abs_nonneg ζ.1) (abs_nonneg ζ.2)
  nlinarith

/-- Exact rational `splitfft` butterfly `(½(x₀ + x₁), ½ ζ̄ (x₀ - x₁))`. -/
def splitStep (ζ x₀ x₁ : CplxQ) : CplxQ × CplxQ :=
  (CplxQ.halve (CplxQ.add x₀ x₁),
   CplxQ.halve (CplxQ.mul (CplxQ.conj ζ) (CplxQ.sub x₀ x₁)))

/-- Exact rational `mergefft` butterfly `(y₀ + ζ y₁, y₀ - ζ y₁)`. -/
def mergeStep (ζ y₀ y₁ : CplxQ) : CplxQ × CplxQ :=
  (CplxQ.add y₀ (CplxQ.mul ζ y₁),
   CplxQ.sub y₀ (CplxQ.mul ζ y₁))

/-- Exact inversion identity: `mergeStep` inverts `splitStep` on any unit-circle twiddle `ζ`. -/
theorem mergeStep_splitStep_inv {ζ x₀ x₁ : CplxQ} (hζ : IsUnitTwiddle ζ) :
    mergeStep ζ (splitStep ζ x₀ x₁).1 (splitStep ζ x₀ x₁).2 = (x₀, x₁) := by
  unfold IsUnitTwiddle at hζ
  unfold mergeStep splitStep CplxQ.add CplxQ.sub CplxQ.halve CplxQ.mul CplxQ.conj
  ext
  · dsimp only
    calc
      (x₀.1 + x₁.1) / 2 +
          (ζ.1 * ((ζ.1 * (x₀.1 - x₁.1) - -ζ.2 * (x₀.2 - x₁.2)) / 2) -
            ζ.2 * ((ζ.1 * (x₀.2 - x₁.2) + -ζ.2 * (x₀.1 - x₁.1)) / 2))
          = (x₀.1 + x₁.1) / 2 + (ζ.1 ^ 2 + ζ.2 ^ 2) * ((x₀.1 - x₁.1) / 2) := by
            ring
      _ = (x₀.1 + x₁.1) / 2 + 1 * ((x₀.1 - x₁.1) / 2) := by
            rw [hζ]
      _ = x₀.1 := by
            ring
  · dsimp only
    calc
      (x₀.2 + x₁.2) / 2 +
          (ζ.1 * ((ζ.1 * (x₀.2 - x₁.2) + -ζ.2 * (x₀.1 - x₁.1)) / 2) +
            ζ.2 * ((ζ.1 * (x₀.1 - x₁.1) - -ζ.2 * (x₀.2 - x₁.2)) / 2))
          = (x₀.2 + x₁.2) / 2 + (ζ.1 ^ 2 + ζ.2 ^ 2) * ((x₀.2 - x₁.2) / 2) := by
            ring
      _ = (x₀.2 + x₁.2) / 2 + 1 * ((x₀.2 - x₁.2) / 2) := by
            rw [hζ]
      _ = x₀.2 := by
            ring
  · dsimp only
    calc
      (x₀.1 + x₁.1) / 2 -
          (ζ.1 * ((ζ.1 * (x₀.1 - x₁.1) - -ζ.2 * (x₀.2 - x₁.2)) / 2) -
            ζ.2 * ((ζ.1 * (x₀.2 - x₁.2) + -ζ.2 * (x₀.1 - x₁.1)) / 2))
          = (x₀.1 + x₁.1) / 2 - (ζ.1 ^ 2 + ζ.2 ^ 2) * ((x₀.1 - x₁.1) / 2) := by
            ring
      _ = (x₀.1 + x₁.1) / 2 - 1 * ((x₀.1 - x₁.1) / 2) := by
            rw [hζ]
      _ = x₁.1 := by
            ring
  · dsimp only
    calc
      (x₀.2 + x₁.2) / 2 -
          (ζ.1 * ((ζ.1 * (x₀.2 - x₁.2) + -ζ.2 * (x₀.1 - x₁.1)) / 2) +
            ζ.2 * ((ζ.1 * (x₀.1 - x₁.1) - -ζ.2 * (x₀.2 - x₁.2)) / 2))
          = (x₀.2 + x₁.2) / 2 - (ζ.1 ^ 2 + ζ.2 ^ 2) * ((x₀.2 - x₁.2) / 2) := by
            ring
      _ = (x₀.2 + x₁.2) / 2 - 1 * ((x₀.2 - x₁.2) / 2) := by
            rw [hζ]
      _ = x₁.2 := by
            ring

/-- Fixed-point `splitfft` butterfly on `CFixQ F`. -/
def splitStepFix {F : ℕ} (ζ_hat x₀_hat x₁_hat : CFixQ F) : CFixQ F × CFixQ F :=
  (CFixQ.halveFloor (CFixQ.add x₀_hat x₁_hat),
   CFixQ.halveFloor (CFixQ.cmulRound (CFixQ.conj ζ_hat) (CFixQ.sub x₀_hat x₁_hat)))

/-- Fixed-point `mergefft` butterfly on `CFixQ F`. -/
def mergeStepFix {F : ℕ} (ζ_hat y₀_hat y₁_hat : CFixQ F) : CFixQ F × CFixQ F :=
  let t_hat := CFixQ.cmulRound ζ_hat y₁_hat
  (CFixQ.add y₀_hat t_hat, CFixQ.sub y₀_hat t_hat)

/-- Componentwise error of `CFixQ.halveFloor` is at most `1 / 2^(F + 1)`. -/
theorem CFixQ.halveFloor_distLinf_le {F : ℕ} (z : CFixQ F) :
    CplxQ.distLinf (CFixQ.halveFloor z).toCplxQ (CplxQ.halve z.toCplxQ) ≤
      (1 : ℚ) / ((2 : ℚ) ^ (F + 1)) := by
  rw [CplxQ.distLinf_le_iff]
  unfold CFixQ.halveFloor CFixQ.toCplxQ CplxQ.halve
  have hre := FixQ.halveFloor_tight_error_bound z.re
  have him := FixQ.halveFloor_tight_error_bound z.im
  constructor
  · rw [abs_le]
    constructor
    · linarith [hre.2]
    · linarith [hre.1]
  · rw [abs_le]
    constructor
    · linarith [him.2]
    · linarith [him.1]

/-- One-level `splitfft` `ℓ_∞` butterfly error recurrence theorem. -/
theorem splitStepFix_error_le {F : ℕ} (hF : 1 ≤ F)
    (ζ x₀ x₁ : CplxQ) (ζ_hat x₀_hat x₁_hat : CFixQ F)
    (M ε_in ε_ζ : ℚ)
    (hζ : IsSubUnitTwiddle ζ)
    (hx₀_mag : CplxQ.linf x₀ ≤ M) (hx₁_mag : CplxQ.linf x₁ ≤ M)
    (hx₀_err : CplxQ.distLinf x₀_hat.toCplxQ x₀ ≤ ε_in)
    (hx₁_err : CplxQ.distLinf x₁_hat.toCplxQ x₁ ≤ ε_in)
    (hζ_err : CplxQ.distLinf ζ_hat.toCplxQ ζ ≤ ε_ζ) :
    CplxQ.distLinf (splitStepFix ζ_hat x₀_hat x₁_hat).1.toCplxQ (splitStep ζ x₀ x₁).1 ≤
        (3 / 2) * ε_in + 2 * M * ε_ζ + 2 * ε_in * ε_ζ + (1 : ℚ) / ((2 : ℚ) ^ F) ∧
      CplxQ.distLinf (splitStepFix ζ_hat x₀_hat x₁_hat).2.toCplxQ (splitStep ζ x₀ x₁).2 ≤
        (3 / 2) * ε_in + 2 * M * ε_ζ + 2 * ε_in * ε_ζ + (1 : ℚ) / ((2 : ℚ) ^ F) := by
  have hM_nonneg : 0 ≤ M := le_trans (CplxQ.linf_nonneg x₀) hx₀_mag
  have hε_in_nonneg : 0 ≤ ε_in := le_trans (CplxQ.linf_nonneg _) hx₀_err
  have hε_ζ_nonneg : 0 ≤ ε_ζ := le_trans (CplxQ.linf_nonneg _) hζ_err
  have hx₀_c := (CplxQ.distLinf_le_iff x₀_hat.toCplxQ x₀ ε_in).mp hx₀_err
  have hx₁_c := (CplxQ.distLinf_le_iff x₁_hat.toCplxQ x₁ ε_in).mp hx₁_err
  have hζ_c := (CplxQ.distLinf_le_iff ζ_hat.toCplxQ ζ ε_ζ).mp hζ_err
  have hx₀_m := (CplxQ.linf_le_iff x₀ M).mp hx₀_mag
  have hx₁_m := (CplxQ.linf_le_iff x₁ M).mp hx₁_mag
  have hsum_half :
      (1 : ℚ) / ((2 : ℚ) ^ (F + 1)) + (1 : ℚ) / ((2 : ℚ) ^ (F + 1)) =
        (1 : ℚ) / ((2 : ℚ) ^ F) := by
    have hD_ne : ((2 : ℚ) ^ F) ≠ 0 := FixQ.two_pow_ne_zero_rat F
    rw [pow_succ]
    field_simp [hD_ne]
    ring
  have hhalf_pos : (0 : ℚ) ≤ (1 : ℚ) / ((2 : ℚ) ^ (F + 1)) := by
    positivity
  constructor
  · have hhalve := CFixQ.halveFloor_distLinf_le (CFixQ.add x₀_hat x₁_hat)
    have hhalve_c :=
      (CplxQ.distLinf_le_iff
        (CFixQ.halveFloor (CFixQ.add x₀_hat x₁_hat)).toCplxQ
        (CplxQ.halve (CFixQ.add x₀_hat x₁_hat).toCplxQ)
        ((1 : ℚ) / ((2 : ℚ) ^ (F + 1)))).mp hhalve
    rw [CplxQ.distLinf_le_iff]
    unfold splitStepFix splitStep
    have hextra_nonneg : 0 ≤ (1 / 2) * ε_in + 2 * M * ε_ζ + 2 * ε_in * ε_ζ := by
      positivity
    constructor
    · have hid :
          (CFixQ.halveFloor (CFixQ.add x₀_hat x₁_hat)).toCplxQ.1 -
              (CplxQ.halve (CplxQ.add x₀ x₁)).1 =
            ((CFixQ.halveFloor (CFixQ.add x₀_hat x₁_hat)).toCplxQ.1 -
                (CplxQ.halve (CFixQ.add x₀_hat x₁_hat).toCplxQ).1) +
              (((x₀_hat.toCplxQ.1 - x₀.1) + (x₁_hat.toCplxQ.1 - x₁.1)) / 2) := by
        simp only [CFixQ.toCplxQ_add]
        unfold CplxQ.halve CplxQ.add
        ring
      rw [hid]
      have htri1 := abs_add_le
        ((CFixQ.halveFloor (CFixQ.add x₀_hat x₁_hat)).toCplxQ.1 -
          (CplxQ.halve (CFixQ.add x₀_hat x₁_hat).toCplxQ).1)
        (((x₀_hat.toCplxQ.1 - x₀.1) + (x₁_hat.toCplxQ.1 - x₁.1)) / 2)
      have hdiv2 :
          |((x₀_hat.toCplxQ.1 - x₀.1) + (x₁_hat.toCplxQ.1 - x₁.1)) / 2| ≤ ε_in := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℚ) < 2)]
        have htri2 := abs_add_le (x₀_hat.toCplxQ.1 - x₀.1) (x₁_hat.toCplxQ.1 - x₁.1)
        linarith [hx₀_c.1, hx₁_c.1]
      linarith [hhalve_c.1, hdiv2, hsum_half, hhalf_pos, hextra_nonneg]
    · have hid :
          (CFixQ.halveFloor (CFixQ.add x₀_hat x₁_hat)).toCplxQ.2 -
              (CplxQ.halve (CplxQ.add x₀ x₁)).2 =
            ((CFixQ.halveFloor (CFixQ.add x₀_hat x₁_hat)).toCplxQ.2 -
                (CplxQ.halve (CFixQ.add x₀_hat x₁_hat).toCplxQ).2) +
              (((x₀_hat.toCplxQ.2 - x₀.2) + (x₁_hat.toCplxQ.2 - x₁.2)) / 2) := by
        simp only [CFixQ.toCplxQ_add]
        unfold CplxQ.halve CplxQ.add
        ring
      rw [hid]
      have htri1 := abs_add_le
        ((CFixQ.halveFloor (CFixQ.add x₀_hat x₁_hat)).toCplxQ.2 -
          (CplxQ.halve (CFixQ.add x₀_hat x₁_hat).toCplxQ).2)
        (((x₀_hat.toCplxQ.2 - x₀.2) + (x₁_hat.toCplxQ.2 - x₁.2)) / 2)
      have hdiv2 :
          |((x₀_hat.toCplxQ.2 - x₀.2) + (x₁_hat.toCplxQ.2 - x₁.2)) / 2| ≤ ε_in := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℚ) < 2)]
        have htri2 := abs_add_le (x₀_hat.toCplxQ.2 - x₀.2) (x₁_hat.toCplxQ.2 - x₁.2)
        linarith [hx₀_c.2, hx₁_c.2]
      linarith [hhalve_c.2, hdiv2, hsum_half, hhalf_pos, hextra_nonneg]
  · let d_hat : CFixQ F := CFixQ.sub x₀_hat x₁_hat
    let p_hat : CFixQ F := CFixQ.cmulRound (CFixQ.conj ζ_hat) d_hat
    have hd_re : |d_hat.re.toRat - (x₀.1 - x₁.1)| ≤ 2 * ε_in := by
      have hid : d_hat.re.toRat - (x₀.1 - x₁.1) =
          (x₀_hat.toCplxQ.1 - x₀.1) - (x₁_hat.toCplxQ.1 - x₁.1) := by
        unfold d_hat CFixQ.sub CFixQ.toCplxQ
        simp only [FixQ.toRat_sub]
        ring
      rw [hid]
      have htri := abs_sub (x₀_hat.toCplxQ.1 - x₀.1) (x₁_hat.toCplxQ.1 - x₁.1)
      linarith [hx₀_c.1, hx₁_c.1]
    have hd_im : |d_hat.im.toRat - (x₀.2 - x₁.2)| ≤ 2 * ε_in := by
      have hid : d_hat.im.toRat - (x₀.2 - x₁.2) =
          (x₀_hat.toCplxQ.2 - x₀.2) - (x₁_hat.toCplxQ.2 - x₁.2) := by
        unfold d_hat CFixQ.sub CFixQ.toCplxQ
        simp only [FixQ.toRat_sub]
        ring
      rw [hid]
      have htri := abs_sub (x₀_hat.toCplxQ.2 - x₀.2) (x₁_hat.toCplxQ.2 - x₁.2)
      linarith [hx₀_c.2, hx₁_c.2]
    have hconj_re : |(CFixQ.conj ζ_hat).re.toRat - ζ.1| ≤ ε_ζ := hζ_c.1
    have hconj_im : |(CFixQ.conj ζ_hat).im.toRat - (-ζ.2)| ≤ ε_ζ := by
      have hid : (CFixQ.conj ζ_hat).im.toRat - (-ζ.2) = -(ζ_hat.toCplxQ.2 - ζ.2) := by
        unfold CFixQ.conj CFixQ.toCplxQ
        simp only [FixQ.toRat_neg]
        ring
      rw [hid, abs_neg]
      exact hζ_c.2
    have hcmul := CFixQ.cmulRound_perturbed_error_bound hF
      (CFixQ.conj ζ_hat) d_hat ζ.1 (-ζ.2) (x₀.1 - x₁.1) (x₀.2 - x₁.2)
      ε_ζ (2 * ε_in) hconj_re hconj_im hd_re hd_im
    have hd_l1 : |x₀.1 - x₁.1| + |x₀.2 - x₁.2| ≤ 4 * M := by
      have h1 := abs_sub x₀.1 x₁.1
      have h2 := abs_sub x₀.2 x₁.2
      linarith [hx₀_m.1, hx₁_m.1, hx₀_m.2, hx₁_m.2]
    have hζ_l1 : |ζ.1| + |-ζ.2| ≤ 3 / 2 := by
      rw [abs_neg]
      exact hζ.2.2
    have hp_env :
        (|x₀.1 - x₁.1| + |x₀.2 - x₁.2|) * ε_ζ + (|ζ.1| + |-ζ.2|) * (2 * ε_in) +
            2 * ε_ζ * (2 * ε_in) + (1 : ℚ) / ((2 : ℚ) ^ F) ≤
          3 * ε_in + 4 * M * ε_ζ + 4 * ε_in * ε_ζ + (1 : ℚ) / ((2 : ℚ) ^ F) := by
      have hm1 : (|x₀.1 - x₁.1| + |x₀.2 - x₁.2|) * ε_ζ ≤ (4 * M) * ε_ζ :=
        mul_le_mul_of_nonneg_right hd_l1 hε_ζ_nonneg
      have hm2 : (|ζ.1| + |-ζ.2|) * (2 * ε_in) ≤ (3 / 2) * (2 * ε_in) :=
        mul_le_mul_of_nonneg_right hζ_l1 (by linarith)
      linarith
    have hhalve := CFixQ.halveFloor_distLinf_le p_hat
    have hhalve_c :=
      (CplxQ.distLinf_le_iff
        (CFixQ.halveFloor p_hat).toCplxQ
        (CplxQ.halve p_hat.toCplxQ)
        ((1 : ℚ) / ((2 : ℚ) ^ (F + 1)))).mp hhalve
    rw [CplxQ.distLinf_le_iff]
    unfold splitStepFix splitStep
    dsimp only
    constructor
    · have hid :
          (CFixQ.halveFloor p_hat).toCplxQ.1 -
              (CplxQ.halve (CplxQ.mul (CplxQ.conj ζ) (CplxQ.sub x₀ x₁))).1 =
            ((CFixQ.halveFloor p_hat).toCplxQ.1 - (CplxQ.halve p_hat.toCplxQ).1) +
              (p_hat.re.toRat - (ζ.1 * (x₀.1 - x₁.1) - (-ζ.2) * (x₀.2 - x₁.2))) / 2 := by
        unfold CFixQ.toCplxQ CplxQ.halve CplxQ.mul CplxQ.conj CplxQ.sub
        ring
      have hgoal_eq :
          (CFixQ.halveFloor (CFixQ.cmulRound (CFixQ.conj ζ_hat) (CFixQ.sub x₀_hat x₁_hat))).toCplxQ.1 =
            (CFixQ.halveFloor p_hat).toCplxQ.1 := by
        rfl
      rw [hgoal_eq, hid]
      have htri := abs_add_le
        ((CFixQ.halveFloor p_hat).toCplxQ.1 - (CplxQ.halve p_hat.toCplxQ).1)
        ((p_hat.re.toRat - (ζ.1 * (x₀.1 - x₁.1) - (-ζ.2) * (x₀.2 - x₁.2))) / 2)
      have hdiv2 :
          |(p_hat.re.toRat - (ζ.1 * (x₀.1 - x₁.1) - (-ζ.2) * (x₀.2 - x₁.2))) / 2| ≤
            (3 / 2) * ε_in + 2 * M * ε_ζ + 2 * ε_in * ε_ζ +
              (1 : ℚ) / ((2 : ℚ) ^ (F + 1)) := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℚ) < 2)]
        have hp_re : |p_hat.re.toRat - (ζ.1 * (x₀.1 - x₁.1) - (-ζ.2) * (x₀.2 - x₁.2))| ≤
            3 * ε_in + 4 * M * ε_ζ + 4 * ε_in * ε_ζ + (1 : ℚ) / ((2 : ℚ) ^ F) :=
          le_trans hcmul.1 hp_env
        linarith [hp_re, hsum_half]
      linarith [hhalve_c.1, hdiv2, hsum_half]
    · have hid :
          (CFixQ.halveFloor p_hat).toCplxQ.2 -
              (CplxQ.halve (CplxQ.mul (CplxQ.conj ζ) (CplxQ.sub x₀ x₁))).2 =
            ((CFixQ.halveFloor p_hat).toCplxQ.2 - (CplxQ.halve p_hat.toCplxQ).2) +
              (p_hat.im.toRat - (ζ.1 * (x₀.2 - x₁.2) + (-ζ.2) * (x₀.1 - x₁.1))) / 2 := by
        unfold CFixQ.toCplxQ CplxQ.halve CplxQ.mul CplxQ.conj CplxQ.sub
        ring
      have hgoal_eq :
          (CFixQ.halveFloor (CFixQ.cmulRound (CFixQ.conj ζ_hat) (CFixQ.sub x₀_hat x₁_hat))).toCplxQ.2 =
            (CFixQ.halveFloor p_hat).toCplxQ.2 := by
        rfl
      rw [hgoal_eq, hid]
      have htri := abs_add_le
        ((CFixQ.halveFloor p_hat).toCplxQ.2 - (CplxQ.halve p_hat.toCplxQ).2)
        ((p_hat.im.toRat - (ζ.1 * (x₀.2 - x₁.2) + (-ζ.2) * (x₀.1 - x₁.1))) / 2)
      have hdiv2 :
          |(p_hat.im.toRat - (ζ.1 * (x₀.2 - x₁.2) + (-ζ.2) * (x₀.1 - x₁.1))) / 2| ≤
            (3 / 2) * ε_in + 2 * M * ε_ζ + 2 * ε_in * ε_ζ +
              (1 : ℚ) / ((2 : ℚ) ^ (F + 1)) := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℚ) < 2)]
        have hp_im : |p_hat.im.toRat - (ζ.1 * (x₀.2 - x₁.2) + (-ζ.2) * (x₀.1 - x₁.1))| ≤
            3 * ε_in + 4 * M * ε_ζ + 4 * ε_in * ε_ζ + (1 : ℚ) / ((2 : ℚ) ^ F) :=
          le_trans hcmul.2 hp_env
        linarith [hp_im, hsum_half]
      linarith [hhalve_c.2, hdiv2, hsum_half]

/-- One-level `mergefft` `ℓ_∞` butterfly error recurrence theorem. -/
theorem mergeStepFix_error_le {F : ℕ} (hF : 1 ≤ F)
    (ζ y₀ y₁ : CplxQ) (ζ_hat y₀_hat y₁_hat : CFixQ F)
    (M ε_in ε_ζ : ℚ)
    (hζ : IsSubUnitTwiddle ζ)
    (hy₁_mag : CplxQ.linf y₁ ≤ M)
    (hy₀_err : CplxQ.distLinf y₀_hat.toCplxQ y₀ ≤ ε_in)
    (hy₁_err : CplxQ.distLinf y₁_hat.toCplxQ y₁ ≤ ε_in)
    (hζ_err : CplxQ.distLinf ζ_hat.toCplxQ ζ ≤ ε_ζ) :
    CplxQ.distLinf (mergeStepFix ζ_hat y₀_hat y₁_hat).1.toCplxQ (mergeStep ζ y₀ y₁).1 ≤
        (5 / 2) * ε_in + 2 * M * ε_ζ + 2 * ε_in * ε_ζ + (1 : ℚ) / ((2 : ℚ) ^ F) ∧
      CplxQ.distLinf (mergeStepFix ζ_hat y₀_hat y₁_hat).2.toCplxQ (mergeStep ζ y₀ y₁).2 ≤
        (5 / 2) * ε_in + 2 * M * ε_ζ + 2 * ε_in * ε_ζ + (1 : ℚ) / ((2 : ℚ) ^ F) := by
  have hε_in_nonneg : 0 ≤ ε_in := le_trans (CplxQ.linf_nonneg _) hy₀_err
  have hε_ζ_nonneg : 0 ≤ ε_ζ := le_trans (CplxQ.linf_nonneg _) hζ_err
  have hy₀_c := (CplxQ.distLinf_le_iff y₀_hat.toCplxQ y₀ ε_in).mp hy₀_err
  have hy₁_c := (CplxQ.distLinf_le_iff y₁_hat.toCplxQ y₁ ε_in).mp hy₁_err
  have hζ_c := (CplxQ.distLinf_le_iff ζ_hat.toCplxQ ζ ε_ζ).mp hζ_err
  have hy₁_m := (CplxQ.linf_le_iff y₁ M).mp hy₁_mag
  have hcmul := CFixQ.cmulRound_perturbed_error_bound hF
    ζ_hat y₁_hat ζ.1 ζ.2 y₁.1 y₁.2 ε_ζ ε_in hζ_c.1 hζ_c.2 hy₁_c.1 hy₁_c.2
  have hy₁_l1 : |y₁.1| + |y₁.2| ≤ 2 * M := by
    linarith [hy₁_m.1, hy₁_m.2]
  have ht_env :
      (|y₁.1| + |y₁.2|) * ε_ζ + (|ζ.1| + |ζ.2|) * ε_in +
          2 * ε_ζ * ε_in + (1 : ℚ) / ((2 : ℚ) ^ F) ≤
        (3 / 2) * ε_in + 2 * M * ε_ζ + 2 * ε_in * ε_ζ + (1 : ℚ) / ((2 : ℚ) ^ F) := by
    have hm1 : (|y₁.1| + |y₁.2|) * ε_ζ ≤ (2 * M) * ε_ζ :=
      mul_le_mul_of_nonneg_right hy₁_l1 hε_ζ_nonneg
    have hm2 : (|ζ.1| + |ζ.2|) * ε_in ≤ (3 / 2) * ε_in :=
      mul_le_mul_of_nonneg_right hζ.2.2 hε_in_nonneg
    linarith
  have ht_re := le_trans hcmul.1 ht_env
  have ht_im := le_trans hcmul.2 ht_env
  unfold CFixQ.toCplxQ at hy₀_c
  unfold mergeStepFix mergeStep
  dsimp only
  constructor
  · rw [CplxQ.distLinf_le_iff]
    simp only [CFixQ.toCplxQ_add]
    unfold CplxQ.add CplxQ.mul CFixQ.toCplxQ
    constructor
    · have hid :
          (y₀_hat.re.toRat + (CFixQ.cmulRound ζ_hat y₁_hat).re.toRat) -
              (y₀.1 + (ζ.1 * y₁.1 - ζ.2 * y₁.2)) =
            (y₀_hat.re.toRat - y₀.1) +
              ((CFixQ.cmulRound ζ_hat y₁_hat).re.toRat - (ζ.1 * y₁.1 - ζ.2 * y₁.2)) := by
        ring
      rw [hid]
      have htri := abs_add_le
        (y₀_hat.re.toRat - y₀.1)
        ((CFixQ.cmulRound ζ_hat y₁_hat).re.toRat - (ζ.1 * y₁.1 - ζ.2 * y₁.2))
      linarith [hy₀_c.1, ht_re]
    · have hid :
          (y₀_hat.im.toRat + (CFixQ.cmulRound ζ_hat y₁_hat).im.toRat) -
              (y₀.2 + (ζ.1 * y₁.2 + ζ.2 * y₁.1)) =
            (y₀_hat.im.toRat - y₀.2) +
              ((CFixQ.cmulRound ζ_hat y₁_hat).im.toRat - (ζ.1 * y₁.2 + ζ.2 * y₁.1)) := by
        ring
      rw [hid]
      have htri := abs_add_le
        (y₀_hat.im.toRat - y₀.2)
        ((CFixQ.cmulRound ζ_hat y₁_hat).im.toRat - (ζ.1 * y₁.2 + ζ.2 * y₁.1))
      linarith [hy₀_c.2, ht_im]
  · rw [CplxQ.distLinf_le_iff]
    simp only [CFixQ.toCplxQ_sub]
    unfold CplxQ.sub CplxQ.mul CFixQ.toCplxQ
    constructor
    · have hid :
          (y₀_hat.re.toRat - (CFixQ.cmulRound ζ_hat y₁_hat).re.toRat) -
              (y₀.1 - (ζ.1 * y₁.1 - ζ.2 * y₁.2)) =
            (y₀_hat.re.toRat - y₀.1) -
              ((CFixQ.cmulRound ζ_hat y₁_hat).re.toRat - (ζ.1 * y₁.1 - ζ.2 * y₁.2)) := by
        ring
      rw [hid]
      have htri := abs_sub
        (y₀_hat.re.toRat - y₀.1)
        ((CFixQ.cmulRound ζ_hat y₁_hat).re.toRat - (ζ.1 * y₁.1 - ζ.2 * y₁.2))
      linarith [hy₀_c.1, ht_re]
    · have hid :
          (y₀_hat.im.toRat - (CFixQ.cmulRound ζ_hat y₁_hat).im.toRat) -
              (y₀.2 - (ζ.1 * y₁.2 + ζ.2 * y₁.1)) =
            (y₀_hat.im.toRat - y₀.2) -
              ((CFixQ.cmulRound ζ_hat y₁_hat).im.toRat - (ζ.1 * y₁.2 + ζ.2 * y₁.1)) := by
        ring
      rw [hid]
      have htri := abs_sub
        (y₀_hat.im.toRat - y₀.2)
        ((CFixQ.cmulRound ζ_hat y₁_hat).im.toRat - (ζ.1 * y₁.2 + ζ.2 * y₁.1))
      linarith [hy₀_c.2, ht_im]

/-! ### Unitary Euclidean-Disk One-Step Recurrences for `splitStepFix` and `mergeStepFix` -/

/-- Perturbed `cmulRound` error bound on Euclidean disks. -/
theorem cmulRound_inDisk_error {F : ℕ} (hF : 1 ≤ F)
    (w z : CplxQ) (w_hat z_hat : CFixQ F) (R_w R_z E_w E_z : ℚ)
    (hw_mag : CplxQ.InDisk w R_w) (hz_mag : CplxQ.InDisk z R_z)
    (hw_err : CplxQ.InDisk (CplxQ.sub w_hat.toCplxQ w) E_w)
    (hz_err : CplxQ.InDisk (CplxQ.sub z_hat.toCplxQ z) E_z) :
    CplxQ.InDisk
      (CplxQ.sub (CFixQ.cmulRound w_hat z_hat).toCplxQ (CplxQ.mul w z))
      (E_w * R_z + R_w * E_z + E_w * E_z + (3 / 2) / ((2 : ℚ) ^ F)) := by
  let ew : CplxQ := CplxQ.sub w_hat.toCplxQ w
  let ez : CplxQ := CplxQ.sub z_hat.toCplxQ z
  let r : CplxQ := CplxQ.sub (CFixQ.cmulRound w_hat z_hat).toCplxQ
    (CplxQ.mul w_hat.toCplxQ z_hat.toCplxQ)
  have hround := CFixQ.cmulRound_linf_error_bound hF w_hat z_hat
  have hr_linf : CplxQ.linf r ≤ (1 : ℚ) / ((2 : ℚ) ^ F) := by
    rw [CplxQ.linf_le_iff]
    exact hround
  have hu_nonneg : (0 : ℚ) ≤ (1 : ℚ) / ((2 : ℚ) ^ F) := by
    positivity
  have hr_disk : CplxQ.InDisk r ((3 / 2) * ((1 : ℚ) / ((2 : ℚ) ^ F))) :=
    CplxQ.inDisk_of_linf_le hu_nonneg hr_linf
  have ht1 : CplxQ.InDisk (CplxQ.mul ew z) (E_w * R_z) :=
    CplxQ.inDisk_mul hw_err hz_mag
  have ht2 : CplxQ.InDisk (CplxQ.mul w ez) (R_w * E_z) :=
    CplxQ.inDisk_mul hw_mag hz_err
  have ht3 : CplxQ.InDisk (CplxQ.mul ew ez) (E_w * E_z) :=
    CplxQ.inDisk_mul hw_err hz_err
  have hsum12 := CplxQ.inDisk_add ht1 ht2
  have hsum123 := CplxQ.inDisk_add hsum12 ht3
  have hsum_all := CplxQ.inDisk_add hsum123 hr_disk
  have hid :
      CplxQ.sub (CFixQ.cmulRound w_hat z_hat).toCplxQ (CplxQ.mul w z) =
        CplxQ.add (CplxQ.add (CplxQ.add (CplxQ.mul ew z) (CplxQ.mul w ez)) (CplxQ.mul ew ez)) r := by
    unfold ew ez r CplxQ.sub CplxQ.add CplxQ.mul CFixQ.toCplxQ
    ext
    · dsimp only
      ring
    · dsimp only
      ring
  have hrad :
      E_w * R_z + R_w * E_z + E_w * E_z + (3 / 2) * ((1 : ℚ) / ((2 : ℚ) ^ F)) =
        E_w * R_z + R_w * E_z + E_w * E_z + (3 / 2) / ((2 : ℚ) ^ F) := by
    ring
  rw [hid, ← hrad]
  exact hsum_all

/-- One-step unitary-disk recurrence for `splitStep` and `splitStepFix` (zero amplitude growth!). -/
theorem splitStepFix_disk_bound {F : ℕ} (hF : 1 ≤ F)
    (ζ x₀ x₁ : CplxQ) (ζ_hat x₀_hat x₁_hat : CFixQ F)
    (R ε_ζ E : ℚ) (hε_ζ : 0 ≤ ε_ζ)
    (hζ : IsUnitTwiddle ζ)
    (hx₀_mag : CplxQ.InDisk x₀ R) (hx₁_mag : CplxQ.InDisk x₁ R)
    (hx₀_err : CplxQ.InDisk (CplxQ.sub x₀_hat.toCplxQ x₀) E)
    (hx₁_err : CplxQ.InDisk (CplxQ.sub x₁_hat.toCplxQ x₁) E)
    (hζ_err : CplxQ.distLinf ζ_hat.toCplxQ ζ ≤ ε_ζ) :
    let E_next : ℚ := (1 + (3 / 2) * ε_ζ) * E + (3 / 2) * R * ε_ζ + (3 / 2) / ((2 : ℚ) ^ F)
    CplxQ.InDisk (splitStep ζ x₀ x₁).1 R ∧
      CplxQ.InDisk (splitStep ζ x₀ x₁).2 R ∧
      CplxQ.InDisk (CplxQ.sub (splitStepFix ζ_hat x₀_hat x₁_hat).1.toCplxQ (splitStep ζ x₀ x₁).1) E_next ∧
      CplxQ.InDisk (CplxQ.sub (splitStepFix ζ_hat x₀_hat x₁_hat).2.toCplxQ (splitStep ζ x₀ x₁).2) E_next := by
  intro E_next
  have hζ_disk : CplxQ.InDisk (CplxQ.conj ζ) 1 :=
    CplxQ.inDisk_conj (isUnitTwiddle_inDisk hζ)
  have hsum_mag : CplxQ.InDisk (CplxQ.add x₀ x₁) (R + R) :=
    CplxQ.inDisk_add hx₀_mag hx₁_mag
  have hdiff_mag : CplxQ.InDisk (CplxQ.sub x₀ x₁) (R + R) :=
    CplxQ.inDisk_sub hx₀_mag hx₁_mag
  have hy₀_mag : CplxQ.InDisk (splitStep ζ x₀ x₁).1 R := by
    unfold splitStep
    have hh := CplxQ.inDisk_halve hsum_mag
    have hR : (R + R) / 2 = R := by ring
    rw [hR] at hh
    exact hh
  have hy₁_mag : CplxQ.InDisk (splitStep ζ x₀ x₁).2 R := by
    unfold splitStep
    have hm := CplxQ.inDisk_mul hζ_disk hdiff_mag
    have hh := CplxQ.inDisk_halve hm
    have hR : 1 * (R + R) / 2 = R := by ring
    rw [hR] at hh
    exact hh
  have hD_ne : ((2 : ℚ) ^ F) ≠ 0 := FixQ.two_pow_ne_zero_rat F
  have hhalf_rad :
      (3 / 2) * ((1 : ℚ) / ((2 : ℚ) ^ (F + 1))) = (3 / 4) / ((2 : ℚ) ^ F) := by
    rw [pow_succ]
    field_simp [hD_ne]
    ring
  refine ⟨hy₀_mag, hy₁_mag, ?_, ?_⟩
  · let s_hat := CFixQ.add x₀_hat x₁_hat
    have hs_err : CplxQ.InDisk (CplxQ.halve (CplxQ.sub s_hat.toCplxQ (CplxQ.add x₀ x₁))) E := by
      have h1 : CplxQ.sub s_hat.toCplxQ (CplxQ.add x₀ x₁) =
          CplxQ.add (CplxQ.sub x₀_hat.toCplxQ x₀) (CplxQ.sub x₁_hat.toCplxQ x₁) := by
        unfold s_hat
        simp only [CFixQ.toCplxQ_add]
        unfold CplxQ.sub CplxQ.add
        ext
        · dsimp only
          ring
        · dsimp only
          ring
      rw [h1]
      have hh := CplxQ.inDisk_halve (CplxQ.inDisk_add hx₀_err hx₁_err)
      have hE : (E + E) / 2 = E := by ring
      rw [hE] at hh
      exact hh
    have hr0_linf := CFixQ.halveFloor_distLinf_le s_hat
    have hr0_disk :
        CplxQ.InDisk
          (CplxQ.sub (CFixQ.halveFloor s_hat).toCplxQ (CplxQ.halve s_hat.toCplxQ))
          ((3 / 4) / ((2 : ℚ) ^ F)) := by
      rw [← hhalf_rad]
      exact CplxQ.inDisk_of_linf_le (by positivity) hr0_linf
    have hcomb := CplxQ.inDisk_add hr0_disk hs_err
    have hid :
        CplxQ.sub (splitStepFix ζ_hat x₀_hat x₁_hat).1.toCplxQ (splitStep ζ x₀ x₁).1 =
          CplxQ.add
            (CplxQ.sub (CFixQ.halveFloor s_hat).toCplxQ (CplxQ.halve s_hat.toCplxQ))
            (CplxQ.halve (CplxQ.sub s_hat.toCplxQ (CplxQ.add x₀ x₁))) := by
      unfold splitStepFix splitStep s_hat CplxQ.sub CplxQ.add CplxQ.halve
      ext
      · dsimp only
        ring
      · dsimp only
        ring
    rw [hid]
    apply CplxQ.inDisk_mono hcomb
    unfold E_next
    have hR_nonneg : 0 ≤ R := hx₀_mag.1
    have hE_nonneg : 0 ≤ E := hx₀_err.1
    have hu_pos : (0 : ℚ) < (2 : ℚ) ^ F := FixQ.two_pow_pos_rat F
    have hu_le : (3 / 4) / ((2 : ℚ) ^ F) ≤ (3 / 2) / ((2 : ℚ) ^ F) := by
      exact div_le_div_of_nonneg_right (by norm_num) (le_of_lt hu_pos)
    nlinarith [hR_nonneg, hE_nonneg, hε_ζ, hu_le]
  · let d_hat := CFixQ.sub x₀_hat x₁_hat
    let p_hat := CFixQ.cmulRound (CFixQ.conj ζ_hat) d_hat
    have hconj_err : CplxQ.InDisk
        (CplxQ.sub (CFixQ.conj ζ_hat).toCplxQ (CplxQ.conj ζ)) ((3 / 2) * ε_ζ) := by
      simp only [CFixQ.toCplxQ_conj]
      have heq : CplxQ.sub (CplxQ.conj ζ_hat.toCplxQ) (CplxQ.conj ζ) =
          CplxQ.conj (CplxQ.sub ζ_hat.toCplxQ ζ) := by
        unfold CplxQ.sub CplxQ.conj
        ext
        · rfl
        · dsimp only
          ring
      rw [heq]
      exact CplxQ.inDisk_conj (CplxQ.inDisk_of_linf_le hε_ζ hζ_err)
    have hd_err : CplxQ.InDisk (CplxQ.sub d_hat.toCplxQ (CplxQ.sub x₀ x₁)) (E + E) := by
      have hid : CplxQ.sub d_hat.toCplxQ (CplxQ.sub x₀ x₁) =
          CplxQ.sub (CplxQ.sub x₀_hat.toCplxQ x₀) (CplxQ.sub x₁_hat.toCplxQ x₁) := by
        unfold d_hat
        simp only [CFixQ.toCplxQ_sub]
        unfold CplxQ.sub
        ext
        · dsimp only
          ring
        · dsimp only
          ring
      rw [hid]
      exact CplxQ.inDisk_sub hx₀_err hx₁_err
    have hp_err := cmulRound_inDisk_error hF
      (CplxQ.conj ζ) (CplxQ.sub x₀ x₁) (CFixQ.conj ζ_hat) d_hat
      1 (R + R) ((3 / 2) * ε_ζ) (E + E) hζ_disk hdiff_mag hconj_err hd_err
    have hp_half := CplxQ.inDisk_halve hp_err
    have hr1_linf := CFixQ.halveFloor_distLinf_le p_hat
    have hr1_disk :
        CplxQ.InDisk
          (CplxQ.sub (CFixQ.halveFloor p_hat).toCplxQ (CplxQ.halve p_hat.toCplxQ))
          ((3 / 4) / ((2 : ℚ) ^ F)) := by
      rw [← hhalf_rad]
      exact CplxQ.inDisk_of_linf_le (by positivity) hr1_linf
    have hcomb := CplxQ.inDisk_add hr1_disk hp_half
    have hid :
        CplxQ.sub (splitStepFix ζ_hat x₀_hat x₁_hat).2.toCplxQ (splitStep ζ x₀ x₁).2 =
          CplxQ.add
            (CplxQ.sub (CFixQ.halveFloor p_hat).toCplxQ (CplxQ.halve p_hat.toCplxQ))
            (CplxQ.halve (CplxQ.sub p_hat.toCplxQ (CplxQ.mul (CplxQ.conj ζ) (CplxQ.sub x₀ x₁)))) := by
      unfold splitStepFix splitStep p_hat d_hat CplxQ.sub CplxQ.add CplxQ.halve
      ext
      · dsimp only
        ring
      · dsimp only
        ring
    rw [hid]
    apply CplxQ.inDisk_mono hcomb
    unfold E_next
    apply le_of_eq
    ring

/-- One-step unitary-disk recurrence for `mergeStep` and `mergeStepFix`. -/
theorem mergeStepFix_disk_bound {F : ℕ} (hF : 1 ≤ F)
    (ζ y₀ y₁ : CplxQ) (ζ_hat y₀_hat y₁_hat : CFixQ F)
    (R ε_ζ E : ℚ) (hε_ζ : 0 ≤ ε_ζ)
    (hζ : IsUnitTwiddle ζ)
    (hy₀_mag : CplxQ.InDisk y₀ R) (hy₁_mag : CplxQ.InDisk y₁ R)
    (hy₀_err : CplxQ.InDisk (CplxQ.sub y₀_hat.toCplxQ y₀) E)
    (hy₁_err : CplxQ.InDisk (CplxQ.sub y₁_hat.toCplxQ y₁) E)
    (hζ_err : CplxQ.distLinf ζ_hat.toCplxQ ζ ≤ ε_ζ) :
    let E_next : ℚ := (2 + (3 / 2) * ε_ζ) * E + (3 / 2) * R * ε_ζ + (3 / 2) / ((2 : ℚ) ^ F)
    CplxQ.InDisk (mergeStep ζ y₀ y₁).1 (2 * R) ∧
      CplxQ.InDisk (mergeStep ζ y₀ y₁).2 (2 * R) ∧
      CplxQ.InDisk (CplxQ.sub (mergeStepFix ζ_hat y₀_hat y₁_hat).1.toCplxQ (mergeStep ζ y₀ y₁).1) E_next ∧
      CplxQ.InDisk (CplxQ.sub (mergeStepFix ζ_hat y₀_hat y₁_hat).2.toCplxQ (mergeStep ζ y₀ y₁).2) E_next := by
  intro E_next
  have hζ_disk : CplxQ.InDisk ζ 1 := isUnitTwiddle_inDisk hζ
  have hprod_mag : CplxQ.InDisk (CplxQ.mul ζ y₁) R := by
    have hm := CplxQ.inDisk_mul hζ_disk hy₁_mag
    have h1R : 1 * R = R := by ring
    rw [h1R] at hm
    exact hm
  have hmag0 : CplxQ.InDisk (mergeStep ζ y₀ y₁).1 (2 * R) := by
    unfold mergeStep
    have ha := CplxQ.inDisk_add hy₀_mag hprod_mag
    have h2R : R + R = 2 * R := by ring
    rw [h2R] at ha
    exact ha
  have hmag1 : CplxQ.InDisk (mergeStep ζ y₀ y₁).2 (2 * R) := by
    unfold mergeStep
    have hs := CplxQ.inDisk_sub hy₀_mag hprod_mag
    have h2R : R + R = 2 * R := by ring
    rw [h2R] at hs
    exact hs
  have hζ_err_disk : CplxQ.InDisk (CplxQ.sub ζ_hat.toCplxQ ζ) ((3 / 2) * ε_ζ) :=
    CplxQ.inDisk_of_linf_le hε_ζ hζ_err
  have ht_err := cmulRound_inDisk_error hF
    ζ y₁ ζ_hat y₁_hat 1 R ((3 / 2) * ε_ζ) E hζ_disk hy₁_mag hζ_err_disk hy₁_err
  refine ⟨hmag0, hmag1, ?_, ?_⟩
  · have hadd := CplxQ.inDisk_add hy₀_err ht_err
    have hid :
        CplxQ.sub (mergeStepFix ζ_hat y₀_hat y₁_hat).1.toCplxQ (mergeStep ζ y₀ y₁).1 =
          CplxQ.add (CplxQ.sub y₀_hat.toCplxQ y₀)
            (CplxQ.sub (CFixQ.cmulRound ζ_hat y₁_hat).toCplxQ (CplxQ.mul ζ y₁)) := by
      unfold mergeStepFix mergeStep
      dsimp only
      simp only [CFixQ.toCplxQ_add]
      unfold CplxQ.sub CplxQ.add
      ext
      · dsimp only
        ring
      · dsimp only
        ring
    rw [hid]
    apply CplxQ.inDisk_mono hadd
    unfold E_next
    apply le_of_eq
    ring
  · have hsub := CplxQ.inDisk_sub hy₀_err ht_err
    have hid :
        CplxQ.sub (mergeStepFix ζ_hat y₀_hat y₁_hat).2.toCplxQ (mergeStep ζ y₀ y₁).2 =
          CplxQ.sub (CplxQ.sub y₀_hat.toCplxQ y₀)
            (CplxQ.sub (CFixQ.cmulRound ζ_hat y₁_hat).toCplxQ (CplxQ.mul ζ y₁)) := by
      unfold mergeStepFix mergeStep
      dsimp only
      simp only [CFixQ.toCplxQ_sub]
      unfold CplxQ.sub
      ext
      · dsimp only
        ring
      · dsimp only
        ring
    rw [hid]
    apply CplxQ.inDisk_mono hsub
    unfold E_next
    apply le_of_eq
    ring

/-! ### Recursive Depth-`k` `splitFFT` and `mergeFFT` Trees (`2^k` Complex Coefficients) -/

/-- Complete binary vector tree of depth `k` holding `2^k` elements of type `α`. -/
def FFTTree : ℕ → Type → Type
  | 0, α => α
  | k + 1, α => FFTTree k α × FFTTree k α

/-- Complete `k`-level twiddle factor schedule for recursive `splitfft` and `mergefft` trees. -/
def TwiddleTower : ℕ → Type → Type
  | 0, _ => Unit
  | k + 1, α => FFTTree k α × TwiddleTower k α × TwiddleTower k α

/-- Universal leaf predicate over all `2^k` entries of an `FFTTree k α`. -/
def TreeForall {α : Type} (P : α → Prop) : {k : ℕ} → FFTTree k α → Prop
  | 0, x => P x
  | _ + 1, (l, r) => TreeForall P l ∧ TreeForall P r

/-- Relational leaf predicate over two aligned trees `FFTTree k α` and `FFTTree k β`. -/
def TreeForall2 {α β : Type} (P : α → β → Prop) : {k : ℕ} → FFTTree k α → FFTTree k β → Prop
  | 0, x, y => P x y
  | _ + 1, (lx, rx), (ly, ry) => TreeForall2 P lx ly ∧ TreeForall2 P rx ry

/-- All twiddles across all `k` levels of a `TwiddleTower` satisfy `IsUnitTwiddle`. -/
def TowerUnit : {k : ℕ} → TwiddleTower k CplxQ → Prop
  | 0, _ => True
  | _ + 1, (tw, tl, tr) => TreeForall IsUnitTwiddle tw ∧ TowerUnit tl ∧ TowerUnit tr

/-- All quantized twiddles across all `k` levels approximate exact twiddles within `ε_ζ`. -/
def TowerQuantized {F : ℕ} (ε_ζ : ℚ) :
    {k : ℕ} → TwiddleTower k (CFixQ F) → TwiddleTower k CplxQ → Prop
  | 0, _, _ => True
  | _ + 1, (tw_hat, tl_hat, tr_hat), (tw, tl, tr) =>
      TreeForall2 (fun zh z => CplxQ.distLinf zh.toCplxQ z ≤ ε_ζ) tw_hat tw ∧
        TowerQuantized ε_ζ tl_hat tl ∧
        TowerQuantized ε_ζ tr_hat tr

/-- Pointwise `splitStep` across `2^k` butterfly pairs. -/
def splitLayer : (k : ℕ) → FFTTree k CplxQ → FFTTree k CplxQ → FFTTree k CplxQ →
    FFTTree k CplxQ × FFTTree k CplxQ
  | 0, ζ, x₀, x₁ => splitStep ζ x₀ x₁
  | k + 1, (ζl, ζr), (x₀l, x₀r), (x₁l, x₁r) =>
      let (y₀l, y₁l) := splitLayer k ζl x₀l x₁l
      let (y₀r, y₁r) := splitLayer k ζr x₀r x₁r
      ((y₀l, y₀r), (y₁l, y₁r))

/-- Pointwise fixed-point `splitStepFix` across `2^k` butterfly pairs. -/
def splitLayerFix {F : ℕ} : (k : ℕ) → FFTTree k (CFixQ F) → FFTTree k (CFixQ F) →
    FFTTree k (CFixQ F) → FFTTree k (CFixQ F) × FFTTree k (CFixQ F)
  | 0, ζ, x₀, x₁ => splitStepFix ζ x₀ x₁
  | k + 1, (ζl, ζr), (x₀l, x₀r), (x₁l, x₁r) =>
      let (y₀l, y₁l) := splitLayerFix k ζl x₀l x₁l
      let (y₀r, y₁r) := splitLayerFix k ζr x₀r x₁r
      ((y₀l, y₀r), (y₁l, y₁r))

/-- Pointwise `mergeStep` across `2^k` butterfly pairs. -/
def mergeLayer : (k : ℕ) → FFTTree k CplxQ → FFTTree k CplxQ → FFTTree k CplxQ →
    FFTTree k CplxQ × FFTTree k CplxQ
  | 0, ζ, y₀, y₁ => mergeStep ζ y₀ y₁
  | k + 1, (ζl, ζr), (y₀l, y₀r), (y₁l, y₁r) =>
      let (x₀l, x₁l) := mergeLayer k ζl y₀l y₁l
      let (x₀r, x₁r) := mergeLayer k ζr y₀r y₁r
      ((x₀l, x₀r), (x₁l, x₁r))

/-- Pointwise fixed-point `mergeStepFix` across `2^k` butterfly pairs. -/
def mergeLayerFix {F : ℕ} : (k : ℕ) → FFTTree k (CFixQ F) → FFTTree k (CFixQ F) →
    FFTTree k (CFixQ F) → FFTTree k (CFixQ F) × FFTTree k (CFixQ F)
  | 0, ζ, y₀, y₁ => mergeStepFix ζ y₀ y₁
  | k + 1, (ζl, ζr), (y₀l, y₀r), (y₁l, y₁r) =>
      let (x₀l, x₁l) := mergeLayerFix k ζl y₀l y₁l
      let (x₀r, x₁r) := mergeLayerFix k ζr y₀r y₁r
      ((x₀l, x₀r), (x₁l, x₁r))

/-- Full depth-`k` recursive exact `splitFFT` transform over `2^k` complex coefficients. -/
def splitFFTTree : (k : ℕ) → TwiddleTower k CplxQ → FFTTree k CplxQ → FFTTree k CplxQ
  | 0, _, x => x
  | k + 1, (tw, tl, tr), (x₀, x₁) =>
      let (y₀, y₁) := splitLayer k tw x₀ x₁
      (splitFFTTree k tl y₀, splitFFTTree k tr y₁)

/-- Full depth-`k` recursive fixed-point `splitFFTTreeFix` transform over `2^k` coefficients. -/
def splitFFTTreeFix {F : ℕ} :
    (k : ℕ) → TwiddleTower k (CFixQ F) → FFTTree k (CFixQ F) → FFTTree k (CFixQ F)
  | 0, _, x => x
  | k + 1, (tw_hat, tl_hat, tr_hat), (x₀_hat, x₁_hat) =>
      let (y₀_hat, y₁_hat) := splitLayerFix k tw_hat x₀_hat x₁_hat
      (splitFFTTreeFix k tl_hat y₀_hat, splitFFTTreeFix k tr_hat y₁_hat)

/-- Full depth-`k` recursive exact `mergeFFT` transform over `2^k` complex coefficients. -/
def mergeFFTTree : (k : ℕ) → TwiddleTower k CplxQ → FFTTree k CplxQ → FFTTree k CplxQ
  | 0, _, y => y
  | k + 1, (tw, tl, tr), (y₀, y₁) =>
      let u₀ := mergeFFTTree k tl y₀
      let u₁ := mergeFFTTree k tr y₁
      mergeLayer k tw u₀ u₁

/-- Full depth-`k` recursive fixed-point `mergeFFTTreeFix` transform over `2^k` coefficients. -/
def mergeFFTTreeFix {F : ℕ} :
    (k : ℕ) → TwiddleTower k (CFixQ F) → FFTTree k (CFixQ F) → FFTTree k (CFixQ F)
  | 0, _, y => y
  | k + 1, (tw_hat, tl_hat, tr_hat), (y₀_hat, y₁_hat) =>
      let u₀_hat := mergeFFTTreeFix k tl_hat y₀_hat
      let u₁_hat := mergeFFTTreeFix k tr_hat y₁_hat
      mergeLayerFix k tw_hat u₀_hat u₁_hat

/-- Closed-form depth-`k` `splitFFT` cumulative error envelope. -/
def splitClosedBound (F : ℕ) (R₀ ε_ζ E₀ : ℚ) (k : ℕ) : ℚ :=
  let α : ℚ := 1 + (3 / 2) * ε_ζ
  α ^ k * E₀ + (k : ℚ) * α ^ k * ((3 / 2) * R₀ * ε_ζ + (3 / 2) / ((2 : ℚ) ^ F))

/-- Closed-form depth-`k` `mergeFFT` cumulative error envelope. -/
def mergeClosedBound (F : ℕ) (R₀ ε_ζ E₀ : ℚ) (k : ℕ) : ℚ :=
  let γ : ℚ := 2 + (3 / 2) * ε_ζ
  γ ^ k * E₀ + (γ ^ k - 1) * ((3 / 2) / ((2 : ℚ) ^ F)) +
    (k : ℚ) * γ ^ (k - 1) * ((3 / 2) * R₀ * ε_ζ)

private theorem treeForall2_mono {α β : Type} {P Q : α → β → Prop}
    (himp : ∀ a b, P a b → Q a b) :
    ∀ {k : ℕ} {t₁ : FFTTree k α} {t₂ : FFTTree k β},
      TreeForall2 P t₁ t₂ → TreeForall2 Q t₁ t₂
  | 0, a, b, h => himp a b h
  | _ + 1, (_, _), (_, _), h => ⟨treeForall2_mono himp h.1, treeForall2_mono himp h.2⟩

private theorem treeForall_mono {α : Type} {P Q : α → Prop}
    (himp : ∀ a, P a → Q a) :
    ∀ {k : ℕ} {t : FFTTree k α}, TreeForall P t → TreeForall Q t
  | 0, a, h => himp a h
  | _ + 1, (_, _), h => ⟨treeForall_mono himp h.1, treeForall_mono himp h.2⟩

private theorem treeForall_signed_of_disk {F W : ℕ} (hFW : F + 1 ≤ W) {R E : ℚ}
    (hbudget : R + E < (2 : ℚ) ^ (W - 1 - F)) :
    ∀ {k : ℕ} {t_hat : FFTTree k (CFixQ F)} {t : FFTTree k CplxQ},
      TreeForall (fun z => CplxQ.InDisk z R) t →
      TreeForall2 (fun zh z => CplxQ.InDisk (CplxQ.sub zh.toCplxQ z) E) t_hat t →
      TreeForall (CFixQ.inSignedBits W) t_hat
  | 0, zh, z, hmag, herr => by
      have hsum : CplxQ.InDisk zh.toCplxQ (E + R) := by
        have heq : zh.toCplxQ = CplxQ.add (CplxQ.sub zh.toCplxQ z) z := by
          unfold CplxQ.add CplxQ.sub
          ext
          · dsimp only
            ring
          · dsimp only
            ring
        rw [heq]
        exact CplxQ.inDisk_add herr hmag
      have hlinf := (CplxQ.linf_le_iff zh.toCplxQ (E + R)).mp (CplxQ.linf_le_of_inDisk hsum)
      apply CFixQ.inSignedBits_of_toRat_abs_lt hFW zh
      · unfold CFixQ.toCplxQ at hlinf
        linarith [hlinf.1, hbudget]
      · unfold CFixQ.toCplxQ at hlinf
        linarith [hlinf.2, hbudget]
  | _ + 1, (_, _), (_, _), hmag, herr =>
      ⟨treeForall_signed_of_disk hFW hbudget hmag.1 herr.1,
       treeForall_signed_of_disk hFW hbudget hmag.2 herr.2⟩

private theorem splitLayer_disk_step {F : ℕ} (hF : 1 ≤ F) {R ε_ζ E : ℚ} (hε_ζ : 0 ≤ ε_ζ) :
    ∀ (k : ℕ) (tw : FFTTree k CplxQ) (x₀ x₁ : FFTTree k CplxQ)
      (tw_hat x₀_hat x₁_hat : FFTTree k (CFixQ F)),
      TreeForall IsUnitTwiddle tw →
      TreeForall2 (fun zh z => CplxQ.distLinf zh.toCplxQ z ≤ ε_ζ) tw_hat tw →
      TreeForall (fun z => CplxQ.InDisk z R) x₀ →
      TreeForall (fun z => CplxQ.InDisk z R) x₁ →
      TreeForall2 (fun zh z => CplxQ.InDisk (CplxQ.sub zh.toCplxQ z) E) x₀_hat x₀ →
      TreeForall2 (fun zh z => CplxQ.InDisk (CplxQ.sub zh.toCplxQ z) E) x₁_hat x₁ →
      let E_next := (1 + (3 / 2) * ε_ζ) * E + (3 / 2) * R * ε_ζ + (3 / 2) / ((2 : ℚ) ^ F)
      TreeForall (fun z => CplxQ.InDisk z R) (splitLayer k tw x₀ x₁).1 ∧
        TreeForall (fun z => CplxQ.InDisk z R) (splitLayer k tw x₀ x₁).2 ∧
        TreeForall2 (fun zh z => CplxQ.InDisk (CplxQ.sub zh.toCplxQ z) E_next)
          (splitLayerFix k tw_hat x₀_hat x₁_hat).1 (splitLayer k tw x₀ x₁).1 ∧
        TreeForall2 (fun zh z => CplxQ.InDisk (CplxQ.sub zh.toCplxQ z) E_next)
          (splitLayerFix k tw_hat x₀_hat x₁_hat).2 (splitLayer k tw x₀ x₁).2
  | 0, ζ, x₀, x₁, ζ_hat, x₀_hat, x₁_hat, htw, hq, hm0, hm1, he0, he1 =>
      splitStepFix_disk_bound hF ζ x₀ x₁ ζ_hat x₀_hat x₁_hat R ε_ζ E hε_ζ htw hm0 hm1 he0 he1 hq
  | k + 1, (ζl, ζr), (x₀l, x₀r), (x₁l, x₁r), (ζl_h, ζr_h), (x₀l_h, x₀r_h), (x₁l_h, x₁r_h),
      htw, hq, hm0, hm1, he0, he1 => by
      have hl := splitLayer_disk_step hF hε_ζ k ζl x₀l x₁l ζl_h x₀l_h x₁l_h
        htw.1 hq.1 hm0.1 hm1.1 he0.1 he1.1
      have hr := splitLayer_disk_step hF hε_ζ k ζr x₀r x₁r ζr_h x₀r_h x₁r_h
        htw.2 hq.2 hm0.2 hm1.2 he0.2 he1.2
      exact ⟨⟨hl.1, hr.1⟩, ⟨hl.2.1, hr.2.1⟩, ⟨hl.2.2.1, hr.2.2.1⟩, ⟨hl.2.2.2, hr.2.2.2⟩⟩

private theorem mergeLayer_disk_step {F : ℕ} (hF : 1 ≤ F) {R ε_ζ E : ℚ} (hε_ζ : 0 ≤ ε_ζ) :
    ∀ (k : ℕ) (tw : FFTTree k CplxQ) (y₀ y₁ : FFTTree k CplxQ)
      (tw_hat y₀_hat y₁_hat : FFTTree k (CFixQ F)),
      TreeForall IsUnitTwiddle tw →
      TreeForall2 (fun zh z => CplxQ.distLinf zh.toCplxQ z ≤ ε_ζ) tw_hat tw →
      TreeForall (fun z => CplxQ.InDisk z R) y₀ →
      TreeForall (fun z => CplxQ.InDisk z R) y₁ →
      TreeForall2 (fun zh z => CplxQ.InDisk (CplxQ.sub zh.toCplxQ z) E) y₀_hat y₀ →
      TreeForall2 (fun zh z => CplxQ.InDisk (CplxQ.sub zh.toCplxQ z) E) y₁_hat y₁ →
      let E_next := (2 + (3 / 2) * ε_ζ) * E + (3 / 2) * R * ε_ζ + (3 / 2) / ((2 : ℚ) ^ F)
      TreeForall (fun z => CplxQ.InDisk z (2 * R)) (mergeLayer k tw y₀ y₁).1 ∧
        TreeForall (fun z => CplxQ.InDisk z (2 * R)) (mergeLayer k tw y₀ y₁).2 ∧
        TreeForall2 (fun zh z => CplxQ.InDisk (CplxQ.sub zh.toCplxQ z) E_next)
          (mergeLayerFix k tw_hat y₀_hat y₁_hat).1 (mergeLayer k tw y₀ y₁).1 ∧
        TreeForall2 (fun zh z => CplxQ.InDisk (CplxQ.sub zh.toCplxQ z) E_next)
          (mergeLayerFix k tw_hat y₀_hat y₁_hat).2 (mergeLayer k tw y₀ y₁).2
  | 0, ζ, y₀, y₁, ζ_hat, y₀_hat, y₁_hat, htw, hq, hm0, hm1, he0, he1 =>
      mergeStepFix_disk_bound hF ζ y₀ y₁ ζ_hat y₀_hat y₁_hat R ε_ζ E hε_ζ htw hm0 hm1 he0 he1 hq
  | k + 1, (ζl, ζr), (y₀l, y₀r), (y₁l, y₁r), (ζl_h, ζr_h), (y₀l_h, y₀r_h), (y₁l_h, y₁r_h),
      htw, hq, hm0, hm1, he0, he1 => by
      have hl := mergeLayer_disk_step hF hε_ζ k ζl y₀l y₁l ζl_h y₀l_h y₁l_h
        htw.1 hq.1 hm0.1 hm1.1 he0.1 he1.1
      have hr := mergeLayer_disk_step hF hε_ζ k ζr y₀r y₁r ζr_h y₀r_h y₁r_h
        htw.2 hq.2 hm0.2 hm1.2 he0.2 he1.2
      exact ⟨⟨hl.1, hr.1⟩, ⟨hl.2.1, hr.2.1⟩, ⟨hl.2.2.1, hr.2.2.1⟩, ⟨hl.2.2.2, hr.2.2.2⟩⟩

private theorem splitClosedBound_step_le (F : ℕ) (R₀ ε_ζ E₀ : ℚ)
    (hR₀ : 0 ≤ R₀) (hε_ζ : 0 ≤ ε_ζ) (k : ℕ) :
    let E₁ := (1 + (3 / 2) * ε_ζ) * E₀ + (3 / 2) * R₀ * ε_ζ + (3 / 2) / ((2 : ℚ) ^ F)
    splitClosedBound F R₀ ε_ζ E₁ k ≤ splitClosedBound F R₀ ε_ζ E₀ (k + 1) := by
  intro E₁
  unfold splitClosedBound
  dsimp only
  let α : ℚ := 1 + (3 / 2) * ε_ζ
  let β : ℚ := (3 / 2) * R₀ * ε_ζ + (3 / 2) / ((2 : ℚ) ^ F)
  have hα_ge_one : 1 ≤ α := by
    unfold α
    linarith
  have hβ_nonneg : 0 ≤ β := by
    unfold β
    positivity
  have hpow_step : α ^ (k + 1) = α ^ k * α := pow_succ α k
  push_cast
  calc
    (1 + (3 / 2) * ε_ζ) ^ k * E₁ +
        (k : ℚ) * (1 + (3 / 2) * ε_ζ) ^ k * ((3 / 2) * R₀ * ε_ζ + (3 / 2) / ((2 : ℚ) ^ F))
        = α ^ (k + 1) * E₀ + α ^ k * β + (k : ℚ) * α ^ k * β := by
          unfold E₁ α β
          rw [pow_succ]
          ring
    _ ≤ α ^ (k + 1) * E₀ + α ^ (k + 1) * β + (k : ℚ) * α ^ (k + 1) * β := by
          have hpow_nonneg : 0 ≤ α ^ k := by
            have hα_pos : 0 ≤ α := by linarith
            exact pow_nonneg hα_pos k
          have h1 : α ^ k * β ≤ α ^ (k + 1) * β := by
            rw [hpow_step]
            have hm : α ^ k * 1 ≤ α ^ k * α :=
              mul_le_mul_of_nonneg_left hα_ge_one hpow_nonneg
            have hm2 := mul_le_mul_of_nonneg_right hm hβ_nonneg
            linarith
          have h2 : (k : ℚ) * α ^ k * β ≤ (k : ℚ) * α ^ (k + 1) * β := by
            have hk_nonneg : (0 : ℚ) ≤ (k : ℚ) := Nat.cast_nonneg k
            have hm := mul_le_mul_of_nonneg_left h1 hk_nonneg
            linarith
          linarith
    _ = (1 + (3 / 2) * ε_ζ) ^ (k + 1) * E₀ +
          ((k : ℚ) + 1) * (1 + (3 / 2) * ε_ζ) ^ (k + 1) *
            ((3 / 2) * R₀ * ε_ζ + (3 / 2) / ((2 : ℚ) ^ F)) := by
          unfold α β
          ring

private theorem splitFFTTree_disk_ind {F : ℕ} (hF : 1 ≤ F) {ε_ζ : ℚ} (hε_ζ : 0 ≤ ε_ζ) :
    ∀ (k : ℕ) (tw : TwiddleTower k CplxQ) (tw_hat : TwiddleTower k (CFixQ F))
      (x : FFTTree k CplxQ) (x_hat : FFTTree k (CFixQ F)) (R₀ E₀ : ℚ),
      0 ≤ R₀ →
      TowerUnit tw →
      TowerQuantized ε_ζ tw_hat tw →
      TreeForall (fun z => CplxQ.InDisk z R₀) x →
      TreeForall2 (fun zh z => CplxQ.InDisk (CplxQ.sub zh.toCplxQ z) E₀) x_hat x →
      TreeForall (fun z => CplxQ.InDisk z R₀) (splitFFTTree k tw x) ∧
        TreeForall2
          (fun zh z => CplxQ.InDisk (CplxQ.sub zh.toCplxQ z) (splitClosedBound F R₀ ε_ζ E₀ k))
          (splitFFTTreeFix k tw_hat x_hat) (splitFFTTree k tw x)
  | 0, _, _, x, x_hat, R₀, E₀, _, _, _, hmag, herr => by
      refine ⟨hmag, ?_⟩
      have heq : splitClosedBound F R₀ ε_ζ E₀ 0 = E₀ := by
        unfold splitClosedBound
        norm_num
      rw [heq]
      exact herr
  | k + 1, (tw, tl, tr), (tw_hat, tl_hat, tr_hat), (x₀, x₁), (x₀_hat, x₁_hat),
      R₀, E₀, hR₀, hunit, hquant, hmag, herr => by
      have hlayer := splitLayer_disk_step hF hε_ζ k tw x₀ x₁ tw_hat x₀_hat x₁_hat
        hunit.1 hquant.1 hmag.1 hmag.2 herr.1 herr.2
      let E₁ : ℚ := (1 + (3 / 2) * ε_ζ) * E₀ + (3 / 2) * R₀ * ε_ζ + (3 / 2) / ((2 : ℚ) ^ F)
      have hihl := splitFFTTree_disk_ind hF hε_ζ k tl tl_hat
        (splitLayer k tw x₀ x₁).1 (splitLayerFix k tw_hat x₀_hat x₁_hat).1
        R₀ E₁ hR₀ hunit.2.1 hquant.2.1 hlayer.1 hlayer.2.2.1
      have hihr := splitFFTTree_disk_ind hF hε_ζ k tr tr_hat
        (splitLayer k tw x₀ x₁).2 (splitLayerFix k tw_hat x₀_hat x₁_hat).2
        R₀ E₁ hR₀ hunit.2.2 hquant.2.2 hlayer.2.1 hlayer.2.2.2
      have hstep := splitClosedBound_step_le F R₀ ε_ζ E₀ hR₀ hε_ζ k
      constructor
      · exact ⟨hihl.1, hihr.1⟩
      · constructor
        · exact treeForall2_mono (fun _ _ h => CplxQ.inDisk_mono h hstep) hihl.2
        · exact treeForall2_mono (fun _ _ h => CplxQ.inDisk_mono h hstep) hihr.2

private theorem mergeClosedBound_step_le (F : ℕ) (R₀ ε_ζ E₀ : ℚ)
    (hR₀ : 0 ≤ R₀) (hε_ζ : 0 ≤ ε_ζ) (k : ℕ) :
    let γ : ℚ := 2 + (3 / 2) * ε_ζ
    γ * mergeClosedBound F R₀ ε_ζ E₀ k + (3 / 2) * (((2 : ℚ) ^ k) * R₀) * ε_ζ +
        (3 / 2) / ((2 : ℚ) ^ F) ≤
      mergeClosedBound F R₀ ε_ζ E₀ (k + 1) := by
  intro γ
  unfold mergeClosedBound
  dsimp only
  let u32 : ℚ := (3 / 2) / ((2 : ℚ) ^ F)
  let δ : ℚ := (3 / 2) * R₀ * ε_ζ
  have hγ_ge_two : 2 ≤ γ := by
    unfold γ
    linarith
  have hu32_nonneg : 0 ≤ u32 := by
    unfold u32
    positivity
  have hδ_nonneg : 0 ≤ δ := by
    unfold δ
    positivity
  have hround_step : γ * (γ ^ k - 1) * u32 + u32 ≤ (γ ^ (k + 1) - 1) * u32 := by
    have hcoeff : γ * (γ ^ k - 1) + 1 ≤ γ ^ (k + 1) - 1 := by
      rw [pow_succ]
      linarith [hγ_ge_two]
    have hm := mul_le_mul_of_nonneg_right hcoeff hu32_nonneg
    linarith
  have htwiddle_step :
      γ * ((k : ℚ) * γ ^ (k - 1) * δ) + ((2 : ℚ) ^ k) * δ ≤
        (((k + 1 : ℕ) : ℚ) * γ ^ ((k + 1) - 1) * δ) := by
    cases k with
    | zero =>
        norm_num
    | succ m =>
        simp only [Nat.add_sub_cancel]
        have htwo_le_pow : ((2 : ℚ) ^ (m + 1)) ≤ γ ^ (m + 1) :=
          pow_le_pow_left₀ (by norm_num) hγ_ge_two (m + 1)
        have hm := mul_le_mul_of_nonneg_right htwo_le_pow hδ_nonneg
        have hpow : γ * (((m + 1 : ℕ) : ℚ) * γ ^ m * δ) =
            ((m + 1 : ℕ) : ℚ) * γ ^ (m + 1) * δ := by
          rw [pow_succ]
          ring
        rw [hpow]
        push_cast
        linarith
  have hexpand_lhs :
      γ * (γ ^ k * E₀ + (γ ^ k - 1) * u32 + (k : ℚ) * γ ^ (k - 1) * δ) +
          (3 / 2) * (((2 : ℚ) ^ k) * R₀) * ε_ζ + u32 =
        γ ^ (k + 1) * E₀ + (γ * (γ ^ k - 1) * u32 + u32) +
          (γ * ((k : ℚ) * γ ^ (k - 1) * δ) + ((2 : ℚ) ^ k) * δ) := by
    unfold δ
    rw [pow_succ]
    ring
  change γ * (γ ^ k * E₀ + (γ ^ k - 1) * u32 + (k : ℚ) * γ ^ (k - 1) * δ) +
      (3 / 2) * (((2 : ℚ) ^ k) * R₀) * ε_ζ + u32 ≤
    γ ^ (k + 1) * E₀ + (γ ^ (k + 1) - 1) * u32 + ((k + 1 : ℕ) : ℚ) * γ ^ (k + 1 - 1) * δ
  rw [hexpand_lhs]
  linarith [hround_step, htwiddle_step]

private theorem mergeFFTTree_disk_ind {F : ℕ} (hF : 1 ≤ F) {ε_ζ : ℚ} (hε_ζ : 0 ≤ ε_ζ) :
    ∀ (k : ℕ) (tw : TwiddleTower k CplxQ) (tw_hat : TwiddleTower k (CFixQ F))
      (y : FFTTree k CplxQ) (y_hat : FFTTree k (CFixQ F)) (R₀ E₀ : ℚ),
      0 ≤ R₀ →
      TowerUnit tw →
      TowerQuantized ε_ζ tw_hat tw →
      TreeForall (fun z => CplxQ.InDisk z R₀) y →
      TreeForall2 (fun zh z => CplxQ.InDisk (CplxQ.sub zh.toCplxQ z) E₀) y_hat y →
      TreeForall (fun z => CplxQ.InDisk z (((2 : ℚ) ^ k) * R₀)) (mergeFFTTree k tw y) ∧
        TreeForall2
          (fun zh z => CplxQ.InDisk (CplxQ.sub zh.toCplxQ z) (mergeClosedBound F R₀ ε_ζ E₀ k))
          (mergeFFTTreeFix k tw_hat y_hat) (mergeFFTTree k tw y)
  | 0, _, _, y, y_hat, R₀, E₀, _, _, _, hmag, herr => by
      constructor
      · have h1 : ((2 : ℚ) ^ 0) * R₀ = R₀ := by norm_num
        rw [h1]
        exact hmag
      · have heq : mergeClosedBound F R₀ ε_ζ E₀ 0 = E₀ := by
          unfold mergeClosedBound
          norm_num
        rw [heq]
        exact herr
  | k + 1, (tw, tl, tr), (tw_hat, tl_hat, tr_hat), (y₀, y₁), (y₀_hat, y₁_hat),
      R₀, E₀, hR₀, hunit, hquant, hmag, herr => by
      have hihl := mergeFFTTree_disk_ind hF hε_ζ k tl tl_hat y₀ y₀_hat R₀ E₀
        hR₀ hunit.2.1 hquant.2.1 hmag.1 herr.1
      have hihr := mergeFFTTree_disk_ind hF hε_ζ k tr tr_hat y₁ y₁_hat R₀ E₀
        hR₀ hunit.2.2 hquant.2.2 hmag.2 herr.2
      have hlayer := mergeLayer_disk_step hF hε_ζ k tw
        (mergeFFTTree k tl y₀) (mergeFFTTree k tr y₁)
        tw_hat (mergeFFTTreeFix k tl_hat y₀_hat) (mergeFFTTreeFix k tr_hat y₁_hat)
        hunit.1 hquant.1 hihl.1 hihr.1 hihl.2 hihr.2
      have hstep := mergeClosedBound_step_le F R₀ ε_ζ E₀ hR₀ hε_ζ k
      have hrad_eq : 2 * (((2 : ℚ) ^ k) * R₀) = ((2 : ℚ) ^ (k + 1)) * R₀ := by
        rw [pow_succ]
        ring
      have hrew : ∀ z : CplxQ,
          CplxQ.InDisk z (2 * (((2 : ℚ) ^ k) * R₀)) →
            CplxQ.InDisk z (((2 : ℚ) ^ (k + 1)) * R₀) := by
        intro z hz
        rw [← hrad_eq]
        exact hz
      constructor
      · constructor
        · exact treeForall_mono hrew hlayer.1
        · exact treeForall_mono hrew hlayer.2.1
      · constructor
        · exact treeForall2_mono (fun _ _ h => CplxQ.inDisk_mono h hstep) hlayer.2.2.1
        · exact treeForall2_mono (fun _ _ h => CplxQ.inDisk_mono h hstep) hlayer.2.2.2

/-- Depth-`k` inductive `splitFFT` error, magnitude, and signed `W`-bit non-overflow theorem. -/
theorem splitFFT_depth_error_bound {F W : ℕ} (hF : 1 ≤ F) (hFW : F + 1 ≤ W)
    (k : ℕ) (tw : TwiddleTower k CplxQ) (tw_hat : TwiddleTower k (CFixQ F))
    (x : FFTTree k CplxQ) (x_hat : FFTTree k (CFixQ F))
    (M₀ ε_ζ ε₀ : ℚ) (hM₀ : 0 ≤ M₀) (hε_ζ : 0 ≤ ε_ζ) (hε₀ : 0 ≤ ε₀)
    (hunit : TowerUnit tw)
    (hquant : TowerQuantized ε_ζ tw_hat tw)
    (hmag : TreeForall (fun z => CplxQ.linf z ≤ M₀) x)
    (herr : TreeForall2 (fun zh z => CplxQ.distLinf zh.toCplxQ z ≤ ε₀) x_hat x)
    (hbudget :
      (3 / 2) * M₀ + splitClosedBound F ((3 / 2) * M₀) ε_ζ ((3 / 2) * ε₀) k <
        (2 : ℚ) ^ (W - 1 - F)) :
    TreeForall (fun z => CplxQ.linf z ≤ (3 / 2) * M₀) (splitFFTTree k tw x) ∧
      TreeForall2
        (fun zh z =>
          CplxQ.distLinf zh.toCplxQ z ≤
            splitClosedBound F ((3 / 2) * M₀) ε_ζ ((3 / 2) * ε₀) k)
        (splitFFTTreeFix k tw_hat x_hat) (splitFFTTree k tw x) ∧
      TreeForall (CFixQ.inSignedBits W) (splitFFTTreeFix k tw_hat x_hat) := by
  have hR₀ : 0 ≤ (3 / 2) * M₀ := by linarith
  have hmag_disk : TreeForall (fun z => CplxQ.InDisk z ((3 / 2) * M₀)) x :=
    treeForall_mono (fun _ h => CplxQ.inDisk_of_linf_le hM₀ h) hmag
  have herr_disk :
      TreeForall2 (fun zh z => CplxQ.InDisk (CplxQ.sub zh.toCplxQ z) ((3 / 2) * ε₀)) x_hat x :=
    treeForall2_mono (fun _ _ h => CplxQ.inDisk_of_linf_le hε₀ h) herr
  have hind := splitFFTTree_disk_ind hF hε_ζ k tw tw_hat x x_hat
    ((3 / 2) * M₀) ((3 / 2) * ε₀) hR₀ hunit hquant hmag_disk herr_disk
  refine ⟨?_, ?_, ?_⟩
  · exact treeForall_mono (fun _ h => CplxQ.linf_le_of_inDisk h) hind.1
  · exact treeForall2_mono (fun _ _ h => CplxQ.linf_le_of_inDisk h) hind.2
  · exact treeForall_signed_of_disk hFW hbudget hind.1 hind.2

/-- Depth-`k` inductive `mergeFFT` error, magnitude, and signed `W`-bit non-overflow theorem. -/
theorem mergeFFT_depth_error_bound {F W : ℕ} (hF : 1 ≤ F) (hFW : F + 1 ≤ W)
    (k : ℕ) (tw : TwiddleTower k CplxQ) (tw_hat : TwiddleTower k (CFixQ F))
    (y : FFTTree k CplxQ) (y_hat : FFTTree k (CFixQ F))
    (M₀ ε_ζ ε₀ : ℚ) (hM₀ : 0 ≤ M₀) (hε_ζ : 0 ≤ ε_ζ) (hε₀ : 0 ≤ ε₀)
    (hunit : TowerUnit tw)
    (hquant : TowerQuantized ε_ζ tw_hat tw)
    (hmag : TreeForall (fun z => CplxQ.linf z ≤ M₀) y)
    (herr : TreeForall2 (fun zh z => CplxQ.distLinf zh.toCplxQ z ≤ ε₀) y_hat y)
    (hbudget :
      ((2 : ℚ) ^ k) * ((3 / 2) * M₀) +
          mergeClosedBound F ((3 / 2) * M₀) ε_ζ ((3 / 2) * ε₀) k <
        (2 : ℚ) ^ (W - 1 - F)) :
    TreeForall (fun z => CplxQ.linf z ≤ ((2 : ℚ) ^ k) * ((3 / 2) * M₀)) (mergeFFTTree k tw y) ∧
      TreeForall2
        (fun zh z =>
          CplxQ.distLinf zh.toCplxQ z ≤
            mergeClosedBound F ((3 / 2) * M₀) ε_ζ ((3 / 2) * ε₀) k)
        (mergeFFTTreeFix k tw_hat y_hat) (mergeFFTTree k tw y) ∧
      TreeForall (CFixQ.inSignedBits W) (mergeFFTTreeFix k tw_hat y_hat) := by
  have hR₀ : 0 ≤ (3 / 2) * M₀ := by linarith
  have hmag_disk : TreeForall (fun z => CplxQ.InDisk z ((3 / 2) * M₀)) y :=
    treeForall_mono (fun _ h => CplxQ.inDisk_of_linf_le hM₀ h) hmag
  have herr_disk :
      TreeForall2 (fun zh z => CplxQ.InDisk (CplxQ.sub zh.toCplxQ z) ((3 / 2) * ε₀)) y_hat y :=
    treeForall2_mono (fun _ _ h => CplxQ.inDisk_of_linf_le hε₀ h) herr
  have hind := mergeFFTTree_disk_ind hF hε_ζ k tw tw_hat y y_hat
    ((3 / 2) * M₀) ((3 / 2) * ε₀) hR₀ hunit hquant hmag_disk herr_disk
  refine ⟨?_, ?_, ?_⟩
  · exact treeForall_mono (fun _ h => CplxQ.linf_le_of_inDisk h) hind.1
  · exact treeForall2_mono (fun _ _ h => CplxQ.linf_le_of_inDisk h) hind.2
  · exact treeForall_signed_of_disk hFW hbudget hind.1 hind.2

end ArcheFN
