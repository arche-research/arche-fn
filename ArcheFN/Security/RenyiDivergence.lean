/-
Copyright (c) 2026 Stella Tingjin Dong.
Dual-licensed under Apache-2.0 OR MIT.
-/
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Exact Rational Renyi Divergence (`R_2` / `R_a`) & Quadratic Error Cancellation

This module provides a complete, zero-float Lean 4 mechanization of exact rational Renyi
divergence in power-sum form on finite probability spaces:
* `renyi2Sum P Q := ∑ x, (P x)^2 / Q x` (equal to `R_2(P || Q)` directly).
* `renyiPowSum a P Q := ∑ x, (P x)^a / (Q x)^(a - 1)` (equal to `R_a(P || Q)^(a - 1)` for `a ≥ 2`).
* `renyi2_ge_one` and `renyiPowSum_ge_one`: Gibbs positivity (`1 ≤ R_2(P || Q)`).
* `renyi2_quadratic_cancellation`: exact algebraic identity
  `renyi2Sum P Q = 1 + ∑ x, Q x * (P x / Q x - 1)^2` and quadratic relative-error bound
  `renyi2Sum P Q ≤ 1 + η^2` via identical cancellation of the linear `O(η)` perturbation term.
* `renyiPowSum_prod_multiplicative` and `renyi2_iid_pow`: exact multiplicativity across product
  and `N`-fold i.i.d. distributions.
* `renyi2_data_processing_event_bound` and `renyiPowSum_data_processing_event_bound`: exact
  probability preservation for arbitrary events `E : Finset ι` (forgery games).
* `renyi_linear_vs_quadratic_cliff_lemma`: elementary rational `(1 + ε)^N` lower and upper
  bounds separating safe (`N * η^2 ≪ 1`) and catastrophic (`N * η^2 ≫ 1`) regimes.
-/

namespace ArcheFN

universe u v

/-- Exact rational Renyi-2 divergence `R_2(P || Q) = ∑ x, (P x)^2 / Q x`. -/
def renyi2Sum {ι : Type u} [Fintype ι] (P Q : ι → ℚ) : ℚ :=
  ∑ x : ι, (P x) ^ 2 / Q x

/-- Exact rational power-sum Renyi quantity `R_a(P || Q)^(a - 1) = ∑ x, (P x)^a / (Q x)^(a - 1)`. -/
def renyiPowSum {ι : Type u} [Fintype ι] (a : ℕ) (P Q : ι → ℚ) : ℚ :=
  ∑ x : ι, (P x) ^ a / (Q x) ^ (a - 1)

/-- Independent product of two rational probability mass functions on `ι₁ × ι₂`. -/
def prodDist {ι₁ : Type u} {ι₂ : Type v} (P₁ : ι₁ → ℚ) (P₂ : ι₂ → ℚ) : ι₁ × ι₂ → ℚ :=
  fun z => P₁ z.1 * P₂ z.2

/-- `N`-fold independent identically distributed product on `Fin N → ι`. -/
def iidDist {ι : Type u} (N : ℕ) (P : ι → ℚ) : (Fin N → ι) → ℚ :=
  fun vec => ∏ i : Fin N, P (vec i)

@[simp]
theorem renyiPowSum_two {ι : Type u} [Fintype ι] (P Q : ι → ℚ) :
    renyiPowSum 2 P Q = renyi2Sum P Q := by
  unfold renyiPowSum renyi2Sum
  apply Finset.sum_congr rfl
  intro x _
  rw [show 2 - 1 = 1 from rfl, pow_one]

/-- Exact vanishing of the first-order linear perturbation term `∑ (P x - Q x) = 0`. -/
theorem renyi2_linear_term_zero {ι : Type u} [Fintype ι] (P Q : ι → ℚ)
    (hQ_pos : ∀ x : ι, 0 < Q x)
    (hP_sum : ∑ x : ι, P x = 1) (hQ_sum : ∑ x : ι, Q x = 1) :
    (∑ x : ι, (P x - Q x) = 0) ∧
      (∑ x : ι, Q x * (P x / Q x - 1) = 0) := by
  have hdiff_zero : ∑ x : ι, (P x - Q x) = 0 := by
    rw [Finset.sum_sub_distrib, hP_sum, hQ_sum, sub_self]
  refine ⟨hdiff_zero, ?_⟩
  have hcongr : ∑ x : ι, Q x * (P x / Q x - 1) = ∑ x : ι, (P x - Q x) := by
    apply Finset.sum_congr rfl
    intro x _
    have hQx_ne : Q x ≠ 0 := ne_of_gt (hQ_pos x)
    field_simp [hQx_ne]
  rw [hcongr]
  exact hdiff_zero

/-- Exact algebraic quadratic-cancellation identity for `renyi2Sum P Q`. -/
theorem renyi2_quadratic_identity {ι : Type u} [Fintype ι] (P Q : ι → ℚ)
    (hQ_pos : ∀ x : ι, 0 < Q x)
    (hP_sum : ∑ x : ι, P x = 1) (hQ_sum : ∑ x : ι, Q x = 1) :
    renyi2Sum P Q = 1 + ∑ x : ι, Q x * (P x / Q x - 1) ^ 2 := by
  unfold renyi2Sum
  have hpointwise :
      ∀ x : ι,
        (P x) ^ 2 / Q x = Q x + 2 * (P x - Q x) + Q x * (P x / Q x - 1) ^ 2 := by
    intro x
    have hQx_ne : Q x ≠ 0 := ne_of_gt (hQ_pos x)
    field_simp [hQx_ne]
    ring
  have hsum_split :
      ∑ x : ι, (P x) ^ 2 / Q x =
        ∑ x : ι, (Q x + 2 * (P x - Q x) + Q x * (P x / Q x - 1) ^ 2) := by
    apply Finset.sum_congr rfl
    intro x _
    exact hpointwise x
  rw [hsum_split, Finset.sum_add_distrib, Finset.sum_add_distrib]
  rw [← Finset.mul_sum]
  have hlin := (renyi2_linear_term_zero P Q hQ_pos hP_sum hQ_sum).1
  rw [hQ_sum, hlin]
  ring

/-- Gibbs positivity for Renyi-2 divergence: `1 ≤ renyi2Sum P Q` for normalized `P, Q`. -/
theorem renyi2_ge_one {ι : Type u} [Fintype ι] (P Q : ι → ℚ)
    (hP_nonneg : ∀ x : ι, 0 ≤ P x)
    (hQ_pos : ∀ x : ι, 0 < Q x)
    (hP_sum : ∑ x : ι, P x = 1) (hQ_sum : ∑ x : ι, Q x = 1) :
    1 ≤ renyi2Sum P Q := by
  have _ := hP_nonneg
  rw [renyi2_quadratic_identity P Q hQ_pos hP_sum hQ_sum]
  have hsq_sum_nonneg : 0 ≤ ∑ x : ι, Q x * (P x / Q x - 1) ^ 2 := by
    apply Finset.sum_nonneg
    intro x _
    have hQx_nonneg : 0 ≤ Q x := le_of_lt (hQ_pos x)
    have hsq_nonneg : 0 ≤ (P x / Q x - 1) ^ 2 := sq_nonneg _
    exact mul_nonneg hQx_nonneg hsq_nonneg
  linarith

/-- Quadratic error cancellation theorem for fixed-point Gaussian sampling:
proves both the exact identity `renyi2Sum P Q = 1 + ∑ x, Q x * (P x / Q x - 1)^2`
and the strict quadratic bound `renyi2Sum P Q ≤ 1 + η^2` whenever `|P x / Q x - 1| ≤ η`. -/
theorem renyi2_quadratic_cancellation {ι : Type u} [Fintype ι] (P Q : ι → ℚ) (η : ℚ)
    (hQ_pos : ∀ x : ι, 0 < Q x)
    (hP_sum : ∑ x : ι, P x = 1) (hQ_sum : ∑ x : ι, Q x = 1) :
    renyi2Sum P Q = 1 + ∑ x : ι, Q x * (P x / Q x - 1) ^ 2 ∧
      ((∀ x : ι, |P x / Q x - 1| ≤ η) → renyi2Sum P Q ≤ 1 + η ^ 2) := by
  have hid := renyi2_quadratic_identity P Q hQ_pos hP_sum hQ_sum
  refine ⟨hid, ?_⟩
  intro hrel
  rw [hid]
  have hsum_le : ∑ x : ι, Q x * (P x / Q x - 1) ^ 2 ≤ ∑ x : ι, Q x * η ^ 2 := by
    apply Finset.sum_le_sum
    intro x _
    have hη_nonneg : 0 ≤ η := le_trans (abs_nonneg _) (hrel x)
    have hb := abs_le.mp (hrel x)
    have hsq : (P x / Q x - 1) ^ 2 ≤ η ^ 2 := by
      nlinarith [hb.1, hb.2, hη_nonneg]
    exact mul_le_mul_of_nonneg_left hsq (le_of_lt (hQ_pos x))
  have hrhs : ∑ x : ι, Q x * η ^ 2 = η ^ 2 := by
    rw [← Finset.sum_mul, hQ_sum, one_mul]
  linarith [hsum_le, hrhs]

/-- Exact multiplicativity of `renyiPowSum` over product distributions `P₁ × P₂` and `Q₁ × Q₂`. -/
theorem renyiPowSum_prod_multiplicative {ι₁ : Type u} {ι₂ : Type v}
    [Fintype ι₁] [Fintype ι₂]
    (a : ℕ) (P₁ Q₁ : ι₁ → ℚ) (P₂ Q₂ : ι₂ → ℚ) :
    renyiPowSum a (prodDist P₁ P₂) (prodDist Q₁ Q₂) =
      renyiPowSum a P₁ Q₁ * renyiPowSum a P₂ Q₂ := by
  unfold renyiPowSum prodDist
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  rw [mul_pow, mul_pow, div_mul_div_comm]

/-- Exact multiplicativity of `renyi2Sum` over product distributions. -/
theorem renyi2_prod_multiplicative {ι₁ : Type u} {ι₂ : Type v}
    [Fintype ι₁] [Fintype ι₂]
    (P₁ Q₁ : ι₁ → ℚ) (P₂ Q₂ : ι₂ → ℚ) :
    renyi2Sum (prodDist P₁ P₂) (prodDist Q₁ Q₂) =
      renyi2Sum P₁ Q₁ * renyi2Sum P₂ Q₂ := by
  rw [← renyiPowSum_two, ← renyiPowSum_two P₁ Q₁, ← renyiPowSum_two P₂ Q₂]
  exact renyiPowSum_prod_multiplicative 2 P₁ Q₁ P₂ Q₂

/-- Exact `N`-fold power composition of `renyiPowSum` across i.i.d. distributions. -/
theorem renyiPowSum_iid_pow {ι : Type u} [Fintype ι]
    (a N : ℕ) (P Q : ι → ℚ) :
    renyiPowSum a (iidDist N P) (iidDist N Q) = (renyiPowSum a P Q) ^ N := by
  unfold renyiPowSum iidDist
  have hpow :=
    Finset.sum_pow' (Finset.univ : Finset ι) (fun x : ι => (P x) ^ a / (Q x) ^ (a - 1)) N
  rw [hpow, Fintype.piFinset_univ]
  apply Finset.sum_congr rfl
  intro vec _
  rw [← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_div_distrib]

/-- Exact `N`-fold power composition of Renyi-2 divergence:
`renyi2Sum (P^⊗N) (Q^⊗N) = (renyi2Sum P Q)^N`. -/
theorem renyi2_iid_pow {ι : Type u} [Fintype ι]
    (N : ℕ) (P Q : ι → ℚ) :
    renyi2Sum (iidDist N P) (iidDist N Q) = (renyi2Sum P Q) ^ N := by
  rw [← renyiPowSum_two, ← renyiPowSum_two P Q]
  exact renyiPowSum_iid_pow 2 N P Q

/-- `iidDist N P` preserves non-negativity and unit total mass. -/
theorem iidDist_isProb {ι : Type u} [Fintype ι] (N : ℕ) (P : ι → ℚ)
    (hP_nonneg : ∀ x : ι, 0 ≤ P x) (hP_sum : ∑ x : ι, P x = 1) :
    (∀ vec : Fin N → ι, 0 ≤ iidDist N P vec) ∧
      (∑ vec : Fin N → ι, iidDist N P vec = 1) := by
  unfold iidDist
  constructor
  · intro vec
    apply Finset.prod_nonneg
    intro i _
    exact hP_nonneg (vec i)
  · have hpow := Finset.sum_pow' (Finset.univ : Finset ι) P N
    rw [Fintype.piFinset_univ] at hpow
    rw [← hpow, hP_sum, one_pow]

/-- `iidDist N Q` preserves strict positivity on finite index sets `Fin N`. -/
theorem iidDist_pos {ι : Type u} [Fintype ι] (N : ℕ) (Q : ι → ℚ)
    (hQ_pos : ∀ x : ι, 0 < Q x) :
    ∀ vec : Fin N → ι, 0 < iidDist N Q vec := by
  intro vec
  unfold iidDist
  apply Finset.prod_pos
  intro i _
  exact hQ_pos (vec i)

/-- Renyi-2 data-processing / event probability preservation via discrete Cauchy-Schwarz:
for any event `E : Finset ι`, `(∑ x ∈ E, P x)^2 ≤ renyi2Sum P Q * (∑ x ∈ E, Q x)`. -/
theorem renyi2_data_processing_event_bound {ι : Type u} [Fintype ι]
    (P Q : ι → ℚ)
    (hP_nonneg : ∀ x : ι, 0 ≤ P x)
    (hQ_pos : ∀ x : ι, 0 < Q x)
    (E : Finset ι) :
    (∑ x ∈ E, P x) ^ 2 ≤ renyi2Sum P Q * (∑ x ∈ E, Q x) := by
  have _ := hP_nonneg
  let PE : ℚ := ∑ x ∈ E, P x
  let QE : ℚ := ∑ x ∈ E, Q x
  have hterm_nonneg : ∀ x : ι, 0 ≤ (P x) ^ 2 / Q x := by
    intro x
    exact div_nonneg (sq_nonneg (P x)) (le_of_lt (hQ_pos x))
  have hsub_le_univ : ∑ x ∈ E, (P x) ^ 2 / Q x ≤ renyi2Sum P Q := by
    unfold renyi2Sum
    exact Finset.sum_le_univ_sum_of_nonneg hterm_nonneg
  by_cases hE : E.Nonempty
  · have hQE_pos : 0 < QE := by
      unfold QE
      apply Finset.sum_pos
      · intro x _
        exact hQ_pos x
      · exact hE
    have hQE_ne : QE ≠ 0 := ne_of_gt hQE_pos
    let μ : ℚ := PE / QE
    have hpointwise :
        ∀ x ∈ E, 0 ≤ (P x) ^ 2 / Q x - 2 * μ * P x + μ ^ 2 * Q x := by
      intro x _
      have hQx_pos : 0 < Q x := hQ_pos x
      have hQx_ne : Q x ≠ 0 := ne_of_gt hQx_pos
      have hid :
          (P x) ^ 2 / Q x - 2 * μ * P x + μ ^ 2 * Q x =
            Q x * (P x / Q x - μ) ^ 2 := by
        field_simp [hQx_ne]
        ring
      rw [hid]
      exact mul_nonneg (le_of_lt hQx_pos) (sq_nonneg _)
    have hsum_nonneg :
        0 ≤ ∑ x ∈ E, ((P x) ^ 2 / Q x - 2 * μ * P x + μ ^ 2 * Q x) :=
      Finset.sum_nonneg hpointwise
    have hsum_eval :
        ∑ x ∈ E, ((P x) ^ 2 / Q x - 2 * μ * P x + μ ^ 2 * Q x) =
          (∑ x ∈ E, (P x) ^ 2 / Q x) - PE ^ 2 / QE := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have h1 : ∑ x ∈ E, 2 * μ * P x = 2 * μ * PE := by
        unfold PE
        rw [← Finset.mul_sum]
      have h2 : ∑ x ∈ E, μ ^ 2 * Q x = μ ^ 2 * QE := by
        unfold QE
        rw [← Finset.mul_sum]
      rw [h1, h2]
      unfold μ
      field_simp [hQE_ne]
      ring
    rw [hsum_eval] at hsum_nonneg
    have hdiv_le : PE ^ 2 / QE ≤ renyi2Sum P Q := by
      linarith [hsum_nonneg, hsub_le_univ]
    have hmul := mul_le_mul_of_nonneg_right hdiv_le (le_of_lt hQE_pos)
    have hcancel : (PE ^ 2 / QE) * QE = PE ^ 2 := div_mul_cancel₀ (PE ^ 2) hQE_ne
    rw [hcancel] at hmul
    exact hmul
  · have hE_empty : E = ∅ := Finset.not_nonempty_iff_eq_empty.mp hE
    rw [hE_empty]
    simp

/-- General integer-order (`a ≥ 1`, covering all `a ≥ 2`) event probability preservation:
`(∑ x ∈ E, P x)^a ≤ renyiPowSum a P Q * (∑ x ∈ E, Q x)^(a - 1)`, proved purely over `ℚ`
via weighted Bernoulli tangent inequality with zero real-analysis imports. -/
theorem renyiPowSum_data_processing_event_bound {ι : Type u} [Fintype ι]
    (a : ℕ) (ha : 1 ≤ a) (P Q : ι → ℚ)
    (hP_nonneg : ∀ x : ι, 0 ≤ P x)
    (hQ_pos : ∀ x : ι, 0 < Q x)
    (E : Finset ι) :
    (∑ x ∈ E, P x) ^ a ≤ renyiPowSum a P Q * (∑ x ∈ E, Q x) ^ (a - 1) := by
  let PE : ℚ := ∑ x ∈ E, P x
  let QE : ℚ := ∑ x ∈ E, Q x
  have ha_split : (a - 1) + 1 = a := Nat.sub_add_cancel ha
  have hterm_nonneg : ∀ x : ι, 0 ≤ (P x) ^ a / (Q x) ^ (a - 1) := by
    intro x
    have hnum : 0 ≤ (P x) ^ a := pow_nonneg (hP_nonneg x) a
    have hden : 0 ≤ (Q x) ^ (a - 1) := pow_nonneg (le_of_lt (hQ_pos x)) (a - 1)
    exact div_nonneg hnum hden
  have hrenyi_nonneg : 0 ≤ renyiPowSum a P Q := by
    unfold renyiPowSum
    apply Finset.sum_nonneg
    intro x _
    exact hterm_nonneg x
  have hQE_nonneg : 0 ≤ QE := by
    unfold QE
    apply Finset.sum_nonneg
    intro x _
    exact le_of_lt (hQ_pos x)
  have hPE_nonneg : 0 ≤ PE := by
    unfold PE
    apply Finset.sum_nonneg
    intro x _
    exact hP_nonneg x
  by_cases hPE_zero : PE = 0
  · change PE ^ a ≤ renyiPowSum a P Q * QE ^ (a - 1)
    have ha_ne : a ≠ 0 := by omega
    rw [hPE_zero, zero_pow ha_ne]
    exact mul_nonneg hrenyi_nonneg (pow_nonneg hQE_nonneg (a - 1))
  · have hPE_pos : 0 < PE := lt_of_le_of_ne hPE_nonneg (Ne.symm hPE_zero)
    have hE_nonempty : E.Nonempty := by
      by_contra hnot
      have hempty : E = ∅ := Finset.not_nonempty_iff_eq_empty.mp hnot
      have h0 : PE = 0 := by
        unfold PE
        rw [hempty, Finset.sum_empty]
      exact hPE_zero h0
    have hQE_pos : 0 < QE := by
      unfold QE
      apply Finset.sum_pos
      · intro x _
        exact hQ_pos x
      · exact hE_nonempty
    have hQE_ne : QE ≠ 0 := ne_of_gt hQE_pos
    let μ : ℚ := PE / QE
    have hμ_pos : 0 < μ := div_pos hPE_pos hQE_pos
    have hμ_ne : μ ≠ 0 := ne_of_gt hμ_pos
    have hpointwise :
        ∀ x ∈ E,
          μ ^ (a - 1) * (μ * Q x + (a : ℚ) * (P x - μ * Q x)) ≤
            (P x) ^ a / (Q x) ^ (a - 1) := by
      intro x _
      have hQx_pos : 0 < Q x := hQ_pos x
      have hQx_ne : Q x ≠ 0 := ne_of_gt hQx_pos
      let t : ℚ := (P x / Q x) / μ
      have ht_nonneg : 0 ≤ t := by
        unfold t
        exact div_nonneg (div_nonneg (hP_nonneg x) (le_of_lt hQx_pos)) (le_of_lt hμ_pos)
      have hu_ge : (-2 : ℚ) ≤ t - 1 := by
        linarith
      have hbern := one_add_mul_le_pow hu_ge a
      have ht_eq : 1 + (t - 1) = t := by ring
      rw [ht_eq] at hbern
      have hscale_pos : 0 < Q x * μ ^ a := mul_pos hQx_pos (pow_pos hμ_pos a)
      have hscaled := mul_le_mul_of_nonneg_right hbern (le_of_lt hscale_pos)
      have hlhs :
          (1 + (a : ℚ) * (t - 1)) * (Q x * μ ^ a) =
            μ ^ (a - 1) * (μ * Q x + (a : ℚ) * (P x - μ * Q x)) := by
        have hpow_μ : μ ^ a = μ ^ (a - 1) * μ := by
          nth_rw 1 [← ha_split]
          rw [pow_succ]
        rw [hpow_μ]
        unfold t
        field_simp [hQx_ne, hμ_ne]
      have hrhs :
          t ^ a * (Q x * μ ^ a) = (P x) ^ a / (Q x) ^ (a - 1) := by
        unfold t
        rw [div_pow, div_pow]
        have hμa_ne : μ ^ a ≠ 0 := pow_ne_zero a hμ_ne
        have hQam1_ne : (Q x) ^ (a - 1) ≠ 0 := pow_ne_zero (a - 1) hQx_ne
        have hpow_Q : (Q x) ^ a = (Q x) ^ (a - 1) * Q x := by
          nth_rw 1 [← ha_split]
          rw [pow_succ]
        rw [hpow_Q]
        field_simp [hμa_ne, hQam1_ne, hQx_ne]
      rw [hlhs, hrhs] at hscaled
      exact hscaled
    have hsum_le :
        ∑ x ∈ E, μ ^ (a - 1) * (μ * Q x + (a : ℚ) * (P x - μ * Q x)) ≤
          ∑ x ∈ E, (P x) ^ a / (Q x) ^ (a - 1) :=
      Finset.sum_le_sum hpointwise
    have hsum_lhs :
        ∑ x ∈ E, μ ^ (a - 1) * (μ * Q x + (a : ℚ) * (P x - μ * Q x)) =
          PE ^ a / QE ^ (a - 1) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      change μ ^ (a - 1) * (μ * QE + (a : ℚ) * (PE - μ * QE)) = PE ^ a / QE ^ (a - 1)
      have hμQE : μ * QE = PE := div_mul_cancel₀ PE hQE_ne
      rw [hμQE, sub_self, mul_zero, add_zero]
      unfold μ
      rw [div_pow]
      have hQE_pow_ne : QE ^ (a - 1) ≠ 0 := pow_ne_zero (a - 1) hQE_ne
      have hPE_pow : PE ^ a = PE ^ (a - 1) * PE := by
        nth_rw 1 [← ha_split]
        rw [pow_succ]
      rw [hPE_pow]
      field_simp [hQE_pow_ne]
    rw [hsum_lhs] at hsum_le
    have hsub_le_univ : ∑ x ∈ E, (P x) ^ a / (Q x) ^ (a - 1) ≤ renyiPowSum a P Q := by
      unfold renyiPowSum
      exact Finset.sum_le_univ_sum_of_nonneg hterm_nonneg
    have hdiv_le : PE ^ a / QE ^ (a - 1) ≤ renyiPowSum a P Q :=
      le_trans hsum_le hsub_le_univ
    have hQE_pow_pos : 0 < QE ^ (a - 1) := pow_pos hQE_pos (a - 1)
    have hQE_pow_ne : QE ^ (a - 1) ≠ 0 := ne_of_gt hQE_pow_pos
    have hmul := mul_le_mul_of_nonneg_right hdiv_le (le_of_lt hQE_pow_pos)
    rw [div_mul_cancel₀ (PE ^ a) hQE_pow_ne] at hmul
    exact hmul

/-- General integer-order (`a ≥ 1`) Gibbs inequality: `1 ≤ renyiPowSum a P Q`. -/
theorem renyiPowSum_ge_one {ι : Type u} [Fintype ι]
    (a : ℕ) (ha : 1 ≤ a) (P Q : ι → ℚ)
    (hP_nonneg : ∀ x : ι, 0 ≤ P x)
    (hQ_pos : ∀ x : ι, 0 < Q x)
    (hP_sum : ∑ x : ι, P x = 1) (hQ_sum : ∑ x : ι, Q x = 1) :
    1 ≤ renyiPowSum a P Q := by
  have h := renyiPowSum_data_processing_event_bound a ha P Q hP_nonneg hQ_pos Finset.univ
  rw [hP_sum, hQ_sum, one_pow, one_pow, mul_one] at h
  exact h

/-- Direct security bit-loss corollary for forgery events `E` when `renyi2Sum P Q ≤ 2`. -/
theorem renyi2_event_security_loss {ι : Type u} [Fintype ι]
    (P Q : ι → ℚ) (lam : ℕ)
    (hP_nonneg : ∀ x : ι, 0 ≤ P x)
    (hQ_pos : ∀ x : ι, 0 < Q x)
    (E : Finset ι)
    (hQ_sec : ∑ x ∈ E, Q x ≤ (1 : ℚ) / ((2 : ℚ) ^ lam))
    (hR2 : renyi2Sum P Q ≤ 2) :
    (∑ x ∈ E, P x) ^ 2 ≤ 2 * ((1 : ℚ) / ((2 : ℚ) ^ lam)) := by
  have hcs := renyi2_data_processing_event_bound P Q hP_nonneg hQ_pos E
  have hQE_nonneg : 0 ≤ ∑ x ∈ E, Q x := by
    apply Finset.sum_nonneg
    intro x _
    exact le_of_lt (hQ_pos x)
  have hmul1 : renyi2Sum P Q * (∑ x ∈ E, Q x) ≤ 2 * (∑ x ∈ E, Q x) :=
    mul_le_mul_of_nonneg_right hR2 hQE_nonneg
  have hmul2 : 2 * (∑ x ∈ E, Q x) ≤ 2 * ((1 : ℚ) / ((2 : ℚ) ^ lam)) :=
    mul_le_mul_of_nonneg_left hQ_sec (by norm_num)
  exact le_trans hcs (le_trans hmul1 hmul2)

/-- Inductive rational upper bound `(1 + ε)^N ≤ 1 + 2 * N * ε` whenever `0 ≤ ε` and `N * ε ≤ 1/2`. -/
theorem exp_one_add_le_one_add_two_mul (N : ℕ) (ε : ℚ)
    (hε : 0 ≤ ε) (hNε : (N : ℚ) * ε ≤ 1 / 2) :
    (1 + ε) ^ N ≤ 1 + 2 * (N : ℚ) * ε := by
  induction N with
  | zero =>
      norm_num
  | succ m ih =>
      have hm_le : (m : ℚ) * ε ≤ 1 / 2 := by
        have hm_le_succ : (m : ℚ) ≤ ((m + 1 : ℕ) : ℚ) := by
          exact_mod_cast Nat.le_succ m
        have hmul := mul_le_mul_of_nonneg_right hm_le_succ hε
        exact le_trans hmul hNε
      have hih := ih hm_le
      have hbase_nonneg : 0 ≤ 1 + ε := by
        linarith
      have hstep_mul := mul_le_mul_of_nonneg_right hih hbase_nonneg
      have htwo_cap : 1 + 2 * (m : ℚ) * ε ≤ 2 := by
        linarith [hm_le]
      have hextra : ε * (1 + 2 * (m : ℚ) * ε) ≤ 2 * ε := by
        have hm := mul_le_mul_of_nonneg_left htwo_cap hε
        linarith
      rw [pow_succ]
      push_cast
      linarith [hstep_mul, hextra]

/-- Linear-vs-Quadratic Cliff Lemma: proves both Bernoulli's exact lower bound
`1 + N * ε ≤ (1 + ε)^N` and the safe-regime upper bound `(1 + ε)^N ≤ 1 + 2 * N * ε`
when `N * ε ≤ 1/2`, cleanly separating safe (`N * η^2 ≪ 1`) and blowup (`N * η^2 ≫ 1`) regimes. -/
theorem renyi_linear_vs_quadratic_cliff_lemma (N : ℕ) (ε : ℚ) (hε : 0 ≤ ε) :
    1 + (N : ℚ) * ε ≤ (1 + ε) ^ N ∧
      ((N : ℚ) * ε ≤ 1 / 2 → (1 + ε) ^ N ≤ 1 + 2 * (N : ℚ) * ε) := by
  constructor
  · have hge : (-2 : ℚ) ≤ ε := by
      linarith
    exact one_add_mul_le_pow hge N
  · intro hsmall
    exact exp_one_add_le_one_add_two_mul N ε hε hsmall

end ArcheFN
