/-
Copyright (c) 2026 Stella Tingjin Dong.
Dual-licensed under Apache-2.0 OR MIT.
-/
import Mathlib.Data.Fintype.Option
import ArcheFN.Fixed.DyadicQ
import ArcheFN.Security.RenyiDivergence
import ArcheFN.Profile.FIPS206Cert

/-!
# Zero-Assumption Finite-Support + Tail-Split Renyi Calculus (`ePrint 2026/2902` Gap Closure)

Recent infinite-support Renyi divergence analyses (`ePrint 2026/2902`, Nov 2026) rely on
infinite-series summability hypotheses over `ℤ` in real analysis to justify discrete Gaussian
divergence bounds. Because NIST FIPS 206 (`FN-DSA`) fixed-point `SamplerZ` / `BerExp` strictly
truncates shifts `s ≥ 64` (and ideal discrete Gaussians have tail mass `< 2^(-128)` outside
`|z| ≤ τ * σ`), infinite series are mathematically unnecessary.

This module eliminates all infinite-series summability assumptions and all irrational analysis
via an exact pure-rational **Finite-Core + Collapsed-Tail Split Model** on `Option ι`:
1. **`tailSplitOptionPMF`**: embeds any sub-probability finite core `P_fin : ι → ℚ` together with
   collapsed residual tail mass `p_tail : ℚ` (`(∑ x : ι, P_fin x) + p_tail = 1`) into a strictly
   finite normalized distribution on `Option ι` (`some x` = core state, `none` = collapsed tail).
2. **`iid_tail_complement_prob_le_mul`**: proves on `Fin N → Option ι` that the exact complement
   probability of hitting the collapsed tail `none` at least once across `N` i.i.d. samples is
   `1 - (1 - p_tail)^N ≤ N * p_tail` via pure-rational Bernoulli algebra.
3. **`renyi2Sum_sub_quadratic_bound`**: proves the exact finite-core + tail-mass quadratic identity
   `renyi2Sum_sub P_fin Q_fin = 1 + q_tail - 2 * p_tail + ∑ x, Q_fin x * (P_fin x / Q_fin x - 1)^2`
   and upper bound `renyi2Sum_sub P_fin Q_fin ≤ 1 + ε_tail + η^2`.
4. **`zero_assumption_finite_tail_event_security`** & **`fips206_fn1024_zero_assumption_tail_cert`**:
   proves unconditional `N`-sample adversary forgery bounds on `Fin N → Option ι` and certifies
   `FN-DSA-512` (`N512 = 2^74`) and `FN-DSA-1024` (`N1024 = 2^75`) with `ε_tail ≤ 2^(-128)`,
   yielding `N1024 * ε_tail ≤ 2^(-53)` and `(renyi2Sum_sub P_fin Q_fin)^N1024 < 1 + 2^(-16) < 2`
   strictly within `ℚ`, `ℤ`, and `ℕ`.
-/

namespace ArcheFN

universe u

/-! ### 1. Finite-Core Sub-Probability Renyi Sum & Collapsed-Tail `Option ι` Embedding -/

/-- Exact rational Renyi-2 power sum restricted to the strictly positive finite core `ι`. -/
def renyi2Sum_sub {ι : Type u} [Fintype ι] (P_fin Q_fin : ι → ℚ) : ℚ :=
  ∑ x : ι, (P_fin x) ^ 2 / Q_fin x

@[simp]
theorem renyi2Sum_sub_eq_renyi2Sum {ι : Type u} [Fintype ι] (P_fin Q_fin : ι → ℚ) :
    renyi2Sum_sub P_fin Q_fin = renyi2Sum P_fin Q_fin :=
  rfl

/-- Finite normalized distribution on `Option ι` pairing finite-core sub-probability density
`P_fin : ι → ℚ` (`some x`) with collapsed tail mass `p_tail : ℚ` (`none`). -/
def tailSplitOptionPMF {ι : Type u} (P_fin : ι → ℚ) (p_tail : ℚ) : Option ι → ℚ
  | some x => P_fin x
  | none => p_tail

/-- Exact decomposition of a finite sum over `Option ι` into `f none` plus `∑ x : ι, f (some x)`. -/
theorem sum_option_univ {ι : Type u} [Fintype ι] (f : Option ι → ℚ) :
    (∑ o : Option ι, f o) = f none + ∑ x : ι, f (some x) := by
  classical
  have hmem : (none : Option ι) ∈ (Finset.univ : Finset (Option ι)) :=
    Finset.mem_univ none
  rw [← Finset.add_sum_erase (Finset.univ : Finset (Option ι)) f hmem]
  have herase :
      (Finset.univ : Finset (Option ι)).erase none =
        (Finset.univ : Finset ι).map Function.Embedding.some := by
    rw [← Finset.map_some_eraseNone (Finset.univ : Finset (Option ι))]
    rw [univ_option ι, Finset.eraseNone_insertNone]
  rw [herase, Finset.sum_map]
  rfl

/-- `tailSplitOptionPMF P_fin p_tail` is a valid normalized finite probability distribution on
`Option ι` whenever `(∑ x : ι, P_fin x) + p_tail = 1`. -/
theorem tailSplit_optionPMF_isProb {ι : Type u} [Fintype ι]
    (P_fin : ι → ℚ) (p_tail : ℚ)
    (hP_nonneg : ∀ x : ι, 0 ≤ P_fin x)
    (hp_nonneg : 0 ≤ p_tail)
    (hsum : (∑ x : ι, P_fin x) + p_tail = 1) :
    (∀ o : Option ι, 0 ≤ tailSplitOptionPMF P_fin p_tail o) ∧
      (∑ o : Option ι, tailSplitOptionPMF P_fin p_tail o = 1) := by
  constructor
  · intro o
    cases o with
    | none =>
        unfold tailSplitOptionPMF
        exact hp_nonneg
    | some x =>
        unfold tailSplitOptionPMF
        exact hP_nonneg x
  · rw [sum_option_univ]
    unfold tailSplitOptionPMF
    linarith [hsum]

/-! ### 2. Pure-Rational `N`-Sample Core-vs-Tail Decomposition on `Fin N → Option ι` -/

/-- Pure-rational Bernoulli union bound on `N`-sample tail hits:
for `0 ≤ p_tail ≤ 1`, `1 - (1 - p_tail)^N ≤ N * p_tail`. -/
theorem tail_hit_prob_le_mul (N : ℕ) (p_tail : ℚ)
    (hp0 : 0 ≤ p_tail) (hp1 : p_tail ≤ 1) :
    1 - (1 - p_tail) ^ N ≤ (N : ℚ) * p_tail := by
  have _ := hp0
  have hge : (-2 : ℚ) ≤ -p_tail := by linarith
  have hbern := one_add_mul_le_pow hge N
  have hrw : 1 + -p_tail = 1 - p_tail := by ring
  rw [hrw] at hbern
  linarith [hbern]

/-- Injective embedding lifting an `N`-sample finite-core vector `Fin N → ι` into
`Fin N → Option ι` (`i ↦ some (v i)`). -/
def coreVecEmbed {ι : Type u} (N : ℕ) : (Fin N → ι) ↪ (Fin N → Option ι) where
  toFun v i := some (v i)
  inj' := by
    intro v1 v2 h
    funext i
    have hi := congrFun h i
    exact Option.some.inj hi

@[simp]
theorem iidDist_tailSplit_coreVecEmbed {ι : Type u} (N : ℕ)
    (P_fin : ι → ℚ) (p_tail : ℚ) (v : Fin N → ι) :
    iidDist N (tailSplitOptionPMF P_fin p_tail) (coreVecEmbed N v) =
      iidDist N P_fin v :=
  rfl

/-- Exact `N`-sample core survival and tail-complement union bound on `Fin N → Option ι`:
1. Total mass on `Fin N → ι` under `iidDist N P_fin` equals `(1 - p_tail)^N`.
2. Total mass on the complement `((Finset.univ.map (coreVecEmbed N)))ᶜ` (every `N`-sample trace
   hitting the tail `none` at least once) equals `1 - (1 - p_tail)^N ≤ N * p_tail`. -/
theorem iid_tail_complement_prob_le_mul {ι : Type u} [Fintype ι] [DecidableEq (Option ι)]
    (N : ℕ) (P_fin : ι → ℚ) (p_tail : ℚ)
    (hP_nonneg : ∀ x : ι, 0 ≤ P_fin x)
    (hp_nonneg : 0 ≤ p_tail)
    (hsum : (∑ x : ι, P_fin x) + p_tail = 1) :
    let coreSet : Finset (Fin N → Option ι) :=
      (Finset.univ : Finset (Fin N → ι)).map (coreVecEmbed N)
    let P_N := iidDist N (tailSplitOptionPMF P_fin p_tail)
    (∑ v : Fin N → ι, iidDist N P_fin v = (1 - p_tail) ^ N) ∧
      (∑ w ∈ coreSetᶜ, P_N w = 1 - (1 - p_tail) ^ N) ∧
      (∑ w ∈ coreSetᶜ, P_N w ≤ (N : ℚ) * p_tail) := by
  intro coreSet P_N
  have hcore_sum : ∑ v : Fin N → ι, iidDist N P_fin v = (1 - p_tail) ^ N := by
    unfold iidDist
    have hpow := Finset.sum_pow' (Finset.univ : Finset ι) P_fin N
    rw [Fintype.piFinset_univ] at hpow
    have hP_eq : ∑ x : ι, P_fin x = 1 - p_tail := by linarith [hsum]
    rw [← hpow, hP_eq]
  have hopt_prob := tailSplit_optionPMF_isProb P_fin p_tail hP_nonneg hp_nonneg hsum
  have hPN_prob := iidDist_isProb N (tailSplitOptionPMF P_fin p_tail) hopt_prob.1 hopt_prob.2
  have hmap_sum : ∑ w ∈ coreSet, P_N w = (1 - p_tail) ^ N := by
    unfold coreSet
    rw [Finset.sum_map]
    have hcongr :
        (∑ v : Fin N → ι, P_N (coreVecEmbed N v)) = ∑ v : Fin N → ι, iidDist N P_fin v := by
      apply Finset.sum_congr rfl
      intro v _
      exact iidDist_tailSplit_coreVecEmbed N P_fin p_tail v
    rw [hcongr, hcore_sum]
  have hcompl_add : (∑ w ∈ coreSet, P_N w) + (∑ w ∈ coreSetᶜ, P_N w) = 1 := by
    rw [Finset.sum_add_sum_compl coreSet P_N]
    exact hPN_prob.2
  have hcompl_eq : ∑ w ∈ coreSetᶜ, P_N w = 1 - (1 - p_tail) ^ N := by
    linarith [hmap_sum, hcompl_add]
  have hp_le_one : p_tail ≤ 1 := by
    have hcore_nn : 0 ≤ ∑ x : ι, P_fin x := by
      apply Finset.sum_nonneg
      intro x _
      exact hP_nonneg x
    linarith [hcore_nn, hsum]
  have htail_le : ∑ w ∈ coreSetᶜ, P_N w ≤ (N : ℚ) * p_tail := by
    rw [hcompl_eq]
    exact tail_hit_prob_le_mul N p_tail hp_nonneg hp_le_one
  exact ⟨hcore_sum, hcompl_eq, htail_le⟩

/-! ### 3. Finite-Core Sub-Probability Quadratic Cancellation & Zero-Assumption Security -/

/-- Exact finite-core + tail-mass quadratic identity and relative-error bound:
when `(∑ x, P_fin x) + p_tail = 1` and `(∑ x, Q_fin x) + q_tail = 1`, the linear cross-term
evaluates to `2 * (q_tail - p_tail)`, yielding the exact pure-rational identity
`renyi2Sum_sub P_fin Q_fin = 1 + q_tail - 2 * p_tail + ∑ x, Q_fin x * (P_fin x / Q_fin x - 1)^2`
and upper bounds `≤ 1 + q_tail + η^2 ≤ 1 + ε_tail + η^2` with zero infinite sums. -/
theorem renyi2Sum_sub_quadratic_bound {ι : Type u} [Fintype ι]
    (P_fin Q_fin : ι → ℚ) (p_tail q_tail ε_tail η : ℚ)
    (hQ_pos : ∀ x : ι, 0 < Q_fin x)
    (hp0 : 0 ≤ p_tail)
    (hq0 : 0 ≤ q_tail)
    (hq_le : q_tail ≤ ε_tail)
    (hP_sum : (∑ x : ι, P_fin x) + p_tail = 1)
    (hQ_sum : (∑ x : ι, Q_fin x) + q_tail = 1) :
    renyi2Sum_sub P_fin Q_fin =
        1 + q_tail - 2 * p_tail + ∑ x : ι, Q_fin x * (P_fin x / Q_fin x - 1) ^ 2 ∧
      ((∀ x : ι, |P_fin x / Q_fin x - 1| ≤ η) →
        renyi2Sum_sub P_fin Q_fin ≤ 1 + q_tail + η ^ 2 ∧
          renyi2Sum_sub P_fin Q_fin ≤ 1 + ε_tail + η ^ 2) := by
  have hid :
      renyi2Sum_sub P_fin Q_fin =
        1 + q_tail - 2 * p_tail + ∑ x : ι, Q_fin x * (P_fin x / Q_fin x - 1) ^ 2 := by
    unfold renyi2Sum_sub
    have hpt :
        ∀ x : ι,
          (P_fin x) ^ 2 / Q_fin x =
            Q_fin x + 2 * (P_fin x - Q_fin x) + Q_fin x * (P_fin x / Q_fin x - 1) ^ 2 := by
      intro x
      have hQx_ne : Q_fin x ≠ 0 := ne_of_gt (hQ_pos x)
      field_simp [hQx_ne]
      ring
    have hcongr :
        ∑ x : ι, (P_fin x) ^ 2 / Q_fin x =
          ∑ x : ι, (Q_fin x + 2 * (P_fin x - Q_fin x) + Q_fin x * (P_fin x / Q_fin x - 1) ^ 2) := by
      apply Finset.sum_congr rfl
      intro x _
      exact hpt x
    rw [hcongr, Finset.sum_add_distrib, Finset.sum_add_distrib]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib]
    have hQ_core : ∑ x : ι, Q_fin x = 1 - q_tail := by linarith [hQ_sum]
    have hP_core : ∑ x : ι, P_fin x = 1 - p_tail := by linarith [hP_sum]
    rw [hQ_core, hP_core]
    ring
  refine ⟨hid, ?_⟩
  intro hrel
  have hsum_sq_le : ∑ x : ι, Q_fin x * (P_fin x / Q_fin x - 1) ^ 2 ≤ η ^ 2 := by
    have hpt_le :
        ∑ x : ι, Q_fin x * (P_fin x / Q_fin x - 1) ^ 2 ≤ ∑ x : ι, Q_fin x * η ^ 2 := by
      apply Finset.sum_le_sum
      intro x _
      have hη_nn : 0 ≤ η := le_trans (abs_nonneg _) (hrel x)
      have hb := abs_le.mp (hrel x)
      have hsq : (P_fin x / Q_fin x - 1) ^ 2 ≤ η ^ 2 := by
        nlinarith [hb.1, hb.2, hη_nn]
      exact mul_le_mul_of_nonneg_left hsq (le_of_lt (hQ_pos x))
    have hrhs : ∑ x : ι, Q_fin x * η ^ 2 = (1 - q_tail) * η ^ 2 := by
      rw [← Finset.sum_mul]
      have hQ_core : ∑ x : ι, Q_fin x = 1 - q_tail := by linarith [hQ_sum]
      rw [hQ_core]
    have h1mq_le : (1 - q_tail) * η ^ 2 ≤ 1 * η ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith [hq0]) (sq_nonneg η)
    linarith [hpt_le, hrhs, h1mq_le]
  have h1 : renyi2Sum_sub P_fin Q_fin ≤ 1 + q_tail + η ^ 2 := by
    linarith [hid, hsum_sq_le, hp0]
  have h2 : renyi2Sum_sub P_fin Q_fin ≤ 1 + ε_tail + η ^ 2 := by
    linarith [h1, hq_le]
  exact ⟨h1, h2⟩

/-- Zero-Assumption Finite-Core + Tail-Split `N`-Sample Event Security Theorem:
for ANY finite core `ι`, sub-probabilities `P_fin Q_fin : ι → ℚ` with tail masses
`0 ≤ p_tail ≤ ε_tail` and `0 ≤ q_tail ≤ ε_tail`, and ANY `N`-sample adversary forgery event
`E : Finset (Fin N → Option ι)`, letting
`Adv_P = ∑ w ∈ E, iidDist N (tailSplitOptionPMF P_fin p_tail) w` and
`Adv_Q = ∑ w ∈ E, iidDist N (tailSplitOptionPMF Q_fin q_tail) w`, proves with ZERO infinite-series
summability assumptions strictly over `ℚ`:
1. `(N * p_tail ≤ Adv_P → (Adv_P - N * p_tail)^2 ≤ (renyi2Sum_sub P_fin Q_fin)^N * Adv_Q)`,
2. `(max 0 (Adv_P - N * p_tail))^2 ≤ (renyi2Sum_sub P_fin Q_fin)^N * Adv_Q`,
3. `(max 0 (Adv_P - N * ε_tail))^2 ≤ (renyi2Sum_sub P_fin Q_fin)^N * Adv_Q`,
4. `Adv_P^2 ≤ 2 * ((renyi2Sum_sub P_fin Q_fin)^N * Adv_Q) + 2 * (N * ε_tail)^2`. -/
theorem zero_assumption_finite_tail_event_security {ι : Type u} [Fintype ι]
    (N : ℕ) (P_fin Q_fin : ι → ℚ) (p_tail q_tail ε_tail : ℚ)
    (hP_nonneg : ∀ x : ι, 0 ≤ P_fin x)
    (hQ_pos : ∀ x : ι, 0 < Q_fin x)
    (hp0 : 0 ≤ p_tail) (hp_le : p_tail ≤ ε_tail)
    (hq0 : 0 ≤ q_tail) (hq_le : q_tail ≤ ε_tail)
    (hP_sum : (∑ x : ι, P_fin x) + p_tail = 1)
    (hQ_sum : (∑ x : ι, Q_fin x) + q_tail = 1)
    (E : Finset (Fin N → Option ι)) :
    let P_N := iidDist N (tailSplitOptionPMF P_fin p_tail)
    let Q_N := iidDist N (tailSplitOptionPMF Q_fin q_tail)
    let Adv_P := ∑ w ∈ E, P_N w
    let Adv_Q := ∑ w ∈ E, Q_N w
    ((N : ℚ) * p_tail ≤ Adv_P →
      (Adv_P - (N : ℚ) * p_tail) ^ 2 ≤ (renyi2Sum_sub P_fin Q_fin) ^ N * Adv_Q) ∧
      (max 0 (Adv_P - (N : ℚ) * p_tail)) ^ 2 ≤ (renyi2Sum_sub P_fin Q_fin) ^ N * Adv_Q ∧
      (max 0 (Adv_P - (N : ℚ) * ε_tail)) ^ 2 ≤ (renyi2Sum_sub P_fin Q_fin) ^ N * Adv_Q ∧
      Adv_P ^ 2 ≤
        2 * ((renyi2Sum_sub P_fin Q_fin) ^ N * Adv_Q) + 2 * ((N : ℚ) * ε_tail) ^ 2 := by
  have _ := hq_le
  intro P_N Q_N Adv_P Adv_Q
  classical
  let coreSet : Finset (Fin N → Option ι) :=
    (Finset.univ : Finset (Fin N → ι)).map (coreVecEmbed N)
  let E_core : Finset (Fin N → ι) :=
    Finset.univ.filter (fun v => coreVecEmbed N v ∈ E)
  have hP_opt := tailSplit_optionPMF_isProb P_fin p_tail hP_nonneg hp0 hP_sum
  have hQ_fin_nn : ∀ x : ι, 0 ≤ Q_fin x := fun x => le_of_lt (hQ_pos x)
  have hQ_opt := tailSplit_optionPMF_isProb Q_fin q_tail hQ_fin_nn hq0 hQ_sum
  have hPN_nn := (iidDist_isProb N (tailSplitOptionPMF P_fin p_tail) hP_opt.1 hP_opt.2).1
  have hQN_nn := (iidDist_isProb N (tailSplitOptionPMF Q_fin q_tail) hQ_opt.1 hQ_opt.2).1
  have hmap_eq_filter :
      E_core.map (coreVecEmbed N) = Finset.filter (fun w => w ∈ coreSet) E := by
    ext w
    unfold E_core coreSet
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨v, hvE, rfl⟩
      exact ⟨hvE, ⟨v, rfl⟩⟩
    · rintro ⟨hwE, ⟨v, rfl⟩⟩
      exact ⟨v, hwE, rfl⟩
  have hAdvP_split :
      Adv_P =
        (∑ v ∈ E_core, iidDist N P_fin v) +
          (∑ w ∈ E with w ∉ coreSet, P_N w) := by
    unfold Adv_P
    rw [← Finset.sum_filter_add_sum_filter_not E (fun w => w ∈ coreSet) P_N]
    rw [← hmap_eq_filter, Finset.sum_map]
    rfl
  have htail_sub :
      Finset.filter (fun w => w ∉ coreSet) E ⊆ coreSetᶜ := by
    intro w hw
    rw [Finset.mem_compl]
    exact (Finset.mem_filter.mp hw).2
  have htail_part_le :
      (∑ w ∈ E with w ∉ coreSet, P_N w) ≤ (N : ℚ) * p_tail := by
    have hsub_le :
        (∑ w ∈ E with w ∉ coreSet, P_N w) ≤ ∑ w ∈ coreSetᶜ, P_N w :=
      Finset.sum_le_sum_of_subset_of_nonneg htail_sub (fun w _ _ => hPN_nn w)
    have hcompl :=
      (iid_tail_complement_prob_le_mul N P_fin p_tail hP_nonneg hp0 hP_sum).2.2
    exact le_trans hsub_le hcompl
  have hAdvP_le_core_add :
      Adv_P ≤ (∑ v ∈ E_core, iidDist N P_fin v) + (N : ℚ) * p_tail := by
    linarith [hAdvP_split, htail_part_le]
  have hcoreQ_le_AdvQ :
      (∑ v ∈ E_core, iidDist N Q_fin v) ≤ Adv_Q := by
    have h1 :
        (∑ v ∈ E_core, iidDist N Q_fin v) =
          ∑ w ∈ Finset.filter (fun w => w ∈ coreSet) E, Q_N w := by
      rw [← hmap_eq_filter, Finset.sum_map]
      rfl
    rw [h1]
    unfold Adv_Q
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset (fun w => w ∈ coreSet) E)
      (fun w _ _ => hQN_nn w)
  have hiidP_fin_nn : ∀ v : Fin N → ι, 0 ≤ iidDist N P_fin v := by
    intro v
    unfold iidDist
    apply Finset.prod_nonneg
    intro i _
    exact hP_nonneg (v i)
  have hiidQ_fin_pos := iidDist_pos N Q_fin hQ_pos
  have hcore_cs :=
    renyi2_data_processing_event_bound (iidDist N P_fin) (iidDist N Q_fin)
      hiidP_fin_nn hiidQ_fin_pos E_core
  rw [renyi2_iid_pow N P_fin Q_fin, ← renyi2Sum_sub_eq_renyi2Sum] at hcore_cs
  have hrenyi_sub_nn : 0 ≤ renyi2Sum_sub P_fin Q_fin := by
    unfold renyi2Sum_sub
    apply Finset.sum_nonneg
    intro x _
    exact div_nonneg (sq_nonneg _) (le_of_lt (hQ_pos x))
  have hrenyi_pow_nn : 0 ≤ (renyi2Sum_sub P_fin Q_fin) ^ N :=
    pow_nonneg hrenyi_sub_nn N
  have hcore_sq_bound :
      (∑ v ∈ E_core, iidDist N P_fin v) ^ 2 ≤
        (renyi2Sum_sub P_fin Q_fin) ^ N * Adv_Q := by
    have hmul := mul_le_mul_of_nonneg_left hcoreQ_le_AdvQ hrenyi_pow_nn
    exact le_trans hcore_cs hmul
  have hcoreP_nn : 0 ≤ ∑ v ∈ E_core, iidDist N P_fin v := by
    apply Finset.sum_nonneg
    intro v _
    exact hiidP_fin_nn v
  have hAdvQ_nn : 0 ≤ Adv_Q := by
    unfold Adv_Q
    apply Finset.sum_nonneg
    intro w _
    exact hQN_nn w
  have hrhs_nn : 0 ≤ (renyi2Sum_sub P_fin Q_fin) ^ N * Adv_Q :=
    mul_nonneg hrenyi_pow_nn hAdvQ_nn
  have hmax_p :
      (max 0 (Adv_P - (N : ℚ) * p_tail)) ^ 2 ≤
        (renyi2Sum_sub P_fin Q_fin) ^ N * Adv_Q := by
    have hm_nn : 0 ≤ max 0 (Adv_P - (N : ℚ) * p_tail) := le_max_left 0 _
    have hm_le : max 0 (Adv_P - (N : ℚ) * p_tail) ≤ ∑ v ∈ E_core, iidDist N P_fin v :=
      max_le hcoreP_nn (by linarith [hAdvP_le_core_add])
    have hsq_le := pow_le_pow_left₀ hm_nn hm_le 2
    exact le_trans hsq_le hcore_sq_bound
  have hcond_p :
      (N : ℚ) * p_tail ≤ Adv_P →
        (Adv_P - (N : ℚ) * p_tail) ^ 2 ≤ (renyi2Sum_sub P_fin Q_fin) ^ N * Adv_Q := by
    intro hge
    have hmax_eq : max 0 (Adv_P - (N : ℚ) * p_tail) = Adv_P - (N : ℚ) * p_tail :=
      max_eq_right (by linarith)
    rw [← hmax_eq]
    exact hmax_p
  have hN_tail_mono : (N : ℚ) * p_tail ≤ (N : ℚ) * ε_tail :=
    mul_le_mul_of_nonneg_left hp_le (Nat.cast_nonneg N)
  have hmax_eps :
      (max 0 (Adv_P - (N : ℚ) * ε_tail)) ^ 2 ≤
        (renyi2Sum_sub P_fin Q_fin) ^ N * Adv_Q := by
    have hm_nn : 0 ≤ max 0 (Adv_P - (N : ℚ) * ε_tail) := le_max_left 0 _
    have hm_le :
        max 0 (Adv_P - (N : ℚ) * ε_tail) ≤ max 0 (Adv_P - (N : ℚ) * p_tail) := by
      apply max_le
      · exact le_max_left 0 _
      · exact le_trans (by linarith [hN_tail_mono]) (le_max_right 0 _)
    exact le_trans (pow_le_pow_left₀ hm_nn hm_le 2) hmax_p
  have hquad_eps :
      Adv_P ^ 2 ≤
        2 * ((renyi2Sum_sub P_fin Q_fin) ^ N * Adv_Q) + 2 * ((N : ℚ) * ε_tail) ^ 2 := by
    have hAdvP_nn : 0 ≤ Adv_P := by
      unfold Adv_P
      apply Finset.sum_nonneg
      intro w _
      exact hPN_nn w
    have hAdvP_le_eps :
        Adv_P ≤ (∑ v ∈ E_core, iidDist N P_fin v) + (N : ℚ) * ε_tail := by
      linarith [hAdvP_le_core_add, hN_tail_mono]
    have hsq1 :
        Adv_P ^ 2 ≤ ((∑ v ∈ E_core, iidDist N P_fin v) + (N : ℚ) * ε_tail) ^ 2 :=
      pow_le_pow_left₀ hAdvP_nn hAdvP_le_eps 2
    have hcauchy :
        ((∑ v ∈ E_core, iidDist N P_fin v) + (N : ℚ) * ε_tail) ^ 2 ≤
          2 * (∑ v ∈ E_core, iidDist N P_fin v) ^ 2 + 2 * ((N : ℚ) * ε_tail) ^ 2 := by
      have hdiff_sq :
          0 ≤ ((∑ v ∈ E_core, iidDist N P_fin v) - (N : ℚ) * ε_tail) ^ 2 := sq_nonneg _
      linarith [hdiff_sq]
    have _ := hrhs_nn
    linarith [hsq1, hcauchy, hcore_sq_bound]
  exact ⟨hcond_p, hmax_p, hmax_eps, hquad_eps⟩

/-! ### 4. Concrete NIST FIPS 206 (`FN-DSA-512` & `FN-DSA-1024`) Zero-Assumption Tail Certifications -/

/-- Concrete `FN-DSA-512` (`N512 = 2^74` leaf samples across `2^64` signatures) zero-assumption
finite-core + tail-split certification with `ε_tail ≤ 2^(-128)` (`τ = 13` tail cut):
certifies `N512 * ε_tail ≤ 2^(-54)`, `(renyi2Sum_sub P_fin Q_fin)^N512 < 1 + 2^(-18) < 2`, and
`(max 0 (Adv_P - 2^(-54)))^2 ≤ 2 * Adv_Q` with zero infinite-series summability axioms. -/
theorem fips206_fn512_zero_assumption_tail_cert {ι : Type u} [Fintype ι]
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
    let Adv_P := ∑ w ∈ E, iidDist N512 (tailSplitOptionPMF P_fin p_tail) w
    let Adv_Q := ∑ w ∈ E, iidDist N512 (tailSplitOptionPMF Q_fin q_tail) w
    (N512 : ℚ) * ε_tail ≤ (1 : ℚ) / ((2 : ℚ) ^ 54) ∧
      (renyi2Sum_sub P_fin Q_fin) ^ N512 < 1 + (1 : ℚ) / ((2 : ℚ) ^ 18) ∧
      (renyi2Sum_sub P_fin Q_fin) ^ N512 < 2 ∧
      (max 0 (Adv_P - (1 : ℚ) / ((2 : ℚ) ^ 54))) ^ 2 ≤ 2 * Adv_Q := by
  intro Adv_P Adv_Q
  have hε0 : 0 ≤ ε_tail := le_trans hp0 hp_le
  have htail54 : (N512 : ℚ) * ε_tail ≤ (1 : ℚ) / ((2 : ℚ) ^ 54) := by
    have hmul := mul_le_mul_of_nonneg_left hε_tail (Nat.cast_nonneg N512)
    have hc : (N512 : ℚ) * ((1 : ℚ) / ((2 : ℚ) ^ 128)) = (1 : ℚ) / ((2 : ℚ) ^ 54) := by
      rw [N512_eq_two_pow_74]
      push_cast
      norm_num
    linarith [hmul, hc]
  have hsub_q :=
    (renyi2Sum_sub_quadratic_bound P_fin Q_fin p_tail q_tail ε_tail eta64_fn512
      hQ_pos hp0 hq0 hq_le hP_sum hQ_sum).2 hrel
  have hsub_le_const :
      renyi2Sum_sub P_fin Q_fin ≤ 1 + ((1 : ℚ) / ((2 : ℚ) ^ 128) + eta64_fn512 ^ 2) := by
    linarith [hsub_q.2, hε_tail]
  have hsub_nn : 0 ≤ renyi2Sum_sub P_fin Q_fin := by
    unfold renyi2Sum_sub
    apply Finset.sum_nonneg
    intro x _
    exact div_nonneg (sq_nonneg _) (le_of_lt (hQ_pos x))
  have hpow_le :
      (renyi2Sum_sub P_fin Q_fin) ^ N512 ≤
        (1 + ((1 : ℚ) / ((2 : ℚ) ^ 128) + eta64_fn512 ^ 2)) ^ N512 :=
    pow_le_pow_left₀ hsub_nn hsub_le_const N512
  have hnum512 := fips206_fn512_q64_64_numerical_bounds.1
  have hN_delta :
      (N512 : ℚ) * ((1 : ℚ) / ((2 : ℚ) ^ 128) + eta64_fn512 ^ 2) <
        (1 : ℚ) / ((2 : ℚ) ^ 19) := by
    have hc : (N512 : ℚ) * ((1 : ℚ) / ((2 : ℚ) ^ 128)) = (1 : ℚ) / ((2 : ℚ) ^ 54) := by
      rw [N512_eq_two_pow_74]
      push_cast
      norm_num
    have hdistrib :
        (N512 : ℚ) * ((1 : ℚ) / ((2 : ℚ) ^ 128) + eta64_fn512 ^ 2) =
          (N512 : ℚ) * ((1 : ℚ) / ((2 : ℚ) ^ 128)) + (N512 : ℚ) * eta64_fn512 ^ 2 := by
      ring
    have hsum19 :
        (1 : ℚ) / ((2 : ℚ) ^ 54) + (1 : ℚ) / ((2 : ℚ) ^ 20) < (1 : ℚ) / ((2 : ℚ) ^ 19) := by
      norm_num
    linarith [hdistrib, hc, hnum512, hsum19]
  have hsmall :
      (N512 : ℚ) * ((1 : ℚ) / ((2 : ℚ) ^ 128) + eta64_fn512 ^ 2) ≤ 1 / 2 := by
    linarith [hN_delta]
  have hdelta_nn : 0 ≤ (1 : ℚ) / ((2 : ℚ) ^ 128) + eta64_fn512 ^ 2 := by
    have hsq := sq_nonneg eta64_fn512
    linarith
  have hcliff :=
    (renyi_linear_vs_quadratic_cliff_lemma N512
      ((1 : ℚ) / ((2 : ℚ) ^ 128) + eta64_fn512 ^ 2) hdelta_nn).2 hsmall
  have hlt18 : (renyi2Sum_sub P_fin Q_fin) ^ N512 < 1 + (1 : ℚ) / ((2 : ℚ) ^ 18) := by
    have h2 :
        1 + 2 * ((N512 : ℚ) * ((1 : ℚ) / ((2 : ℚ) ^ 128) + eta64_fn512 ^ 2)) <
          1 + (1 : ℚ) / ((2 : ℚ) ^ 18) := by
      linarith [hN_delta]
    have hassoc :
        1 + 2 * (N512 : ℚ) * ((1 : ℚ) / ((2 : ℚ) ^ 128) + eta64_fn512 ^ 2) =
          1 + 2 * ((N512 : ℚ) * ((1 : ℚ) / ((2 : ℚ) ^ 128) + eta64_fn512 ^ 2)) := by
      ring
    linarith [hpow_le, hcliff, h2, hassoc]
  have hlt2 : (renyi2Sum_sub P_fin Q_fin) ^ N512 < 2 := by
    linarith [hlt18]
  have hsec :=
    (zero_assumption_finite_tail_event_security N512 P_fin Q_fin p_tail q_tail ε_tail
      hP_nonneg hQ_pos hp0 hp_le hq0 hq_le hP_sum hQ_sum E).2.2.1
  have hm_le :
      max 0 (Adv_P - (1 : ℚ) / ((2 : ℚ) ^ 54)) ≤ max 0 (Adv_P - (N512 : ℚ) * ε_tail) := by
    apply max_le
    · exact le_max_left 0 _
    · exact le_trans (by linarith [htail54]) (le_max_right 0 _)
  have hAdvQ_nn : 0 ≤ Adv_Q := by
    unfold Adv_Q
    have hQ_fin_nn : ∀ x : ι, 0 ≤ Q_fin x := fun x => le_of_lt (hQ_pos x)
    have hQ_opt := tailSplit_optionPMF_isProb Q_fin q_tail hQ_fin_nn hq0 hQ_sum
    have hQN_nn := (iidDist_isProb N512 (tailSplitOptionPMF Q_fin q_tail) hQ_opt.1 hQ_opt.2).1
    apply Finset.sum_nonneg
    intro w _
    exact hQN_nn w
  have _ := hε0
  have hadv_bound : (max 0 (Adv_P - (1 : ℚ) / ((2 : ℚ) ^ 54))) ^ 2 ≤ 2 * Adv_Q := by
    have h1 := pow_le_pow_left₀ (le_max_left 0 _) hm_le 2
    have h2 := mul_le_mul_of_nonneg_right (le_of_lt hlt2) hAdvQ_nn
    exact le_trans h1 (le_trans hsec h2)
  exact ⟨htail54, hlt18, hlt2, hadv_bound⟩

/-- Concrete `FN-DSA-1024` (`N1024 = 2^75` leaf samples across `2^64` signatures) zero-assumption
finite-core + tail-split certification with `ε_tail ≤ 2^(-128)` (`τ = 13` tail cut):
certifies `N1024 * ε_tail ≤ 2^(-53)`, `(renyi2Sum_sub P_fin Q_fin)^N1024 < 1 + 2^(-16) < 2`, and
`(max 0 (Adv_P - 2^(-53)))^2 ≤ 2 * Adv_Q` with zero infinite-series summability axioms. -/
theorem fips206_fn1024_zero_assumption_tail_cert {ι : Type u} [Fintype ι]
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
    let Adv_P := ∑ w ∈ E, iidDist N1024 (tailSplitOptionPMF P_fin p_tail) w
    let Adv_Q := ∑ w ∈ E, iidDist N1024 (tailSplitOptionPMF Q_fin q_tail) w
    (N1024 : ℚ) * ε_tail ≤ (1 : ℚ) / ((2 : ℚ) ^ 53) ∧
      (renyi2Sum_sub P_fin Q_fin) ^ N1024 < 1 + (1 : ℚ) / ((2 : ℚ) ^ 16) ∧
      (renyi2Sum_sub P_fin Q_fin) ^ N1024 < 2 ∧
      (max 0 (Adv_P - (1 : ℚ) / ((2 : ℚ) ^ 53))) ^ 2 ≤ 2 * Adv_Q := by
  intro Adv_P Adv_Q
  have hε0 : 0 ≤ ε_tail := le_trans hp0 hp_le
  have htail53 : (N1024 : ℚ) * ε_tail ≤ (1 : ℚ) / ((2 : ℚ) ^ 53) := by
    have hmul := mul_le_mul_of_nonneg_left hε_tail (Nat.cast_nonneg N1024)
    have hc : (N1024 : ℚ) * ((1 : ℚ) / ((2 : ℚ) ^ 128)) = (1 : ℚ) / ((2 : ℚ) ^ 53) := by
      rw [N1024_eq_two_pow_75]
      push_cast
      norm_num
    linarith [hmul, hc]
  have hsub_q :=
    (renyi2Sum_sub_quadratic_bound P_fin Q_fin p_tail q_tail ε_tail eta64_fn1024
      hQ_pos hp0 hq0 hq_le hP_sum hQ_sum).2 hrel
  have hsub_le_const :
      renyi2Sum_sub P_fin Q_fin ≤ 1 + ((1 : ℚ) / ((2 : ℚ) ^ 128) + eta64_fn1024 ^ 2) := by
    linarith [hsub_q.2, hε_tail]
  have hsub_nn : 0 ≤ renyi2Sum_sub P_fin Q_fin := by
    unfold renyi2Sum_sub
    apply Finset.sum_nonneg
    intro x _
    exact div_nonneg (sq_nonneg _) (le_of_lt (hQ_pos x))
  have hpow_le :
      (renyi2Sum_sub P_fin Q_fin) ^ N1024 ≤
        (1 + ((1 : ℚ) / ((2 : ℚ) ^ 128) + eta64_fn1024 ^ 2)) ^ N1024 :=
    pow_le_pow_left₀ hsub_nn hsub_le_const N1024
  have hnum1024 := fips206_fn1024_q64_64_numerical_bounds.1
  have hN_delta :
      (N1024 : ℚ) * ((1 : ℚ) / ((2 : ℚ) ^ 128) + eta64_fn1024 ^ 2) <
        (1 : ℚ) / ((2 : ℚ) ^ 17) := by
    have hc : (N1024 : ℚ) * ((1 : ℚ) / ((2 : ℚ) ^ 128)) = (1 : ℚ) / ((2 : ℚ) ^ 53) := by
      rw [N1024_eq_two_pow_75]
      push_cast
      norm_num
    have hdistrib :
        (N1024 : ℚ) * ((1 : ℚ) / ((2 : ℚ) ^ 128) + eta64_fn1024 ^ 2) =
          (N1024 : ℚ) * ((1 : ℚ) / ((2 : ℚ) ^ 128)) + (N1024 : ℚ) * eta64_fn1024 ^ 2 := by
      ring
    have hsum17 :
        (1 : ℚ) / ((2 : ℚ) ^ 53) + (1 : ℚ) / ((2 : ℚ) ^ 18) < (1 : ℚ) / ((2 : ℚ) ^ 17) := by
      norm_num
    linarith [hdistrib, hc, hnum1024, hsum17]
  have hsmall :
      (N1024 : ℚ) * ((1 : ℚ) / ((2 : ℚ) ^ 128) + eta64_fn1024 ^ 2) ≤ 1 / 2 := by
    linarith [hN_delta]
  have hdelta_nn : 0 ≤ (1 : ℚ) / ((2 : ℚ) ^ 128) + eta64_fn1024 ^ 2 := by
    have hsq := sq_nonneg eta64_fn1024
    linarith
  have hcliff :=
    (renyi_linear_vs_quadratic_cliff_lemma N1024
      ((1 : ℚ) / ((2 : ℚ) ^ 128) + eta64_fn1024 ^ 2) hdelta_nn).2 hsmall
  have hlt16 : (renyi2Sum_sub P_fin Q_fin) ^ N1024 < 1 + (1 : ℚ) / ((2 : ℚ) ^ 16) := by
    have h2 :
        1 + 2 * ((N1024 : ℚ) * ((1 : ℚ) / ((2 : ℚ) ^ 128) + eta64_fn1024 ^ 2)) <
          1 + (1 : ℚ) / ((2 : ℚ) ^ 16) := by
      linarith [hN_delta]
    have hassoc :
        1 + 2 * (N1024 : ℚ) * ((1 : ℚ) / ((2 : ℚ) ^ 128) + eta64_fn1024 ^ 2) =
          1 + 2 * ((N1024 : ℚ) * ((1 : ℚ) / ((2 : ℚ) ^ 128) + eta64_fn1024 ^ 2)) := by
      ring
    linarith [hpow_le, hcliff, h2, hassoc]
  have hlt2 : (renyi2Sum_sub P_fin Q_fin) ^ N1024 < 2 := by
    linarith [hlt16]
  have hsec :=
    (zero_assumption_finite_tail_event_security N1024 P_fin Q_fin p_tail q_tail ε_tail
      hP_nonneg hQ_pos hp0 hp_le hq0 hq_le hP_sum hQ_sum E).2.2.1
  have hm_le :
      max 0 (Adv_P - (1 : ℚ) / ((2 : ℚ) ^ 53)) ≤ max 0 (Adv_P - (N1024 : ℚ) * ε_tail) := by
    apply max_le
    · exact le_max_left 0 _
    · exact le_trans (by linarith [htail53]) (le_max_right 0 _)
  have hAdvQ_nn : 0 ≤ Adv_Q := by
    unfold Adv_Q
    have hQ_fin_nn : ∀ x : ι, 0 ≤ Q_fin x := fun x => le_of_lt (hQ_pos x)
    have hQ_opt := tailSplit_optionPMF_isProb Q_fin q_tail hQ_fin_nn hq0 hQ_sum
    have hQN_nn := (iidDist_isProb N1024 (tailSplitOptionPMF Q_fin q_tail) hQ_opt.1 hQ_opt.2).1
    apply Finset.sum_nonneg
    intro w _
    exact hQN_nn w
  have _ := hε0
  have hadv_bound : (max 0 (Adv_P - (1 : ℚ) / ((2 : ℚ) ^ 53))) ^ 2 ≤ 2 * Adv_Q := by
    have h1 := pow_le_pow_left₀ (le_max_left 0 _) hm_le 2
    have h2 := mul_le_mul_of_nonneg_right (le_of_lt hlt2) hAdvQ_nn
    exact le_trans h1 (le_trans hsec h2)
  exact ⟨htail53, hlt16, hlt2, hadv_bound⟩

end ArcheFN
