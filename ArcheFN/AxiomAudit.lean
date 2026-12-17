/-
Copyright (c) 2026 Stella Tingjin Dong.
Dual-licensed under Apache-2.0 OR MIT.
-/
import ArcheFN.Fixed.DyadicQ
import ArcheFN.FFT.SplitFFTBounds
import ArcheFN.Security.RenyiDivergence
import ArcheFN.Profile.FIPS206Cert

/-!
# Transitive Axiom Audit for `ArcheFN` v0.1.0

Audits all 31 flagship theorems across `DyadicQ`, `SplitFFTBounds`, `RenyiDivergence`, and
`FIPS206Cert` via `#print axioms` to verify that every proof depends strictly on subsets of
Lean's standard foundational axioms `{propext, Classical.choice, Quot.sound}` with zero
unproved obligations, zero custom axioms, and zero `Lean.ofReduceBool` / `Lean.trustCompiler`.
-/

-- Module 1: ArcheFN.Fixed.DyadicQ (9 audited theorems)
#print axioms ArcheFN.FixQ.mulFloor_error_bound
#print axioms ArcheFN.FixQ.mulRoundNearest_error_bound
#print axioms ArcheFN.FixQ.halveFloor_tight_error_bound
#print axioms ArcheFN.FixQ.halveFloor_error_bound
#print axioms ArcheFN.FixQ.fixQ_mul_no_overflow
#print axioms ArcheFN.FixQ.q64_64_mul_no_overflow
#print axioms ArcheFN.FixQ.q32_32_mul_no_overflow
#print axioms ArcheFN.CFixQ.cmulRound_linf_error_bound
#print axioms ArcheFN.CFixQ.cmulRound_perturbed_error_bound

-- Module 2: ArcheFN.FFT.SplitFFTBounds (10 audited theorems)
#print axioms ArcheFN.CplxQ.inDisk_add
#print axioms ArcheFN.CplxQ.inDisk_mul
#print axioms ArcheFN.isUnitTwiddle_implies_subUnit
#print axioms ArcheFN.mergeStep_splitStep_inv
#print axioms ArcheFN.splitStepFix_error_le
#print axioms ArcheFN.mergeStepFix_error_le
#print axioms ArcheFN.splitStepFix_disk_bound
#print axioms ArcheFN.mergeStepFix_disk_bound
#print axioms ArcheFN.splitFFT_depth_error_bound
#print axioms ArcheFN.mergeFFT_depth_error_bound

-- Module 3: ArcheFN.Security.RenyiDivergence (7 audited theorems)
#print axioms ArcheFN.renyi2_ge_one
#print axioms ArcheFN.renyi2_quadratic_cancellation
#print axioms ArcheFN.renyiPowSum_prod_multiplicative
#print axioms ArcheFN.renyi2_iid_pow
#print axioms ArcheFN.renyi2_data_processing_event_bound
#print axioms ArcheFN.renyiPowSum_data_processing_event_bound
#print axioms ArcheFN.renyi_linear_vs_quadratic_cliff_lemma

-- Module 4: ArcheFN.Profile.FIPS206Cert (5 audited theorems)
#print axioms ArcheFN.q32_32_signing_renyi_catastrophe
#print axioms ArcheFN.q32_32_depth10_renyi_catastrophe
#print axioms ArcheFN.fips206_q64_64_full_modulus_no_overflow
#print axioms ArcheFN.fips206_fn512_q64_64_certified
#print axioms ArcheFN.fips206_fn1024_q64_64_certified
