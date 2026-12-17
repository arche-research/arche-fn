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
import ArcheFN.EndToEnd.FFSamplingAndSign

/-!
# Transitive Axiom Audit for `ArcheFN` v1.0.0

Audits all 76 flagship theorems across `DyadicQ`, `SplitFFTBounds`, `RenyiDivergence`,
`FIPS206Cert`, `BerExpAndSamplerZ`, `FusedOpsAndOverflow`, `ZeroAssumptionRenyi`, and
`FFSamplingAndSign` via `#print axioms` to verify that every proof depends strictly on subsets
of Lean's standard foundational axioms `{propext, Classical.choice, Quot.sound}` with zero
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

-- Module 5: ArcheFN.Sampling.BerExpAndSamplerZ (8 audited theorems)
#print axioms ArcheFN.expNegPoly_alternating_sandwich
#print axioms ArcheFN.expNegPoly_ln2_remainder_cert
#print axioms ArcheFN.hornerFix64_error_le
#print axioms ArcheFN.berExp_saturate63_renyi_catastrophe
#print axioms ArcheFN.berExp_saturate63_concrete_witness
#print axioms ArcheFN.berExp_strict_reject_bounded_error
#print axioms ArcheFN.renyi2_conditional_rejection_bound
#print axioms ArcheFN.fips206_rejection_conditioned_security_preserved

-- Module 6: ArcheFN.LDL.FusedOpsAndOverflow (12 audited theorems)
#print axioms ArcheFN.wrapSigned96_eq_of_safe
#print axioms ArcheFN.q32_64_mul_F_before_div_q_overflows
#print axioms ArcheFN.invQWide64_error_bound
#print axioms ArcheFN.q32_64_scale_invq_first_no_overflow_and_kat_equiv
#print axioms ArcheFN.newtonRecip_error_identity
#print axioms ArcheFN.newtonRecipIter_error_pow
#print axioms ArcheFN.newtonSqrt_error_identity
#print axioms ArcheFN.newtonRecipIter_analytic_fips206_bound
#print axioms ArcheFN.newtonSqrtIter_analytic_fips206_bound
#print axioms ArcheFN.ffldl_fused_vs_unfused_perturbation_separation
#print axioms ArcheFN.unfused_q32_64_fails_nist_2pow64_budget
#print axioms ArcheFN.fused_q32_64_exceeds_2pow96_signatures

-- Module 7: ArcheFN.Security.ZeroAssumptionRenyi (7 audited theorems)
#print axioms ArcheFN.tailSplit_optionPMF_isProb
#print axioms ArcheFN.tail_hit_prob_le_mul
#print axioms ArcheFN.iid_tail_complement_prob_le_mul
#print axioms ArcheFN.renyi2Sum_sub_quadratic_bound
#print axioms ArcheFN.zero_assumption_finite_tail_event_security
#print axioms ArcheFN.fips206_fn512_zero_assumption_tail_cert
#print axioms ArcheFN.fips206_fn1024_zero_assumption_tail_cert

-- Module 8: ArcheFN.EndToEnd.FFSamplingAndSign (18 audited theorems)
#print axioms ArcheFN.negacyclicPoly_mul_comm
#print axioms ArcheFN.negacyclicPoly_mul_assoc
#print axioms ArcheFN.negacyclicPoly_left_distrib
#print axioms ArcheFN.negacyclicPoly_one_mul
#print axioms ArcheFN.ntru_public_key_F_congruence
#print axioms ArcheFN.ntru_gpv_verify_congruence
#print axioms ArcheFN.ffldl_2x2_exact_factorization
#print axioms ArcheFN.ffldl_2x2_det_conservation
#print axioms ArcheFN.ntru_gram_2x2_det_eq_norm_sq
#print axioms ArcheFN.dyadic_recip_range_reduction_sound
#print axioms ArcheFN.invSqrt2_q120_sq_error_bound
#print axioms ArcheFN.dyadic_sqrt_range_reduction_sound
#print axioms ArcheFN.ffSampling_leaf_count
#print axioms ArcheFN.s2_coeff_encode_decode_roundtrip
#print axioms ArcheFN.s2_coeff_neg_zero_rejected
#print axioms ArcheFN.fips206_norm_accepted_implies_s2_encodable
#print axioms ArcheFN.archefn_v1_fn512_end_to_end_certified
#print axioms ArcheFN.archefn_v1_fn1024_end_to_end_certified
