import CQL
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Probability.Martingale.OptionalStopping
import Mathlib.Probability.Martingale.Convergence

-- Read-only declaration probe. No conjectures, definitions or proofs.

-- W01. Pathwise accounting and the physical event
#check CQL.learningStatistic_eq_mul
#print axioms CQL.learningStatistic_eq_mul
#check CQL.learningStatistic_eq_rewardSum_div
#print axioms CQL.learningStatistic_eq_rewardSum_div
#check CQL.Probability.ObjectiveSampling.activeChoices
#print axioms CQL.Probability.ObjectiveSampling.activeChoices
#check CQL.Probability.retainedFrequency_mul_value
#print axioms CQL.Probability.retainedFrequency_mul_value

-- W02. Compactness, invariance, scalar image and the derivative
#check CQL.Probability.ObjectiveSampling.compact_joint_path
#print axioms CQL.Probability.ObjectiveSampling.compact_joint_path
#check CQL.Probability.ObjectiveSampling.jointLimitSet
#print axioms CQL.Probability.ObjectiveSampling.jointLimitSet
#check IsCompact.tendsto_subseq
#print axioms IsCompact.tendsto_subseq
#check MapClusterPt.tendsto_subseq
#print axioms MapClusterPt.tendsto_subseq
#check IsCompact.tendsto_nhds_of_unique_mapClusterPt
#print axioms IsCompact.tendsto_nhds_of_unique_mapClusterPt
#check eq_Icc_csInf_csSup_of_connected_bdd_closed
#print axioms eq_Icc_csInf_csSup_of_connected_bdd_closed
#check CQL.jointFlow_trajectory
#print axioms CQL.jointFlow_trajectory
#check CQL.IsJointTrajectoryOn.toSufficient
#print axioms CQL.IsJointTrajectoryOn.toSufficient
#check CQL.sufficientDrift_at_weightedValuation
#print axioms CQL.sufficientDrift_at_weightedValuation
#check CQL.welfare_eq_sum_profileRewardMass
#print axioms CQL.welfare_eq_sum_profileRewardMass
#check IsLocalExtr.hasDerivAt_eq_zero
#print axioms IsLocalExtr.hasDerivAt_eq_zero

-- W03. Positive ranking weights and welfare
#check CQL.plackettLuceWeight_pos
#print axioms CQL.plackettLuceWeight_pos
#check CQL.logitProfile_rankingMixture
#print axioms CQL.logitProfile_rankingMixture
#check CQL.RankingMixture.welfare_eq
#print axioms CQL.RankingMixture.welfare_eq
#check CQL.isGreatest_rankingWelfare
#print axioms CQL.isGreatest_rankingWelfare

-- W04. Finite intervals and a periodic forcing
#check CQL.relaxation_integral_eq
#print axioms CQL.relaxation_integral_eq
#check Function.Periodic.intervalIntegral_add_eq
#print axioms Function.Periodic.intervalIntegral_add_eq
#check intervalIntegral.integral_mono_on
#print axioms intervalIntegral.integral_mono_on

-- W05. Retained mesh and shifted integral comparison
#check CQL.Probability.retainedMesh
#print axioms CQL.Probability.retainedMesh
#check CQL.harmonicMesh_step
#print axioms CQL.harmonicMesh_step
#check AntitoneOn.integral_le_sum_Ico
#print axioms AntitoneOn.integral_le_sum_Ico
#check AntitoneOn.sum_le_integral_Ico
#print axioms AntitoneOn.sum_le_integral_Ico
#check integral_one_div_of_pos
#print axioms integral_one_div_of_pos
#check intervalIntegral.integral_comp_add_left
#print axioms intervalIntegral.integral_comp_add_left
#check tendsto_nat_floor_mul_atTop
#print axioms tendsto_nat_floor_mul_atTop
#check tendsto_nat_floor_mul_div_atTop
#print axioms tendsto_nat_floor_mul_div_atTop

-- W06 and W07. Centered scope and the support chart
#check CQL.Cycling.exists_unique_forward_attracting_plane
#print axioms CQL.Cycling.exists_unique_forward_attracting_plane
#check CQL.Cycling.isSVE_iff_zero
#print axioms CQL.Cycling.isSVE_iff_zero
#check CQL.Cycling.above_eight
#print axioms CQL.Cycling.above_eight
#check CQL.parameterChart
#print axioms CQL.parameterChart

-- B.1. Local continuation and the equal-dimensional Sard lemma
#check CQL.exists_analyticOnNhd_assessment_extension
#print axioms CQL.exists_analyticOnNhd_assessment_extension
#check AnalyticAt.contDiffAt
#print axioms AnalyticAt.contDiffAt
#check ContDiffAt.eventually_apply_eq_iff_implicitFunction
#print axioms ContDiffAt.eventually_apply_eq_iff_implicitFunction
#check ContDiffAt.contDiffAt_implicitFunction
#print axioms ContDiffAt.contDiffAt_implicitFunction
#check ContDiffAt.analyticAt
#print axioms ContDiffAt.analyticAt
#check MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero
#print axioms MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero

-- C.5, B.5, D.4, D.10 and A.10. Partial inputs
#check CQL.finite_oneClassField_zeros
#print axioms CQL.finite_oneClassField_zeros
#check ContractingWith.isFixedPt_fixedPoint_iterate
#print axioms ContractingWith.isFixedPt_fixedPoint_iterate
#check CQL.stablePersistence_of_fullSingletons
#print axioms CQL.stablePersistence_of_fullSingletons
#check CQL.HighSingleton.covarianceOnBox
#print axioms CQL.HighSingleton.covarianceOnBox
#check CQL.Probability.RewardMoments.primitiveSquareTails
#print axioms CQL.Probability.RewardMoments.primitiveSquareTails
#check MeasureTheory.maximal_ineq
#print axioms MeasureTheory.maximal_ineq
#check MeasureTheory.Integrable.tendsto_ae_condExp
#print axioms MeasureTheory.Integrable.tendsto_ae_condExp
#check CQL.jointTangentJacobian_hyperbolicity_and_unstable_count
#print axioms CQL.jointTangentJacobian_hyperbolicity_and_unstable_count
