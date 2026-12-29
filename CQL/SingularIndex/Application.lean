module

public import CQL.SingularIndex.Kernel
public import CQL.WitnessTree.Physical

/-!
# An isolated, jointly essential SVE of index zero

Appendix B.1 of December 24. The kernel, index and neighborhoods all
refer to the original residual on the eighteen valuation coordinates.
-/

@[expose] public section
noncomputable section
namespace CQL.SingularIndex
open WitnessTree WitnessTree.Physical Module

theorem essential_index_zero :
    Fintype.card Label = 18 ∧ Fintype.card (Menu support) = 15 ∧
    (∀ a : Incidence support, ∃! ψ, 0 < (implementation params).mass ψ ∧ a ∈ ψ.val) ∧
    (∀ m : Menu support, (implementation params).mass (pack m) = 1/15) ∧
    (∀ a : Incidence support, (implementation params).mean a = params.payoff a) ∧
    IsSVE model 1 origin ∧
    (∃ r > (0:ℝ), ∀ v ∈ Metric.closedBall origin r, IsSVE model 1 v → v = origin) ∧
    finrank ℝ (LinearMap.ker (fderiv ℝ (Regularity.residual model 1) origin).toLinearMap) = 3 ∧
    FoldIndex.JointEssential model 1 origin ∧ Degree.equilibriumIndex model 1 origin = 0 :=
  ⟨sizes.1,sizes.2,example_realization.1,example_realization.2.1,example_realization.2.2,
    origin_sve,isolated,corank,joint_essential,index_vanishes⟩

end CQL.SingularIndex
