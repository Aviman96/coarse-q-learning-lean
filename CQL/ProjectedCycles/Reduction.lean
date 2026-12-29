module

public import CQL.ProjectedCycles.Tracking
public import CQL.JointCycle.Persistent

/-!
# Reduction before reaching the limit

The planar flow starts at the projection of the current physical state.
This defines a valid solution even for feasible starts outside the open
unit square. Its initial discrepancy is exactly zero.
-/

@[expose] public section
noncomputable section
namespace CQL.Cycling.Robust
open Set Filter Metric
open scoped Topology
variable {θ : Θ} {β : Sensitivity} {K : Set Joint} {Z : ℝ → Joint}
  {q : ℝ × ℝ} {w : Joint} {b : ℝ}

namespace Θ
variable (θ)

theorem lifted_start (hw : w ∈ jointStateDomain Classes) :
    θ.plane (θ.project w) ∈ sufficientStateDomain Classes := by
  apply (θ.plane_admissible _).mpr
  rw [θ.freq_project hw]
  exact hw.2.1

theorem reduced_solution (hq : ∀ s, 0 < θ.freq q s) (β : Sensitivity) :
    θ.reducedFlow β 0 q = q ∧
    IsIntegralCurveOn (fun t => θ.reducedFlow β t q) (fun _ => θ.field β) (Ici 0) := by
  have hp := (θ.plane_admissible q).mpr hq
  have hd : θ.reconstruct q ∈ jointStateDomain Classes :=
    (sufficientToJoint_mem_iff _).mpr hp
  have hz := jointFlow_trajectory θ.tree β hd
  refine ⟨by rw [reducedFlow,jointFlow_zero _ _ hd,θ.project_reconstruct],
    fun _ ht => θ.planar_flow hz ?_ ht⟩
  intro s
  rw [jointFlow_zero _ _ hd,reconstruct,← θ.errors_joint hp,θ.errors_plane]
  rfl

theorem reduced_continuous (β : Sensitivity) (hd : K ⊆ jointStateDomain Classes) (b : ℝ) :
    ContinuousOn (fun p : ℝ × Joint => θ.reducedFlow β p.1 (θ.project p.2))
      (Icc 0 b ×ˢ K) := by
  have hc : ContinuousOn (θ.reconstruct ∘ θ.project) K := by
    intro w hw
    exact ((differentiableAt_sufficientToJoint (w := θ.plane (θ.project w))
      (mem_positiveFrequencyDomain.mpr (θ.lifted_start (hd hw)).1.1)).continuousAt.comp (f := θ.plane ∘ θ.project)
      ((θ.plane_continuous.comp θ.continuous_project).continuousAt (x := w))).continuousWithinAt
  refine θ.continuous_project.comp_continuousOn
    ((jointFlow_continuousOn θ.tree β).comp
      (f := fun p : ℝ × Joint => (p.1,θ.reconstruct (θ.project p.2)))
      (continuous_fst.continuousOn.prodMk (hc.comp continuous_snd.continuousOn
        (fun _ hp => hp.2))) ?_)
  exact fun _ hp => ⟨hp.1.1,(sufficientToJoint_mem_iff _).mpr (θ.lifted_start (hd hp.2))⟩

end Θ
end CQL.Cycling.Robust
