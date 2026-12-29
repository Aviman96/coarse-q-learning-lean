module

public import CQL.ProjectedCycles.Reduction

/-!
# Off-plane tracking and exact planar limits

No error bound on a possibly unbounded vector field is assumed.
Reconstruction agrees with every cluster point of the joint dynamics.
-/

@[expose] public section
noncomputable section
namespace CQL.Cycling.Robust
open Set Filter Metric
open scoped Topology
variable {θ : Θ} {β : Sensitivity} {K : Set Joint} {Z : ℝ → Joint}
  {q : ℝ × ℝ} {w : Joint} {b : ℝ}

theorem projected_tracking (hk : IsCompact K) (hd : K ⊆ jointStateDomain Classes)
    (he : ∀ᶠ t in atTop, Z t ∈ K) (hc : IsJointChainSet θ.tree β (realTimeLimits Z))
    (ht : TracksAllWindows (jointFlow θ.tree β) Z) :
    TracksAllWindows (θ.reducedFlow β) (θ.project ∘ Z) ∧
    realTimeLimits (θ.project ∘ Z) = θ.project '' realTimeLimits Z ∧
    PlanarChains.Internal Square (θ.field β) (realTimeLimits (θ.project ∘ Z)) (θ.reducedFlow β) := by
  have hl : realTimeLimits (θ.project ∘ Z) = θ.project '' realTimeLimits Z :=
    continuous_realTimeLimits hk he θ.continuous_project (.of_forall fun _ => rfl)
  exact ⟨ht.project_limit hk he (fun b => jointFlow_continuousOn_compact _ _ b hk hd)
    θ.continuous_project (θ.reduced_continuous β hd)
    (fun _ hz t _ => (θ.reduction hc hz t).symm),hl,hl.symm ▸ θ.internal hc⟩

theorem deterministic_tracking (hz : IsJointTrajectoryOn θ.tree β Z (Ici 0)) :
    TracksAllWindows (θ.reducedFlow β) (θ.project ∘ Z) ∧
    realTimeLimits (θ.project ∘ Z) = θ.project '' realTimeLimits Z ∧
    PlanarChains.Internal Square (θ.field β) (realTimeLimits (θ.project ∘ Z)) (θ.reducedFlow β) := by
  obtain ⟨L,hk,hd,hm⟩ := hz.compact_containment
  refine projected_tracking hk hd ((eventually_ge_atTop (0:ℝ)).mono fun _ ht => hm ht)
    hz.isJointChainSet ?_
  intro _ _ ε hε
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  intro s hs
  have ha := hz.1 (show (0:ℝ) ∈ Ici 0 from le_rfl)
  have he := jointFlow_unique _ _ ha rfl hz
  rw [he (show t+s ∈ Ici 0 from add_nonneg ht hs.1),he ht,add_comm]
  simpa only [jointFlow_add _ _ ha hs.1 ht,dist_self] using hε

theorem statistic_tracking (hz : IsSufficientTrajectoryOn θ.tree β Z (Ici 0)) :
    TracksAllWindows (θ.reducedFlow β) (θ.readPlane ∘ Z) ∧
    PlanarChains.Internal Square (θ.field β) (realTimeLimits (θ.readPlane ∘ Z)) (θ.reducedFlow β) := by
  obtain ⟨ha,_,hb⟩ := deterministic_tracking (θ := θ) hz.toJoint
  exact ⟨ha,hb⟩

end CQL.Cycling.Robust
