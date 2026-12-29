module

public import CQL.JointCycle.Plane

/-!
# Classification of arbitrary compact joint chain sets

The orbit may depend on the set. The result uses the exact image of
the joint set and the projection inverse on that set. It applies
equally to deterministic and stochastic limit sets once their compact
invariance and internal chain properties have been proved.
-/

@[expose] public section
noncomputable section
namespace CQL.Cycling.Robust
open Set Filter
open scoped Topology
variable {θ : Θ} {β : Sensitivity} {V : Valuation Classes}
  {K : Set Joint} {w γ : ℝ → Joint} {z : Joint} {p : ℝ → ℝ × ℝ}

theorem SourceData.chain_classification (h : SourceData θ β V)
    (hk : IsJointChainSet θ.tree β K) :
    K = {(V,propensity θ.tree β V)} ∨ ∃ p T, LiftedCycle θ β K p T := by
  have ho := HasCompactJointOrbits.of_invariant hk.compact hk.domain hk.invariant
  have he : K = θ.reconstruct '' (θ.project '' K) := by
    apply Subset.antisymm
    · intro z hz
      exact ⟨_,mem_image_of_mem _ hz,θ.reconstruct_project ho hz⟩
    · rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
      rwa [θ.reconstruct_project ho hz]
  rcases (θ.internal hk).classify h.source_field with hs | ⟨p,T,hT,hp,hper,hn,hs⟩
  · left
    rw [hs,image_singleton,θ.reconstruct_sve h.equilibrium] at he
    exact he
  · right
    refine ⟨p,T,hT,hp.mem,hp.curve,hper,hn,?_⟩
    rw [hs,← range_comp] at he
    exact he

theorem SourceData.chain_images (h : SourceData θ β V)
    (hk : IsJointChainSet θ.tree β K) (hn : K ≠ {(V,propensity θ.tree β V)}) :
    JointImage θ β K ∧ StatisticImage θ β (jointToSufficient '' K) := by
  obtain ⟨_,_,hp⟩ := (h.chain_classification hk).resolve_left hn
  exact ⟨hp.joint,hp.statistic⟩

end CQL.Cycling.Robust
