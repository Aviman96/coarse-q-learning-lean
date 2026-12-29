module

public import CQL.StableGraph.Pullback
public import CQL.StochasticCycle.Persistent

/-!
# Stable manifolds for the centered and robust cycling results

December 24, pp. 26, 94–95. These extensions take exactly the same
parameters, equilibria and convergence sets as the periodicity theorems.
No smaller neighborhood or larger sensitivity threshold is necessary.
-/

@[expose] public section
noncomputable section
namespace CQL.Cycling.Robust

open Set Filter
open scoped Topology
universe a i w
variable {θ : Θ} {β : Sensitivity} {V : Valuation Classes}

theorem RobustCycling.manifold (h : RobustCycling.{a,i,w} θ β)
    (hv : IsSVE θ.tree β V) : JointManifold θ β V :=
  (h.deterministic V hv).planar.toSourceData.manifold

theorem centered_manifold (hβ : (8:ℝ) < β) :
    JointManifold centeredTable β 0 ∧ FullCycle centeredTable β 0 ∧
      PhysicalSelection.{a,i,w} centeredTable β := by
  have hc := (centered_full_cycle β hβ).2
  exact ⟨hc.planar.toSourceData.manifold,hc,centered_selection hβ⟩

theorem persistent_manifold :
    ∃ ε : ℝ, 0 < ε ∧ plus.u = ε ∧
      plus.a = 1/3 ∧ plus.b = 1/3 ∧ plus.c = 1/3 ∧
      plus.v = 1 ∧ plus.w = -1 ∧ plus.z = 3/2 ∧ plus.t = -3/4 ∧
      ∃ U : Set Θ, IsOpen U ∧ plus ∈ U ∧ ∃ b : Sensitivity, 0 < b ∧
        ∀ θ ∈ U, ∀ β ≥ b, RobustCycling.{a,i,w} θ β ∧
          ∀ V, IsSVE θ.tree β V → JointManifold θ β V := by
  obtain ⟨ε,he,hu,ha,hb,hc,hv,hw,hz,ht,U,ho,hp,b,hb',hs⟩ := persistent_cycling.{a,i,w}
  refine ⟨ε,he,hu,ha,hb,hc,hv,hw,hz,ht,U,ho,hp,b,hb',?_⟩
  intro θ hθ β hβ
  have hh := hs θ hθ β hβ
  exact ⟨hh,fun _ => hh.manifold⟩

end CQL.Cycling.Robust
