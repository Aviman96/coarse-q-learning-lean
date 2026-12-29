module

public import CQL.Equilibrium.StablePersistence

/-! Appendix D.10, lines 2513–2547, physical p. 78. All singleton rows
ensure coverage of every class in the menu-wise strict valuation equilibrium. -/
@[expose] public section
noncomputable section

open Filter Set
open scoped Topology
namespace CQL.HighSingleton
variable {S : Type*} [Fintype S] [DecidableEq S] (T : ReducedTree S)

/-- One fixed ambient neighborhood, one full high-sensitivity branch, and local
exponential stability of the corresponding normalized and joint equilibria. -/
theorem covered_strict_branch (single : ∀ s : S, {s} ∈ T.support.menus)
    {u : Valuation S} (strict : MenuWiseStrict T.support u) (ve : u ∈ veSet T) :
    ∃ (U : Set (Valuation S)) (b : Sensitivity) (path : Sensitivity → Valuation S), U ∈ 𝓝 u ∧
      Tendsto path atTop (𝓝 u) ∧ ∀ β ≥ b, path β ∈ U ∧ IsSVE T β (path β) ∧
        (∀ w ∈ U, IsSVE T β w → w = path β) ∧
        LocallyExponentiallyStable univ (IsNormalizedTrajectoryOn T β) (path β) ∧
        LocallyExponentiallyStable (jointStateDomain S) (IsJointTrajectoryOn T β) (path β,propensity T β (path β)) := by
  obtain ⟨U,hU,b,_,_,_,_,path,hp,all⟩ := (stablePersistence_of_fullSingletons single strict ve).2
  refine ⟨U,b,path,hU,hp,fun β hβ => ?_⟩
  obtain ⟨hin,eq,unique,_,stable⟩ := all β hβ
  exact ⟨hin,eq,unique,stable⟩

end CQL.HighSingleton
