module

public import CQL.WitnessTree.Coordinates
public import CQL.SparseBox.Application
public import CQL.FoldIndex.Families

/-! # Joint essentiality in the original valuation space -/

@[expose] public section
noncomputable section
namespace CQL.WitnessTree

open WitnessJets Filter
open Regularity.Continuation (tree)
open scoped Topology

theorem persistent_reduction {U : Set Triple} (hu : U ∈ 𝓝 0) :
    ∀ᶠ p in 𝓝 center, ∃ z ∈ U, IsSVE (tree p) p.2 (embed p z) := by
  obtain ⟨ht,hx,hy⟩ := joint_continuity
  have he := SparseBox.eventually_exists_zero_of_quadratic (p₀ := center)
    (T := topRow) (X := leftRow) (Y := rightRow) k_neg ht hx hy
    (by simpa only [top_center,SparseBox.quadT] using T_isLittleO)
    (by simpa only [left_center,SparseBox.quadX] using X_isLittleO)
    (by simpa only [right_center,SparseBox.quadX] using X_isLittleO) U hu
  filter_upwards [he] with p hp
  obtain ⟨t,x,y,hm,h⟩ := hp
  exact ⟨(t,x,y),hm,(reduced p t x y).mpr h⟩

theorem joint_essential : FoldIndex.JointEssential model 1 origin := by
  intro U hu
  have hv : (fun q : Data × Triple => embed q.1 q.2) ⁻¹' U ∈ 𝓝 (center,0) :=
    continuous_embed.continuousAt.preimage_mem_nhds hu
  obtain ⟨P,hP,W,hW,hpw⟩ := mem_nhds_prod_iff.mp hv
  change ∀ᶠ p in 𝓝 center, ∃ v ∈ U, IsSVE (tree p) p.2 v
  filter_upwards [hP,persistent_reduction hW] with p hp he
  obtain ⟨z,hz,hs⟩ := he
  exact ⟨embed p z,hpw (show (p,z) ∈ P ×ˢ W from ⟨hp,hz⟩),hs⟩

theorem witness :
    Fintype.card Label = 18 ∧ Fintype.card (Menu support) = 15 ∧
    (∀ m : Menu support, params.mass m = 1/15) ∧ IsSVE model 1 origin ∧
    FoldIndex.JointEssential model 1 origin ∧ FoldIndex.PayoffEssential model 1 origin ∧
    FoldIndex.MassEssential model 1 origin ∧ FoldIndex.SensitivityEssential model 1 origin :=
  ⟨sizes.1,sizes.2,fun _ => rfl,origin_sve,joint_essential,joint_essential.payoff,
    joint_essential.mass_only,joint_essential.sensitivity⟩

end CQL.WitnessTree
