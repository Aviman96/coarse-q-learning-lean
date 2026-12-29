module

public import CQL.DistinctFolds.Repetitions

/-!
# Each repeated fold opens on the same side

The augmented determinant in the full Cramer chart and the augmented
determinant in the single critical component have the same sign. A
nearby full solution on the opposite side would project into the
empty part of the component chart.
-/

@[expose] public section
noncomputable section
namespace CQL.DistinctFolds
open Folds Regularity Set Filter
open scoped Topology
variable {S : Type*} [Fintype S] [DecidableEq S] {T : ReducedTree S}
    {β : Sensitivity} {j : Block T.support} {z : Valuation (Nodes j)}

theorem UniqueCritical.same_side (h : UniqueCritical T β j z) (ht : AllTests T)
    {v : Valuation S} (hv : v ∈ singularFiber T β) :
    0 < foldJacobian (equation T) (v,(β:ℝ)) *
      foldJacobian (equation (tree T j)) (z,(β:ℝ)) := by
  let J := foldJacobian (equation T) (v,(β:ℝ))
  let K := foldJacobian (equation (tree T j)) (z,(β:ℝ))
  have hj : J ≠ 0 := ht.toTests.simple hv.1 hv.2
  have hk : K ≠ 0 := (ht.components j).simple h.root h.singular
  obtain ⟨_,_,a⟩ := singular_chart ht.good hv.1 hv.2
  obtain ⟨_,_,b⟩ := singular_chart (ht.components j).good h.root h.singular
  have ha := a.hasPair (analytic_equation T _) (not_ne_iff.mp (mt (state_regular _ _ _).mp hv.2))
  have hb := b.hasPair (analytic_equation (tree T j) _)
    (not_ne_iff.mp (mt (state_regular _ _ _).mp h.singular))
  obtain ⟨U,hU,_,hs⟩ := hb univ univ_mem
  have he : restriction j v = z := ((h.iff v).mp hv).2
  have hW : restriction j ⁻¹' U ∈ 𝓝 v := (restriction j).continuous.continuousAt.preimage_mem_nhds
    (by rw [he]; exact hU)
  obtain ⟨V,_,hsub,hr⟩ := ha _ hW
  have compatible : ∀ᶠ t : ℝ in 𝓝 (β:ℝ),
      0 < J * (t - (β:ℝ)) → ¬ K * (t - (β:ℝ)) < 0 := by
    filter_upwards [hr,hs] with t h₁ h₂
    intro hp hn
    obtain ⟨u,hu,w,_,_,_,_,roots⟩ := h₁.2 hp
    have hu' := (roots u hu).mpr (Or.inl rfl)
    apply h₂.1 hn (restriction j u) (hsub hu)
    change equation (tree T j) (restrictionPlane j (u,t)) = 0
    rw [← equation_block,hu',map_zero]
  rcases hj.lt_or_gt with hj|hj
  · obtain ⟨t,ht',ht⟩ := ((compatible.filter_mono
      (show 𝓝[<] (β:ℝ) ≤ 𝓝 (β:ℝ) from nhdsWithin_le_nhds)).and
      (eventually_mem_nhdsWithin)).exists
    have hd : t - (β:ℝ) < 0 := sub_neg.mpr ht
    rcases hk.lt_or_gt with hk|hk
    · exact mul_pos_of_neg_of_neg hj hk
    exact (ht' (mul_pos_of_neg_of_neg hj hd) (mul_neg_of_pos_of_neg hk hd)).elim
  obtain ⟨t,ht',ht⟩ := ((compatible.filter_mono
    (show 𝓝[>] (β:ℝ) ≤ 𝓝 (β:ℝ) from nhdsWithin_le_nhds)).and
    (eventually_mem_nhdsWithin)).exists
  have hd : 0 < t - (β:ℝ) := sub_pos.mpr ht
  rcases hk.lt_or_gt with hk|hk
  · exact (ht' (mul_pos hj hd) (mul_neg_of_neg_of_pos hk hd)).elim
  exact mul_pos hj hk

end CQL.DistinctFolds
