module

public import CQL.CyclingCorner.Distinction
import Mathlib.Tactic.Linarith

/-! # Obstruction in each relative neighborhood of the centered table -/

@[expose] public section
noncomputable section
namespace CQL.Cycling.Robust

open Set Filter
open scoped Topology
variable {θ : Θ} {β : Sensitivity} {p q : ℝ × ℝ} {V : Valuation Classes} {u η r : ℝ}
namespace Figure

open Metric
open scoped NNReal


theorem negative_neighbors {U : Set Θ} (hU : U ∈ 𝓝 centeredTable) (hr : 0 < r) :
    ∃ η ∈ Ioo (0:ℝ) r, table (-η) ∈ U ∧
      ∀ᶠ β : Sensitivity in atTop,
        ∃ p q, StableAt (table (-η)) β p ∧ InteriorAt (table (-η)) β q ∧
          (table (-η)).values p ≠ (table (-η)).values q ∧
          ¬ ∃! V, IsSVE (table (-η)).tree β V := by
  obtain ⟨ε,hε,hc⟩ := coexistence
  have hh : table ⁻¹' U ∈ 𝓝 0 := continuous_table.continuousAt.preimage_mem_nhds
    (by rwa [centered])
  obtain ⟨ρ,hρ,hball⟩ := Metric.mem_nhds_iff.mp hh
  obtain ⟨η,hη,hη'⟩ := exists_between (lt_min hr (lt_min hε hρ))
  obtain ⟨hr',hε',hρ'⟩ := (lt_min_iff.mp hη').imp_right lt_min_iff.mp
  have hn : table (-η) ∈ U := hball (show -η ∈ ball (0:ℝ) ρ by
    simpa [mem_ball,Real.dist_eq, abs_of_pos hη] using hρ')
  obtain ⟨a,δ,p,q,m,_,_,_,_,_,_,he⟩ := hc η ⟨hη,hε'⟩
  refine ⟨η,⟨hη,hr'⟩,hn,?_⟩
  filter_upwards [he] with β h
  exact ⟨p β,q β,h.stable,h.interior,h.separated.2,h.not_unique⟩

theorem no_centered_uniformity :
    ¬ ∃ U ∈ 𝓝 centeredTable, ∃ b : Sensitivity, ∀ θ ∈ U, ∀ β ≥ b,
      ∃! V, IsSVE θ.tree β V := by
  rintro ⟨U,hU,b,he⟩
  obtain ⟨η,_,hn,h⟩ := negative_neighbors hU (by norm_num : (0:ℝ) < 1)
  obtain ⟨β,⟨_,_,_,_,_,hh⟩,hβ⟩ := (h.and (eventually_ge_atTop b)).exists
  exact hh (he _ hn β hβ)

end Figure
end CQL.Cycling.Robust
