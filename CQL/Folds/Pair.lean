module

public import CQL.Folds.Turning
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Exact fibers of a turning coordinate

Each sufficiently small positive height has exactly two inverse
images in the chart. Both can be forced into any prescribed
neighborhood of zero without losing uniqueness on the original arc.
-/

@[expose] public section
noncomputable section
namespace CQL.Folds
open Set Filter
open scoped Topology
variable {b : ℝ → ℝ} {r : ℝ}

theorem Turning.nonneg (h : Turning b r) {t : ℝ} (ht : t ∈ Icc (-r) r) :
    0 ≤ b t := by
  rw [← h.center]
  rcases le_total t 0 with hs | hs
  · exact h.left.antitoneOn ⟨ht.1,hs⟩ ⟨neg_nonpos.mpr h.pos.le,le_rfl⟩ hs
  · exact h.right.monotoneOn ⟨le_rfl,h.pos.le⟩ ⟨hs,ht.2⟩ hs

theorem Turning.pair (h : Turning b r) {P : ℝ → Prop} (hp : ∀ᶠ t in 𝓝 (0:ℝ), P t) :
    ∃ η : ℝ, 0 < η ∧ ∀ z ∈ Ioo (0:ℝ) η,
      ∃ u v, u ∈ Icc (-r) r ∧ v ∈ Icc (-r) r ∧ u < 0 ∧ 0 < v ∧ P u ∧ P v ∧
        b u = z ∧ b v = z ∧ ∀ t ∈ Icc (-r) r, b t = z → t = u ∨ t = v := by
  obtain ⟨d,hd,hp'⟩ := symmetric_segment
    (hp.and (Ioo_mem_nhds (neg_neg_of_pos h.pos) h.pos))
  have hdr : d ≤ r := (hp' d ⟨(neg_nonpos.mpr hd.le).trans hd.le,le_rfl⟩).2.2.le
  have hl : Icc (-d) 0 ⊆ Icc (-r) 0 := Icc_subset_Icc_left (neg_le_neg hdr)
  have hr : Icc 0 d ⊆ Icc 0 r := Icc_subset_Icc_right hdr
  have hL : Icc (-r) 0 ⊆ Icc (-r) r := Icc_subset_Icc_right h.pos.le
  have hR : Icc 0 r ⊆ Icc (-r) r := Icc_subset_Icc_left (neg_nonpos.mpr h.pos.le)
  have hn := neg_neg_of_pos hd
  have hl' : 0 < b (-d) := h.center ▸ h.left (hl (left_mem_Icc.mpr hn.le))
    (hl (right_mem_Icc.mpr hn.le)) hn
  have hr' : 0 < b d := h.center ▸ h.right (hr (left_mem_Icc.mpr hd.le))
    (hr (right_mem_Icc.mpr hd.le)) hd
  refine ⟨_,lt_min hl' hr',?_⟩
  rintro z ⟨hz,hz'⟩
  have hz0 : b 0 < z := h.center.symm ▸ hz
  obtain ⟨u,hu,hu'⟩ := intermediate_value_Ioo' hn.le
    (h.continuous.mono (hl.trans hL)) (show z ∈ Ioo (b 0) (b (-d)) from
      ⟨hz0,hz'.trans_le (min_le_left _ _)⟩)
  obtain ⟨v,hv,hv'⟩ := intermediate_value_Ioo hd.le
    (h.continuous.mono (hr.trans hR)) (show z ∈ Ioo (b 0) (b d) from
      ⟨hz0,hz'.trans_le (min_le_right _ _)⟩)
  have hlu := hl (Ioo_subset_Icc_self hu)
  have hrv := hr (Ioo_subset_Icc_self hv)
  refine ⟨u,v,hL hlu,hR hrv,hu.2,hv.1,
    (hp' u ⟨hu.1.le,hu.2.le.trans hd.le⟩).1,
    (hp' v ⟨hn.le.trans hv.1.le,hv.2.le⟩).1,hu',hv',?_⟩
  intro t ht he
  rcases le_total t 0 with hs | hs
  · exact Or.inl (h.left.injOn ⟨ht.1,hs⟩ hlu (he.trans hu'.symm))
  · exact Or.inr (h.right.injOn ⟨hs,ht.2⟩ hrv (he.trans hv'.symm))

end CQL.Folds
