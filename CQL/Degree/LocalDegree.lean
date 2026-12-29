module

public import CQL.Degree.RegularTargets

/-!
# Normalization of the local degree and persistence under perturbation

The determinant rule at a regular root does not require the other zeros
to be regular. For singular roots the certificate is used directly.
-/

@[expose] public section
noncomputable section
namespace CQL.Degree
open CQL.Orientation Set Filter Metric
open scoped ContDiff Topology Classical
variable {ι : Type*} [Fintype ι] {F H : Space ι → Space ι}
    {p x : Space ι} {r : ℝ} {d : ℤ}

omit [Fintype ι] in
theorem tally_one {U : Set (Space ι)} (hx : x ∈ U) (hz : F x = 0)
    (hu : ∀ y ∈ U, F y = 0 → y = x) : tally F U = orientation F x := by
  have he : Function.support (marker F U) ⊆ (↑({x} : Finset _) : Set (Space ι)) := by
    intro y hy
    refine Finset.mem_singleton.mpr ?_
    by_cases h : y ∈ zeros F ∧ y ∈ U
    · exact hu y h.2 h.1
    exact (hy (by simp [marker,h])).elim
  rw [tally,finsum_eq_sum_of_support_subset _ he,Finset.sum_singleton,marker,
    ite_eq_left ⟨hz,hx⟩]

omit [Fintype ι] in
theorem orientation_eq (he : jac H x = sign H p * |jac H x|) (hn : jac H x ≠ 0) :
    orientation H x = orientation H p := by
  have ha := abs_pos.mpr hn
  by_cases hp : 0 < jac H p
  · rw [sign,ite_eq_left hp,one_mul] at he
    rw [orientation,orientation,ite_eq_left hp,ite_eq_left (ha.trans_eq he.symm)]
  · rw [sign,ite_eq_right hp,neg_one_mul] at he
    rw [orientation,orientation,ite_eq_right hp,
      ite_eq_right (not_lt.mpr (he.trans_le (neg_nonpos.mpr ha.le)))]

theorem index_regular (s : Admissible H) (hz : H p = 0) (hn : jac H p ≠ 0) :
    index H p = orientation H p := by
  obtain ⟨U,_,hU⟩ := chart_inside s.smooth hz hn univ_mem
  obtain ⟨r,hr,hu⟩ := nhds_basis_closedBall.mem_iff.mp
    (hU.isOpen.mem_nhds hU.mem)
  have ha : Alone H p r := fun _ hx he => hU.injective (hu hx) hU.mem (he.trans hz.symm)
  obtain ⟨ε,hε,he⟩ := index_certificate s hr ha
  obtain ⟨V,hv,hV⟩ := chart_inside s.smooth hz hn (ball_mem_nhds p hr)
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp hV.target
  obtain ⟨b,hb,hg⟩ := s.regular (lt_min hε hδ)
  obtain ⟨hb₁,hb₂⟩ := lt_min_iff.mp hb
  obtain ⟨x,hx,hx'⟩ := hd (show b ∈ ball (0 : Space ι) δ by rwa [mem_ball,dist_zero_right])
  have hxU := hu (ball_subset_closedBall (hv hx))
  have hz' : shifted H b x = 0 := sub_eq_zero.mpr hx'
  have hg' := hg.regular x hz'
  rw [jac_shifted] at hg'
  rw [← he hg (close_shifted H p r hb₁), tally_one (hv hx) hz' (fun y hy hy' =>
    hU.injective (hu (ball_subset_closedBall hy)) hxU ((sub_eq_zero.mp hy').trans hx'.symm))]
  have ho : orientation (shifted H b) x = orientation H x := by
    rw [orientation,orientation,jac_shifted]
  exact ho.trans (orientation_eq (hU.orientation x hxU) hg')

theorem near_regular_targets (h : Certificate H p r d) (hd : d ≠ 0) :
    ∃ ε > 0, ∀ {F}, Admissible F → Close F H p r ε → ∃ x ∈ closedBall p r, F x = 0 := by
  obtain ⟨ε,hε,he⟩ := h
  refine ⟨ε/2,half_pos hε,?_⟩
  intro F hF hf
  by_contra! h
  obtain ⟨δ,hδ,hb⟩ := min_norm hF.smooth.continuous (isCompact_closedBall _ _) h
  obtain ⟨b,hb',hg⟩ := hF.regular (lt_min hδ (half_pos hε))
  obtain ⟨hl,hu⟩ := lt_min_iff.mp hb'
  have hc : Close (shifted F b) H p r ε := by
    intro x hx
    rw [shifted,sub_right_comm]
    exact (norm_sub_le _ _).trans_lt ((add_lt_add (hf x hx) hu).trans_eq (add_halves ε))
  apply hd
  rw [← he hg hc]
  refine tally_zero fun y hy hy' => hl.not_ge ?_
  rw [← sub_eq_zero.mp hy']
  exact hb y (ball_subset_closedBall hy)

end CQL.Degree
