module

public import CQL.NestedDisks.Cycle
import Mathlib.Tactic.Linarith

/-!
# The two components off a periodic orbit

Every complementary component accumulates on the orbit, so meets an
arbitrarily short transverse interval by finite-time transport. Each
half interval belongs to one component. The nonzero winding region and
the exterior are both nonempty, and the winding label separates them.
Consequently these are exactly the bounded and unbounded components.
-/

@[expose] public section
noncomputable section
namespace CQL.NestedDisks.Cycle
open Set Filter AnalyticFlow PeriodRegion
open scoped Topology
variable {D : Set Plane} {F : Plane → Plane} {x y : Plane} {t : ℝ} (A : Cycle D F)

/-- A finite solution segment disjoint from the cycle stays in one component. -/
theorem segment_component (hF : AnalyticOnNhd ℝ F D) (hx : x ∉ A.orbit)
    (hr : Reaches D F x t y) : y ∈ connectedComponentIn A.orbitᶜ x := by
  obtain ⟨f,rfl,rfl,hm,hd⟩ := hr
  have hn : f '' uIcc 0 t ⊆ A.orbitᶜ := by
    rintro _ ⟨s,hs,rfl⟩ hh
    have hu := uIcc_subset_uIcc_left hs
    have hz : Reaches D F (f 0) s (f s) := ⟨f,rfl,rfl,hm.mono_left hu,hd.mono hu⟩
    exact hx ((A.entire.same_orbit hF hz).mpr hh)
  exact (isPreconnected_Icc.image _ hd.continuousOn).subset_connectedComponentIn
    (mem_image_of_mem _ left_mem_uIcc) hn (mem_image_of_mem _ right_mem_uIcc)

private theorem component_hit (hD : IsOpen D) (hF : AnalyticOnNhd ℝ F D)
    (hx : x ∉ A.orbit) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r, dist r A.sec.u < δ ∧ r ≠ A.sec.u ∧
      A.sec.line r ∈ connectedComponentIn A.orbitᶜ x := by
  let C := connectedComponentIn A.orbitᶜ x
  have hsub : C ⊆ A.orbitᶜ := connectedComponentIn_subset _ _
  have hop := A.orbit_compact.isClosed.isOpen_compl
  have ho : IsOpen C := hop.connectedComponentIn
  have hne : C ≠ univ := fun h =>
    hsub (h.symm ▸ mem_univ (A.γ 0)) (mem_range_self 0)
  obtain ⟨z,hz⟩ := nonempty_frontier_iff.mpr
    ⟨connectedComponentIn_nonempty_iff.mpr hx,hne⟩
  have hzo : z ∈ A.orbit := by
    by_contra hn
    obtain ⟨w,hw,hw'⟩ := mem_closure_iff_nhds.mp hz.1 _ (connectedComponentIn_mem_nhds
      (hop.mem_nhds hn))
    apply hz.2
    rw [ho.interior_eq]
    change z ∈ connectedComponentIn A.orbitᶜ x
    rw [connectedComponentIn_eq hw',← connectedComponentIn_eq hw]
    exact mem_connectedComponentIn hn
  obtain ⟨w,⟨t,r,hr,h⟩,hw⟩ := mem_closure_iff_nhds.mp hz.1 _
    (A.sec.meet hD hF A.entire hzo (Metric.ball_mem_nhds A.sec.u hδ))
  have hl := A.segment_component hF (hsub hw) h
  rw [← connectedComponentIn_eq hw] at hl
  refine ⟨r,hr,?_,hl⟩
  rintro rfl
  rw [A.sec.cut.base] at hl
  exact hsub hl (mem_range_self _)

private theorem at_most_two (hD : IsOpen D) (hF : AnalyticOnNhd ℝ F D) :
    ∃ L R : Set Plane, ∀ x ∉ A.orbit, connectedComponentIn A.orbitᶜ x = L ∨
      connectedComponentIn A.orbitᶜ x = R := by
  obtain ⟨_,_,_,hs⟩ := A.sec.cut.separation
  obtain ⟨δ,hδ,hh⟩ := Metric.eventually_nhds_iff.mp hs
  let u := A.sec.u
  let C := fun r => connectedComponentIn A.orbitᶜ (A.sec.line r)
  have he {I : Set ℝ} (hi : IsPreconnected I)
      (hm : ∀ s ∈ I, dist s A.sec.u < δ ∧ s ≠ A.sec.u)
      {r s : ℝ} (hr : r ∈ I) (hs : s ∈ I) : C r = C s := by
    have hn : A.sec.line '' I ⊆ A.orbitᶜ := by
      rintro _ ⟨v,hv,rfl⟩
      exact (hh (hm v hv).1).1 (hm v hv).2
    exact connectedComponentIn_eq ((hi.image _ A.sec.cut.line.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem _ hr) hn (mem_image_of_mem _ hs))
  refine ⟨C (u-δ/2),C (u+δ/2),?_⟩
  intro x hx
  obtain ⟨r,hr,hn,hc⟩ := A.component_hit hD hF hx hδ
  rw [connectedComponentIn_eq hc]
  change dist r u < δ at hr
  rw [Real.dist_eq,abs_lt] at hr
  rcases hn.lt_or_gt with hl | hl
  · left
    refine he (I := Ioo (u-δ) u) isPreconnected_Ioo ?_ ⟨by linarith,hl⟩
      ⟨by linarith,by linarith⟩
    rintro s ⟨ha,hb⟩
    refine ⟨?_,hb.ne⟩
    change dist s u < δ
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith
  · right
    refine he (I := Ioo u (u+δ)) isPreconnected_Ioo ?_ ⟨hl,by linarith⟩
      ⟨by linarith,by linarith⟩
    rintro s ⟨ha,hb⟩
    refine ⟨?_,ha.ne'⟩
    change dist s u < δ
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith

/-- The nonzero winding points form the entire inside component, and the
complement of the closed filling is the entire outside component. -/
theorem components (hD : IsOpen D) (hF : AnalyticOnNhd ℝ F D)
    (hx : x ∈ A.inner) (hy : y ∉ A.disk) :
    connectedComponentIn A.orbitᶜ x = A.inner ∧
      connectedComponentIn A.orbitᶜ y = A.diskᶜ := by
  let C := connectedComponentIn A.orbitᶜ
  have hyo : y ∉ A.orbit := fun h => hy (A.in_disk h)
  have hxi : x ∈ C x := mem_connectedComponentIn hx.1
  have hye : y ∈ C y := mem_connectedComponentIn hyo
  have hi {z : Plane} (hz : z ∈ A.inner) : C z ⊆ A.inner :=
    A.inside_of_connected isPreconnected_connectedComponentIn
      (fun _ hw => connectedComponentIn_subset _ _ hw) (mem_connectedComponentIn hz.1) hz
  have hout : C y ⊆ A.diskᶜ := by
    rintro z hz (ho | ho)
    · exact connectedComponentIn_subset _ _ hz ho
    have hh := hi ho
    change connectedComponentIn A.orbitᶜ z ⊆ A.inner at hh
    rw [← connectedComponentIn_eq hz] at hh
    exact hy (A.inner_subset (hh hye))
  have hne : C x ≠ C y := fun he => hy (A.inner_subset (hi hx (he.symm ▸ hye)))
  obtain ⟨L,R,h⟩ := A.at_most_two hD hF
  have all (z : Plane) (hz : z ∉ A.orbit) : z ∈ C x ∨ z ∈ C y := by
    have hz' : z ∈ C z := mem_connectedComponentIn hz
    have alt : C z = C x ∨ C z = C y := by
      rcases h x hx.1 with h₁ | h₁ <;> rcases h y hyo with h₂ | h₂
      · exact (hne (h₁.trans h₂.symm)).elim
      · exact (h z hz).imp (·.trans h₁.symm) (·.trans h₂.symm)
      · exact (h z hz).symm.imp (·.trans h₁.symm) (·.trans h₂.symm)
      exact (hne (h₁.trans h₂.symm)).elim
    rcases alt with he | he
    · exact Or.inl (he ▸ hz')
    exact Or.inr (he ▸ hz')
  refine ⟨Subset.antisymm (hi hx) ?_,Subset.antisymm hout ?_⟩
  · exact fun z hz => (all z hz.1).resolve_right (fun h => hout h (A.inner_subset hz))
  exact fun z hz => (all z fun h => hz (A.in_disk h)).resolve_left
    (fun h => hz (A.inner_subset (hi hx h)))

theorem outside_nonempty : A.diskᶜ.Nonempty :=
  nonempty_compl.mpr A.compact.ne_univ

theorem separation (hD : IsOpen D) (hF : AnalyticOnNhd ℝ F D) :
    IsConnected A.inner ∧ IsConnected A.diskᶜ ∧ IsConnected A.disk ∧
      Bornology.IsBounded A.inner ∧ ¬ Bornology.IsBounded A.diskᶜ := by
  obtain ⟨x,hx⟩ := A.inner_nonempty
  obtain ⟨y,hy⟩ := A.outside_nonempty
  obtain ⟨hi,ho⟩ := A.components hD hF hx hy
  have h : IsConnected A.inner := hi ▸ isConnected_connectedComponentIn_iff.mpr hx.1
  refine ⟨h,ho ▸ isConnected_connectedComponentIn_iff.mpr (fun z => hy (A.in_disk z)),
    A.closure_inner hD hF ▸ h.closure,A.compact.isBounded.subset A.inner_subset,?_⟩
  intro hb
  have hu := A.compact.isBounded.union hb
  rw [union_compl_self] at hu
  exact (Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_univ,hu⟩).ne_univ rfl

end CQL.NestedDisks.Cycle
