module

public import CQL.NestedDisks.Order
public import CQL.NestedDisks.CompactFlow
public import CQL.PlanarChains.Conclusion

/-!
# Every periodic orbit encloses the equilibrium

December 24, E.6, lines 5789–5791. Inside a putative equilibrium-free
filling, maximize the infimum of the first coordinate along a trajectory.
Its omega-limit is a cycle, and that cycle has no strictly inner cycle.
Hence every point of the smaller filling accumulates on the same cycle.
The resulting internal chains contradict the independently established
compact classification, since the filling contains points off that orbit.
-/

@[expose] public section
noncomputable section
namespace CQL.NestedDisks.Cycle
open Set Filter AnalyticFlow PeriodRegion
open scoped Topology

variable {D : Set Plane} {F : Plane → Plane} {e x : Plane} (A : Cycle D F)
  (hD : IsOpen D) (hs : IsSimplyConnected D) (hF : AnalyticOnNhd ℝ F D)
include hD hs hF

private theorem omega (hr : ∀ z ∈ A.disk, F z ≠ 0) (hx : x ∈ A.disk) :
    ∃ B : Cycle D F, B.orbit ⊆ A.disk ∧
      realTimeLimits (fun t => evolve D F t x) = B.orbit := by
  obtain ⟨γ,p,hp,h,hper,hn,hm,hl⟩ :=
    regular_limit hD hF A.compact (A.subset hD hs) (A.saturated hF) hr hx
  exact ⟨ofPeriodic hD hF h hp hper hn,hm,hl⟩

/-- An innermost cycle in any regular filling. The compactness argument
optimizes over all trajectories, with no bound on periods. -/
theorem innermost (hr : ∀ z ∈ A.disk, F z ≠ 0) :
    ∃ B : Cycle D F, B.disk ⊆ A.disk ∧
      ∀ C : Cycle D F, C.orbit ⊆ B.disk → C.orbit = B.orbit := by
  let f (t : ℝ) (x : Plane) := (evolve D F t x).1
  let l (x : Plane) := ⨅ t, f t x
  have hh (x : Plane) (hx : x ∈ A.disk) (t : ℝ) :=
    reaches hD hF A.compact (A.subset hD hs) (A.saturated hF) hx t
  have hn := A.orbit_connected.nonempty.mono A.in_disk
  obtain ⟨m,_,hm⟩ := A.compact.exists_isMinOn hn continuous_fst.continuousOn
  have hb (x : Plane) (hx : x ∈ A.disk) : BddBelow (range fun i => f i x) := by
    refine ⟨m.1,?_⟩
    rintro _ ⟨t,rfl⟩
    exact hm (A.saturated hF (hh _ hx t) hx)
  have hc : UpperSemicontinuousOn l A.disk := by
    refine upperSemicontinuousOn_ciInf (f := f) hb ?_
    intro t
    apply ContinuousOn.upperSemicontinuousOn
    intro x hx
    have hu : ContinuousAt (fun y : Plane => (y,t)) x :=
      continuousAt_id.prodMk continuousAt_const
    exact ((analyticOnNhd_flow hD hF _ (hh x hx t).mem_domain).continuousAt.comp
      (f := fun y : Plane => (y,t)) hu).fst.continuousWithinAt
  obtain ⟨x,hx,hmax⟩ := hc.exists_isMaxOn hn A.compact
  obtain ⟨B,hB,hlim⟩ := A.omega hD hs hF hr hx
  have low : B.orbit ⊆ {w | l x ≤ w.1} := by
    rw [← hlim]
    exact realTimeLimits_subset (isClosed_le continuous_const continuous_fst)
      (Eventually.of_forall fun t => ciInf_le (hb x hx) t)
  have sub := B.disk_subset A hD hF hB
  refine ⟨B,sub,?_⟩
  intro C hC
  by_contra hne
  have hi := C.strict_subset B hD hF hC hne
  obtain ⟨y,hy,hmin⟩ := C.orbit_compact.exists_isMinOn C.orbit_connected.nonempty
    continuous_fst.continuousOn
  obtain ⟨q,_,hup⟩ := B.orbit_compact.exists_isMaxOn B.orbit_connected.nonempty
    continuous_fst.continuousOn
  have hy' := sub (hC hy)
  have hlt : l x < y.1 := (B.sec.cut.toLoop.horizontal (l := l x) (u := q.1)
    (fun _ hz => low hz) (fun _ hz => hup hz) (hi (C.in_disk hy))).1
  have hle : y.1 ≤ l y :=
    le_ciInf fun t => hmin (C.entire.stays hF hy (hh _ hy' t))
  exact hlt.not_ge (hle.trans (hmax hy'))

omit hD hs hF in
/-- Enclosure, proved on the original domain by compact dynamics. -/
theorem encloses (H : SourceField D F e) : e ∈ A.inner := by
  by_contra hn
  have ha : e ∉ A.disk := by
    rintro (he | he)
    · exact (A.moving H.analytic he).2 H.zero
    exact hn he
  have hr (z : Plane) (hz : z ∈ A.disk) : F z ≠ 0 :=
    fun h => ha ((H.unique z (A.subset H.domain H.simple hz) h) ▸ hz)
  obtain ⟨B,hb,honly⟩ := A.innermost H.domain H.simple H.analytic hr
  have hsub := B.subset H.domain H.simple
  have hsat := B.saturated H.analytic
  have hl (x : Plane) (hx : x ∈ B.disk) :
      B.γ 0 ∈ realTimeLimits (fun t => evolve D F t x) := by
    obtain ⟨C,hC,he⟩ := B.omega H.domain H.simple H.analytic (fun z hz => hr z (hb hz)) hx
    rw [he,honly C hC]
    exact mem_range_self _
  have hc := chains_of_common_limit H.domain H.analytic B.compact hsub hsat hl
  have h : PlanarChains.Internal D F B.disk (evolve D F) :=
    ⟨B.compact,B.orbit_connected.nonempty.mono B.in_disk,hsub,
      ⟨fun _ hx => flow_zero H.analytic (hsub hx),
        fun _ hx => hsat.forward_solution H.domain H.analytic B.compact hsub hx⟩,hc⟩
  rcases h.classify H with he | ⟨γ,_,_,hg,_,_,he⟩
  · exact ha (hb (he.symm ▸ mem_singleton e))
  have hz : B.γ 0 ∈ range γ := he ▸ B.in_disk (mem_range_self 0)
  have heq : B.disk = B.orbit :=
    he.trans (coincide H.analytic hg B.entire hz (mem_range_self 0))
  obtain ⟨w,hw⟩ := B.inner_nonempty
  exact hw.1 (show w ∈ B.orbit from heq ▸ B.inner_subset hw)

omit hD hs hF in
theorem nested (B : Cycle D F) (H : SourceField D F e) :
    A.orbit = B.orbit ∨ A.disk ⊆ B.inner ∨ B.disk ⊆ A.inner :=
  A.nested_of_common B H.domain H.analytic (A.encloses H) (B.encloses H)

end CQL.NestedDisks.Cycle
