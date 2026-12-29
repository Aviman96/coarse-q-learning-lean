module

public import CQL.NestedDisks.Source
public import CQL.NestedDisks.Cofinal
public import CQL.NestedDisks.Continuation

/-!
# Nested cycles of an analytic source field

December 24, E.6, lines 5778–5867. Use the independent compact chain
classification for the boundary and the independent analytic isolation
result at that cycle. Every decreasing sequence stabilizes, so every
nonempty family has an innermost member. These statements hold on the
full quotient plane and on the open filtered-frequency square.
-/

@[expose] public section
noncomputable section
namespace CQL.NestedDisks
open Set Filter AnalyticFlow PeriodRegion
open scoped Topology

variable {D K : Set Plane} {F : Plane → Plane} {e : Plane} {Φ : ℝ → Plane → Plane}

/-- A simple traversal, even if the original period includes repeated turns. -/
theorem Cycle.simple (B : Cycle D F) (hF : AnalyticOnNhd ℝ F D) :
    ∃ p > (0:ℝ), Function.Periodic B.γ p ∧ InjOn B.γ (Ico 0 p) ∧
      B.γ '' Icc 0 p = B.orbit := by
  let S := B.sec
  have hr := S.returns.self_of_nhds
  have hh := hr.2.2.2.1
  rw [S.fixed,S.cut.base] at hh
  have hp := B.entire.periodic_of_return hF hh
  have hpos := hr.2.1
  have hno (t : ℝ) (ht : t ∈ Ioo 0 (S.τ S.u)) : B.γ t ≠ B.γ 0 := by
    intro he
    have hu : Reaches D F (B.γ 0) t (B.γ t) := by simpa using B.entire.run 0 t
    apply hr.2.2.2.2 t ht
    rw [S.cut.base,hu.flow_eq hF,he]
    exact ⟨S.point,S.u,S.cut.base⟩
  have hlt {i j : ℝ} (hi : i ∈ Ico 0 (S.τ S.u)) (hj : j ∈ Ico 0 (S.τ S.u))
      (h : i < j) (he : B.γ i = B.γ j) : False := by
    have hs := B.entire.run j (-i)
    rw [← he] at hs
    have hu := hs.unique hF (B.entire.run i (-i))
    apply hno (j-i) ⟨sub_pos.mpr h,(sub_le_self j hi.1).trans_lt hj.2⟩
    simpa only [sub_eq_add_neg,add_neg_cancel] using hu
  refine ⟨_,hpos,hp,?_,Subset.antisymm (image_subset_range _ _) ?_⟩
  · intro i hi j hj he
    exact le_antisymm (le_of_not_gt fun h => hlt hj hi h he.symm)
      (le_of_not_gt fun h => hlt hi hj h he)
  simpa only [zero_add,Cycle.orbit] using period_image hpos hp 0

/-- In particular this applies to both the whole plane and any open
rectangle containing the periodic orbit. -/
theorem Cycle.convex_container (B : Cycle D F) {U : Set Plane} (hu : Convex ℝ U)
    (hb : B.orbit ⊆ U) : IsCompact B.disk ∧ B.disk ⊆ U :=
  ⟨B.compact,union_subset hb (B.sec.cut.toLoop.subset_convex hu hb)⟩

/-- If the inner boundary of an open connected family is itself a cycle,
the family extends strictly inward. The larger union is open, connected
and filled by entire nonstationary cycles of the same field. -/
theorem extend_family {ι : Type*} (A : ι → Cycle D F) (i₀ : ι) {x : Plane}
    (hD : IsOpen D) (hs : IsSimplyConnected D) (hF : AnalyticOnNhd ℝ F D)
    (hx : ∀ i, x ∈ (A i).inner) (ho : IsOpen (⋃ i, (A i).orbit))
    (hc : IsConnected (⋃ i, (A i).orbit)) {B : Cycle D F}
    (he : frontier (⋂ i, (A i).disk) = B.orbit) :
    ∃ U, IsOpen U ∧ IsConnected U ∧ (⋃ i, (A i).orbit) ⊂ U ∧ U ⊆ D ∧
      (∀ y ∈ U, ∃ C : Cycle D F, y ∈ C.orbit ∧ C.orbit ⊆ U) ∧
      ∃ C : Cycle D F, C.orbit ⊆ U ∧ C.disk ⊆ B.inner ∧
        ∀ i, C.disk ⊆ (A i).inner := by
  obtain ⟨k,_,ht,hd,hk,hmin⟩ := cofinal_open A hD hF i₀ hx ho
  have hh : rim (A ∘ k) = B.orbit := (congrArg frontier hk).trans he
  have hl := boundary_limit (A ∘ k) hD hF ((A (k 0)).subset hD hs) hd
  have hn : ¬ ∀ᶠ n in atTop, (A (k n)).orbit = B.orbit := by
    intro h
    obtain ⟨n,hn,hn'⟩ := (h.and ((tendsto_add_atTop_nat 1).eventually h)).exists
    have hz := ht n ((A (k (n+1))).in_disk (mem_range_self 0))
    have heq : (A (k (n+1))).orbit = (A (k n)).orbit := hn'.trans hn.symm
    exact hz.1 (heq.subset (mem_range_self 0))
  obtain ⟨V,hv,hcon,_,hvD,hcy,htail,C,hcv,hci,hall⟩ :=
    continue_inward hD hF hd hl hh hn
  have hC (i : ι) : C.disk ⊆ (A i).inner := by
    obtain ⟨n,hsub⟩ := hmin i
    exact (hall n).trans ((A (k n)).inner_subset.trans hsub)
  let W := ⋃ i, (A i).orbit
  obtain ⟨n,hn'⟩ := htail.exists
  have hm : (W ∩ V).Nonempty :=
    ⟨_,mem_iUnion.mpr ⟨k n,mem_range_self 0⟩,hn' (mem_range_self 0)⟩
  refine ⟨W ∪ V,ho.union hv,IsConnected.union hm hc hcon,⟨subset_union_left,?_⟩,
    union_subset (iUnion_subset fun i => (A i).entire.mem) hvD,?_,
    C,hcv.trans subset_union_right,hci,hC⟩
  · intro h
    obtain ⟨i,hi⟩ := mem_iUnion.mp (h (Or.inr (hcv (mem_range_self 0))))
    exact (hC i (C.in_disk (mem_range_self 0))).1 hi
  rintro y (hy | hy)
  · obtain ⟨i,hi⟩ := mem_iUnion.mp hy
    exact ⟨A i,hi,(subset_iUnion (fun j => (A j).orbit) i).trans subset_union_left⟩
  obtain ⟨E,hy',hs'⟩ := hcy y hy
  exact ⟨E,hy',hs'.trans subset_union_right⟩

variable (H : SourceField D F e)
include H

/-- The equilibrium case and the nonstationary alternative for any
internal set, including projected paths with their own forward flow. -/
theorem classify (h : PlanarChains.Internal D F K Φ) :
    (e ∈ K ∧ K = {e}) ∨
    (e ∉ K ∧ ∃ B : Cycle D F, K = B.orbit ∧ K = frontier B.disk ∧
      IsCompact B.disk ∧ B.disk ⊆ D ∧ e ∈ interior B.disk) := by
  by_cases he : e ∈ K
  · obtain ⟨R⟩ := H.repeller
    exact Or.inl ⟨he,h.singleton R he⟩
  have hne : K ≠ {e} := fun hh => he (hh.symm ▸ mem_singleton e)
  obtain ⟨γ,p,hp,hg,hper,hn,hK⟩ := (h.classify H).resolve_left hne
  let B := Cycle.ofPeriodic H.domain H.analytic hg hp hper hn
  have hh : K = B.orbit := hK
  refine Or.inr ⟨he,B,hh,hh.trans (B.boundary H.domain H.analytic).symm,B.compact,
    B.subset H.domain H.simple,?_⟩
  rw [B.interior_disk H.domain H.analytic]
  exact B.encloses H

/-- A single closed neighborhood works for all families, including all
their limiting boundaries. Its boundary is strictly outward. -/
theorem common_neighborhood :
    ∃ (R : PlanarSource.Repeller F e) (a : ℝ), 0 < a ∧ a < R.ε ∧
      e ∈ interior (sublevel R a) ∧ IsCompact (sublevel R a) ∧
      Convex ℝ (sublevel R a) ∧ sublevel R a ⊆ D ∧
      (∀ x ∈ frontier (sublevel R a), 0 < R.P.slope (x-e) (F x)) ∧
      (∀ A : Cycle D F, sublevel R a ⊆ interior A.disk) ∧
      ∀ A : ℕ → Cycle D F, Disjoint (sublevel R a) (rim A) := by
  obtain ⟨R⟩ := H.repeller
  obtain ⟨a,b,ha,hab,hb,hm,hk,hc,hi,hs,hh⟩ := source_region R H
  refine ⟨R,a,ha,hab.trans hb,hm,hk,hc,hi.trans (interior_subset.trans hs),?_,?_,?_⟩
  · intro x hx
    exact sublevel_outward R (hab.trans hb) (hk.isClosed.frontier_subset hx)
      (fun he => hx.2 (he.symm ▸ hm))
  · intro A
    rw [A.interior_disk H.domain H.analytic]
    exact sublevel_inside R H ha (hab.trans hb) A
  exact fun A => rim_avoids A hi fun n => (hh (A n)).trans (A n).inner_subset

/-- A source excludes degenerate limiting frontiers and analytic isolation
forces eventual equality. Neither a period annulus nor strict descent is
assumed. -/
theorem nested_limit (A : ℕ → Cycle D F) (hd : Antitone fun n => (A n).disk) :
    BoundaryLimit A ∧ (∀ x ∈ rim A, F x ≠ 0) ∧
      ∃ B : Cycle D F, rim A = B.orbit ∧ (⋂ n, (A n).disk) = B.disk ∧
        ∀ᶠ n in atTop, (A n).orbit = B.orbit ∧ (A n).disk = B.disk := by
  have h := boundary_limit A H.domain H.analytic ((A 0).subset H.domain H.simple) hd
  obtain ⟨_,_,_,_,hm,_,_,_,_,_,ha⟩ := common_neighborhood H
  have hn : e ∉ rim A := disjoint_left.mp (ha A) (interior_subset hm)
  refine ⟨h,fun x hx he => hn ((H.unique x (h.contained hx) he) ▸ hx),?_⟩
  obtain ⟨_,B,he,_⟩ := (classify H h.internal).resolve_left (fun h => hn h.1)
  obtain ⟨U,hu,hb,_,_,hi⟩ := H.isolation B.entire B.pos B.periodic B.moves
  have hx : B.γ 0 ∈ rim A := he.symm ▸ (show B.γ 0 ∈ B.orbit from mem_range_self 0)
  have tail : ∀ᶠ n in atTop, (A n).orbit = B.orbit ∧ (A n).disk = B.disk := by
    filter_upwards [h.near hx (hu.eventually_mem (hb (mem_range_self 0)))] with n hn'
    obtain ⟨y,hy,hy'⟩ := hn'
    have hh := hi (A n).γ (A n).entire ⟨_,(A n).pos,(A n).periodic⟩ ⟨y,hy',hy⟩
    exact ⟨hh,(A n).same_disk B H.domain H.analytic hh⟩
  refine ⟨B,he,Subset.antisymm ?_ ?_,tail⟩
  · obtain ⟨n,_,hB⟩ := tail.exists
    exact (iInter_subset (fun n => (A n).disk) n).trans hB.subset
  apply subset_iInter
  intro i
  obtain ⟨n,hn,_,hB⟩ := ((eventually_ge_atTop i).and tail).exists
  exact hB.symm.subset.trans (hd hn)

/-- The inner end is attained for every nonempty family, with no regularity
of its indexing or any period bound. -/
theorem minimum {ι : Type*} (A : ι → Cycle D F) (i₀ : ι) :
    ∃ j, ∀ i, (A j).disk ⊆ (A i).disk := by
  have ht (i j : ι) : (A i).disk ⊆ (A j).disk ∨ (A j).disk ⊆ (A i).disk := by
    rcases (A i).nested (A j) H with h | h | h
    · exact Or.inl ((A i).same_disk (A j) H.domain H.analytic h).subset
    · exact Or.inl (h.trans (A j).inner_subset)
    exact Or.inr (h.trans (A i).inner_subset)
  by_contra hn
  have hd (i : ι) : ∃ j, (A j).disk ⊆ (A i).inner := by
    obtain ⟨j,hj⟩ := not_forall.mp (show ¬ ∀ j, (A i).disk ⊆ (A j).disk from
      fun h => hn ⟨i,h⟩)
    exact ⟨j,(A j).strict_subset (A i) H.domain H.analytic
      ((A j).in_disk.trans ((ht i j).resolve_left hj))
      (fun he => hj ((A j).same_disk (A i) H.domain H.analytic he).symm.subset)⟩
  obtain ⟨k,_,_,hk,he,_⟩ := cofinal A H.domain H.analytic i₀ ht hd
  obtain ⟨_,_,B,_,hB,tail⟩ := nested_limit H (A ∘ k) hk
  obtain ⟨n,_,hn'⟩ := tail.exists
  have hh : (A (k n)).disk = ⋂ i, (A i).disk := (hn'.trans hB.symm).trans he
  exact hn ⟨k n,fun i => hh.subset.trans (iInter_subset _ i)⟩

/-- Every cycle of an open family would admit another member strictly inside. -/
theorem no_open_family {ι : Type*} (A : ι → Cycle D F) (i₀ : ι)
    (ho : IsOpen (⋃ i, (A i).orbit)) : False := by
  obtain ⟨i,hi⟩ := minimum H A i₀
  obtain ⟨j,hj⟩ := inward A H.domain H.analytic ho i
  exact (hj (hi j ((A i).in_disk (mem_range_self 0)))).1 (mem_range_self 0)

end CQL.NestedDisks
