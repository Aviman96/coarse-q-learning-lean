module

public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Analysis.Normed.Module.Convex

/-!
# Frontiers of decreasing compact sets

December 24, E.6, lines 5796–5807. The ambient space may be any real
normed space. For the upper estimate remove the common interior from
all the approximating sets. For the reverse estimate take nearby points
of the complement and use connectedness of balls. Neither smoothness nor
strict descent is required.
-/

@[expose] public section
open Set Filter Metric
open scoped Topology

namespace CQL.NestedDisks
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : ℕ → Set E}

private theorem meets {x y : E} {s : Set E} (hs : IsClosed s) (hx : x ∈ s)
    (hy : y ∉ s) {ε : ℝ} (he : dist x y < ε) : ∃ z ∈ frontier s, dist x z < ε := by
  by_contra hn
  have hc : ball x ε ⊆ interior s ∪ sᶜ := by
    intro z hz
    by_cases h : z ∈ s
    · exact Or.inl (by_contra fun h' => hn ⟨z,⟨subset_closure h,h'⟩,
        (dist_comm _ _).trans_lt (mem_ball.mp hz)⟩)
    exact Or.inr h
  have hx' := hc (mem_ball_self (lt_of_le_of_lt dist_nonneg he))
  have sub : ball x ε ⊆ interior s :=
    (convex_ball x ε).isPreconnected.subset_left_of_subset_union isOpen_interior
      hs.isOpen_compl (disjoint_left.mpr (fun _ hz h => h (interior_subset hz))) hc
      ⟨x,mem_ball_self (lt_of_le_of_lt dist_nonneg he),hx'.resolve_right (fun h => h hx)⟩
  exact hy (interior_subset (sub (mem_ball.mpr ((dist_comm _ _).trans_lt he))))

omit [NormedSpace ℝ E] in
/-- The frontiers eventually lie in any prescribed open neighborhood of
the limiting frontier. -/
theorem frontier_subset_eventually (hd : Antitone D) (hc : ∀ i, IsCompact (D i))
    {W : Set E} (hw : IsOpen W) (hs : frontier (⋂ i, D i) ⊆ W) :
    ∀ᶠ i in atTop, frontier (D i) ⊆ W := by
  let L := ⋂ i, D i
  have hu : L ⊆ interior L ∪ W := by
    intro z hz
    by_cases h : z ∈ interior L
    · exact Or.inl h
    exact Or.inr (hs ⟨subset_closure hz,h⟩)
  obtain ⟨i,hi⟩ := exists_subset_nhds_of_isCompact hd.directed_ge hc
    ((isOpen_interior.union hw).mem_nhdsSet.mpr hu)
  filter_upwards [eventually_ge_atTop i] with j hj
  intro x hx
  exact (hi (hd hj ((hc j).isClosed.frontier_subset hx))).resolve_left
    (fun h => hx.2 (interior_mono (iInter_subset D j) h))

/-- Both directed bounds. No local regularity or strict nesting is required. -/
theorem frontier_estimates (hd : Antitone D) (hc : ∀ i, IsCompact (D i))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop,
      (∀ x ∈ frontier (D n), ∃ y ∈ frontier (⋂ i, D i), dist x y < ε) ∧
      (∀ y ∈ frontier (⋂ i, D i), ∃ x ∈ frontier (D n), dist y x < ε) := by
  let L := ⋂ i, D i
  have hl : IsClosed L := isClosed_iInter (fun i => (hc i).isClosed)
  have hk : IsCompact (frontier L) := (hc 0).of_isClosed_subset isClosed_frontier
    (hl.frontier_subset.trans (iInter_subset D 0))
  let V := ⋃ y ∈ frontier L, ball y ε
  have hv : IsOpen V := isOpen_biUnion (fun _ _ => isOpen_ball)
  have hm : frontier L ⊆ V := fun y hy => mem_iUnion₂.mpr ⟨y,hy,mem_ball_self he⟩
  let W (n : ℕ) := ⋃ y ∈ (D n)ᶜ, ball y ε
  have hw : Monotone W := by
    intro n m h x hx
    obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨y,fun h' => hy (hd h h'),hxy⟩
  have hcov : frontier L ⊆ ⋃ n, W n := by
    intro x hx
    rw [frontier_eq_closure_inter_closure] at hx
    obtain ⟨y,hxy,hy⟩ := mem_closure_iff.mp hx.2 (ball x ε) isOpen_ball (mem_ball_self he)
    have hnot : ¬ ∀ n, y ∈ D n := fun h => hy (mem_iInter.mpr h)
    obtain ⟨n,hn⟩ := not_forall.mp hnot
    exact mem_iUnion.mpr ⟨n,mem_iUnion₂.mpr ⟨y,hn,mem_ball.mpr
      ((dist_comm _ _).trans_lt (mem_ball.mp hxy))⟩⟩
  obtain ⟨j,hj⟩ := hk.elim_directed_cover W (fun _ => isOpen_biUnion (fun _ _ => isOpen_ball))
    hcov hw.directed_le
  filter_upwards [frontier_subset_eventually hd hc hv hm,eventually_ge_atTop j] with n hn hn'
  constructor
  · intro x hx
    obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (hn hx)
    exact ⟨y,hy,mem_ball.mp hxy⟩
  · intro x hx
    obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (hw hn' (hj hx))
    exact meets (hc n).isClosed (iInter_subset D n (hl.frontier_subset hx)) hy (mem_ball.mp hxy)

/-- Hausdorff convergence, including the case of collapsing disks. -/
theorem frontier_convergence (hd : Antitone D) (hc : ∀ i, IsCompact (D i)) :
    Tendsto (fun n => hausdorffDist (frontier (D n)) (frontier (⋂ i, D i))) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [frontier_estimates hd hc (half_pos he)] with n h
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hausdorffDist_nonneg]
  exact lt_of_le_of_lt (hausdorffDist_le_of_mem_dist (half_pos he).le
    (fun x hx => let ⟨y,hy,hd⟩ := h.1 x hx; ⟨y,hy,hd.le⟩)
    (fun x hx => let ⟨y,hy,hd⟩ := h.2 x hx; ⟨y,hy,hd.le⟩)) (half_lt_self he)

/-- Connected nonempty boundaries have a connected nonempty limit. -/
theorem limit_frontier (hd : Antitone D) (hc : ∀ i, IsCompact (D i))
    (hf : ∀ i, IsConnected (frontier (D i))) :
    IsCompact (frontier (⋂ i, D i)) ∧ interior (frontier (⋂ i, D i)) = ∅ ∧
      IsConnected (frontier (⋂ i, D i)) := by
  let L := ⋂ i, D i
  let K := frontier L
  have hl : IsClosed L := isClosed_iInter (fun i => (hc i).isClosed)
  have hk : IsCompact K := (hc 0).of_isClosed_subset isClosed_frontier
    (hl.frontier_subset.trans (iInter_subset D 0))
  have ne : K.Nonempty := by
    obtain ⟨i,hi⟩ := (frontier_estimates hd hc zero_lt_one).exists
    obtain ⟨x,hx⟩ := (hf i).nonempty
    obtain ⟨y,hy,_⟩ := hi.1 x hx
    exact ⟨y,hy⟩
  have meet {W : Set E} (hw : IsOpen W) (hn : (K ∩ W).Nonempty) :
      ∀ᶠ i in atTop, (frontier (D i) ∩ W).Nonempty := by
    obtain ⟨x,hx,hx'⟩ := hn
    obtain ⟨ε,he,hs⟩ := Metric.mem_nhds_iff.mp (hw.mem_nhds hx')
    filter_upwards [frontier_estimates hd hc he] with i hi
    obtain ⟨y,hy,hy'⟩ := hi.2 x hx
    exact ⟨y,hy,hs (mem_ball.mpr ((dist_comm _ _).trans_lt hy'))⟩
  refine ⟨hk,interior_frontier hl,ne,isPreconnected_closed_iff.mpr ?_⟩
  intro s t hs ht h h₁ h₂
  by_contra hn
  have hdis : Disjoint (K ∩ s) (K ∩ t) :=
    disjoint_left.mpr fun x hx hy => hn ⟨x,hx.1,hx.2,hy.2⟩
  obtain ⟨U,V,hu,hv,hsu,htv,huv⟩ := normal_separation (hk.isClosed.inter hs)
    (hk.isClosed.inter ht) hdis
  have hsub : K ⊆ U ∪ V := by
    intro x hx
    exact (h hx).imp (fun h' => hsu ⟨hx,h'⟩) (fun h' => htv ⟨hx,h'⟩)
  obtain ⟨x₁,hx₁⟩ := h₁
  obtain ⟨x₂,hx₂⟩ := h₂
  have h₃ := meet hu ⟨x₁,hx₁.1,hsu hx₁⟩
  have h₄ := meet hv ⟨x₂,hx₂.1,htv hx₂⟩
  obtain ⟨i,hi,hx,hy⟩ :=
    ((frontier_subset_eventually hd hc (hu.union hv) hsub).and (h₃.and h₄)).exists
  obtain ⟨y,hy,hy'⟩ := hy
  exact disjoint_left.mp huv ((hf i).isPreconnected.subset_left_of_subset_union
    hu hv huv hi hx hy) hy'

end CQL.NestedDisks
