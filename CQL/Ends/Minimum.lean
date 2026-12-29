module

public import CQL.Ends.Graph
public import CQL.FoldIndex.Families

/-!
# Proper projection and the birth of a pair at a minimum

The compact payoff box is uniform over sensitivity. Each nonprincipal
component has a strictly positive minimum, even when the component is
compact. Nearby equilibria stay in the same component. This excludes
regularity and fixes the side of the fold in the actual SVE fibers.
-/

@[expose] public section
noncomputable section
namespace CQL.Ends
open Set Filter Direct Degree Folds Regularity
open scoped Topology
variable {S : Type*} [Fintype S] [DecidableEq S]
    {T : ReducedTree S} {β : Sensitivity} {U : Set (ℝ × Valuation S)}
    {v : Valuation S} {K : Set ℝ}

theorem compact_over (T : ReducedTree S) (hk : IsCompact K) :
    IsCompact (equilibriumGraph T ∩ Prod.fst ⁻¹' K) := by
  refine (hk.prod (isCompact_payoffBox T)).of_isClosed_subset
    ((graph_closed T).inter (hk.isClosed.preimage continuous_fst)) ?_
  exact fun _ hp => ⟨hp.2,sveSet_subset_payoffBox T _ hp.1.2⟩

theorem Component.compact_over (hu : Component T U) (hk : IsCompact K) :
    IsCompact (U ∩ Prod.fst ⁻¹' K) :=
  (Ends.compact_over T hk).of_isClosed_subset
    (hu.closed.inter (hk.isClosed.preimage continuous_fst))
    (fun _ hx => ⟨hu.subgraph hx.1,hx.2⟩)

theorem Component.compact_iff (hu : Component T U) :
    IsCompact U ↔ BddAbove (Prod.fst '' U) := by
  refine ⟨fun h => (h.image continuous_fst).bddAbove,?_⟩
  rintro ⟨b,hb⟩
  have he : U ∩ Prod.fst ⁻¹' Icc 0 b = U :=
    inter_eq_left.mpr fun p hp => ⟨(hu.subgraph hp).1,hb (mem_image_of_mem _ hp)⟩
  exact he ▸ hu.compact_over (K := Icc 0 b) isCompact_Icc

theorem Component.bounded_iff (hu : Component T U) :
    Bornology.IsBounded U ↔ BddAbove (Prod.fst '' U) := by
  rw [← hu.compact_iff,Metric.isCompact_iff_isClosed_bounded,and_iff_right hu.closed]

theorem Component.arbitrarily_high (hu : Component T U) (hn : ¬ Bornology.IsBounded U)
    (b : Sensitivity) : ∃ t > b, (slices U t).Nonempty := by
  obtain ⟨_,⟨⟨t,v⟩,hp,rfl⟩,hlt⟩ := not_bddAbove_iff.mp
    (mt hu.bounded_iff.mpr hn) (b : ℝ)
  exact ⟨⟨t,(hu.subgraph hp).1⟩,hlt,v,hp⟩

theorem Component.minimum (hu : Component T U) :
    ∃ (β : Sensitivity) (v : Valuation S), v ∈ slices U β ∧
      IsLeast (Prod.fst '' U) (β : ℝ) := by
  obtain ⟨p,hp⟩ := hu.connected.nonempty
  have hm := hu.compact_over (K := Icc 0 p.1) isCompact_Icc
  have hn : (U ∩ Prod.fst ⁻¹' Icc 0 p.1).Nonempty :=
    ⟨p,hp,(hu.subgraph hp).1,le_rfl⟩
  obtain ⟨q,hq,hmin⟩ := hm.exists_isMinOn hn continuous_fst.continuousOn
  refine ⟨⟨q.1,hq.2.1⟩,q.2,hq.1,mem_image_of_mem _ hq.1,?_⟩
  rintro _ ⟨r,hr,rfl⟩
  rcases le_total r.1 p.1 with h | h
  · exact hmin ⟨hr,(hu.subgraph hr).1,h⟩
  exact hq.2.2.trans h

theorem Component.positive (hu : Component T U) (ho : U ≠ principal T)
    (hv : v ∈ slices U β) : 0 < β := by
  refine lt_of_le_of_ne (show (0:Sensitivity) ≤ β from bot_le) ?_
  rintro rfl
  have he := (isSVE_zero_iff T v).mp (hu.equilibrium hv)
  subst v
  exact ho (hu.at_point hv)

/-- A positive minimum in a component cannot persist when sensitivity decreases. -/
theorem Component.not_regular_minimum (hu : Component T U) (hp : 0 < β)
    (hv : v ∈ slices U β) (hm : IsLeast (Prod.fst '' U) (β : ℝ)) :
    ¬ RegularAt T β v := by
  intro hr
  have he := hu.equilibrium hv
  obtain ⟨A,ha,V,hv',hav⟩ := mem_nhds_prod_iff.mp (component_label T hu β v he)
  have hc := (FoldIndex.essential_of_index (FoldIndex.index_of_regular he hr)).sensitivity V hv'
  have : NeBot (𝓝[<] β) := nhdsLT_neBot_of_exists_lt ⟨0,hp⟩
  obtain ⟨b,⟨hb,w,hw,hwe⟩,h⟩ :=
    ((((eventually_mem_set.mpr ha).and hc).filter_mono
      (nhdsWithin_le_nhds (s := Iio β))).and eventually_mem_nhdsWithin).exists
  have hw' : w ∈ slices U b :=
    (hav (show (b,w) ∈ A ×ˢ V from ⟨hb,hw⟩) hwe).mpr hv
  exact (show b < β from h).not_ge (hm.2 (mem_image_of_mem Prod.fst (show ((b:ℝ),w) ∈ U from hw')))

/-- Local SVE count at and to either side of the minimum. The neighborhood
can be taken arbitrarily small. The entire local pair belongs to U. -/
def Birth (T : ReducedTree S) (U : Set (ℝ × Valuation S))
    (β : Sensitivity) (v : Valuation S) : Prop :=
  ∀ W ∈ 𝓝 v, ∃ V ∈ 𝓝 v, V ⊆ W ∧ V ∩ sveSet T β = {v} ∧ ∀ᶠ b : Sensitivity in 𝓝 β,
    V ∩ sveSet T b ⊆ slices U b ∧
    (b < β → V ∩ sveSet T b = ∅) ∧
    (β < b → ∃ x y, x ≠ y ∧ V ∩ sveSet T b = {x,y} ∧
      equilibriumIndex T b x = -1 ∧ equilibriumIndex T b y = 1)

structure MinimumFold (T : ReducedTree S) (U : Set (ℝ × Valuation S))
    (β : Sensitivity) (v : Valuation S) : Prop where
  positive : 0 < β
  point : v ∈ slices U β
  least : IsLeast (Prod.fst '' U) (β : ℝ)
  equilibrium : IsSVE T β v
  singular : ¬ RegularAt T β v
  chart : ∃ g x, IsCramerChart (equation T) (v,(β:ℝ)) g x
  birth : Birth T U β v

private theorem index_of_negative (hv : IsSVE T β v) (hd : orientationDet T β v < 0) :
    equilibriumIndex T β v = -1 := by
  have hr : RegularAt T β v := (state_regular T β v).mp (by rw [determinant_eq]; exact hd.ne)
  exact (regular_rule T β hv hr).trans (ite_eq_right (not_lt_of_ge hd.le))

private theorem index_of_positive (hv : IsSVE T β v) (hd : 0 < orientationDet T β v) :
    equilibriumIndex T β v = 1 := by
  have hr : RegularAt T β v := (state_regular T β v).mp (by rw [determinant_eq]; exact hd.ne')
  exact (regular_rule T β hv hr).trans (ite_eq_left hd)

omit [Fintype S] [DecidableEq S] in
private theorem side_positive {J : ℝ} (hp : 0 < β) (hj : J ≠ 0)
    (hm : IsLeast (Prod.fst '' U) (β : ℝ))
    (hc : ∀ᶠ b : Sensitivity in 𝓝 β, 0 < J * ((b:ℝ) - (β:ℝ)) → (slices U b).Nonempty) : 0 < J := by
  refine lt_of_le_of_ne (le_of_not_gt fun h => ?_) hj.symm
  have : NeBot (𝓝[<] β) := nhdsLT_neBot_of_exists_lt ⟨0,hp⟩
  obtain ⟨b,hb,hb'⟩ := ((hc.filter_mono
    (nhdsWithin_le_nhds (s := Iio β))).and eventually_mem_nhdsWithin).exists
  have hlt : b < β := hb'
  obtain ⟨w,hw⟩ := hb (mul_pos_of_neg_of_neg h (sub_neg.mpr (NNReal.coe_lt_coe.mpr hlt)))
  exact hlt.not_ge (hm.2 (mem_image_of_mem Prod.fst (show ((b:ℝ),w) ∈ U from hw)))

theorem Component.birth (hu : Component T U) (hp : 0 < β) (hv : v ∈ slices U β)
    (hm : IsLeast (Prod.fst '' U) (β : ℝ)) (hf : PairAt T β v) : Birth T U β v := by
  obtain ⟨J,hj,hpair⟩ := hf
  have he := hu.equilibrium hv
  obtain ⟨A,ha,N,hn,han⟩ := mem_nhds_prod_iff.mp (component_label T hu β v he)
  let D := sveSet T β \ {v}
  have hd' : D.Finite := (finite_all_fibers T β).subset (fun _ hx => hx.1)
  have hd : Dᶜ ∈ 𝓝 v := hd'.isClosed.isOpen_compl.mem_nhds (fun h => h.2 (mem_singleton v))
  intro W hw
  obtain ⟨V,hV,hsub,hnear⟩ := hpair (W ∩ N ∩ Dᶜ) (inter_mem (inter_mem hw hn) hd)
  have hl : ∀ᶠ b : Sensitivity in 𝓝 β, V ∩ sveSet T b ⊆ slices U b := by
    filter_upwards [ha] with b hb
    intro w h
    exact (han (show (b,w) ∈ A ×ˢ N from ⟨hb,(hsub h.1).1.2⟩) h.2).mpr hv
  have hpos : 0 < J := by
    refine side_positive hp hj hm ?_
    filter_upwards [hl,hnear] with b hb hk h
    obtain ⟨x,y,_,heq,_⟩ := hk.2 h
    exact ⟨x,hb (by rw [heq]; exact Or.inl rfl)⟩
  refine ⟨V,hV,fun _ h => (hsub h).1.1,eq_singleton_iff_unique_mem.mpr
    ⟨⟨mem_of_mem_nhds hV,he⟩,?_⟩,?_⟩
  · intro w hw'
    by_contra hne
    exact (hsub hw'.1).2 ⟨hw'.2,hne⟩
  filter_upwards [hl,hnear] with b hb hk
  refine ⟨hb,fun h => hk.1 (mul_neg_of_pos_of_neg hpos
    (sub_neg.mpr (NNReal.coe_lt_coe.mpr h))),fun h => ?_⟩
  obtain ⟨x,y,hne,heq,hx,hy⟩ := hk.2
    (mul_pos hpos (sub_pos.mpr (NNReal.coe_lt_coe.mpr h)))
  have hx' : x ∈ V ∩ sveSet T b := by rw [heq]; exact Or.inl rfl
  have hy' : y ∈ V ∩ sveSet T b := by rw [heq]; exact Or.inr rfl
  exact ⟨x,y,hne,heq,index_of_negative hx'.2 hx,index_of_positive hy'.2 hy⟩

theorem Component.minimum_fold (hu : Component T U) (h : MorseGraph T)
    (ho : U ≠ principal T) : ∃ β v, MinimumFold T U β v := by
  obtain ⟨β,v,hv,hm⟩ := hu.minimum
  have hp := hu.positive ho hv
  have he := hu.equilibrium hv
  have hs := hu.not_regular_minimum hp hv hm
  obtain ⟨hc,hf⟩ := h.fold _ _ he hs
  exact ⟨β,v,hp,hv,hm,he,hs,hc,hu.birth hp hv hm hf⟩

end CQL.Ends
