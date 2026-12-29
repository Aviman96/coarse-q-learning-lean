module

public import CQL.Direct.HighBranches
public import CQL.Equilibrium.Existence
public import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Data.Set.Finite.Lattice

/-!
# Dimension of the entire equilibrium graph

December Main Theorem 1(i) and B.1(ii). The sensitivity projection
has interior, whereas all linear projections to at least two coordinates
have empty interior. The proof also gives the Hausdorff dimension.
Exceptional fibers are included. No global regularity hypothesis is used.
-/

@[expose] public section
noncomputable section
namespace CQL.Direct
open ExpTangent Regularity Set Tail Filter
open scoped ENNReal Topology
variable {S : Type*} [Fintype S] [DecidableEq S] (T : ReducedTree S)

def equilibriumGraph : Set (ℝ × Valuation S) :=
  {z | 0 ≤ z.1 ∧ IsSVE T z.1.toNNReal z.2}

theorem sensitivity_image : Prod.fst '' equilibriumGraph T = Ici 0 := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨p,hp,rfl⟩
    exact hp.1
  intro t ht
  obtain ⟨v,_,hv⟩ := exists_isSVE_mem_payoffBox T t.toNNReal
  exact ⟨(t,v),⟨ht,hv⟩,rfl⟩

theorem section_dimension {I : Set ℝ} (ho : IsOpen I) (hn : I.Nonempty)
    (hp : IsPreconnected I) (hi : I ⊆ Ioi 0 \ exceptional T) :
    dimH {p ∈ equilibriumGraph T | p.1 ∈ I} ≤ 1 := by
  obtain ⟨n,_,b,hb,he⟩ := (analytic_intervals T).2.2 I ho hn hp hi
  let f (i : Fin n) (x : ℝ) := (x,b i x)
  have hc : {p ∈ equilibriumGraph T | p.1 ∈ I} ⊆ ⋃ i, f i '' I := by
    rintro ⟨t,v⟩ ⟨⟨ht,hv⟩,htI⟩
    have e := Real.coe_toNNReal t ht
    have er := (he t.toNNReal (by rw [e]; exact htI)).2
    rw [e] at er
    obtain ⟨i,rfl⟩ := er.symm.subset (show v ∈ sveSet T t.toNNReal from hv)
    exact mem_iUnion.mpr ⟨i,t,htI,rfl⟩
  refine (dimH_mono hc).trans ?_
  rw [dimH_iUnion]
  refine iSup_le fun i => ?_
  have hd : DifferentiableOn ℝ (f i) I :=
    differentiableOn_id.prodMk (hb i).differentiableOn
  exact hd.dimH_image_le.trans ((dimH_mono (subset_univ I)).trans_eq Real.dimH_univ)

theorem graph_dimension_upper : dimH (equilibriumGraph T) ≤ 1 := by
  let C := exceptional T
  have hc : C.Finite := finite_exceptional T
  let R := {p ∈ equilibriumGraph T | p.1 ∈ Ioi 0 \ C}
  let H := ⋃ t ∈ insert (0 : ℝ) C, Prod.mk t '' sveSet T t.toNNReal
  have hH : H.Finite := (hc.insert 0).biUnion fun t _ => (finite_all_fibers T _).image _
  have hs : equilibriumGraph T ⊆ H ∪ R := by
    rintro ⟨t,v⟩ ⟨ht,hv⟩
    by_cases h : t ∈ insert (0 : ℝ) C
    · exact Or.inl (mem_biUnion h ⟨v,hv,rfl⟩)
    exact Or.inr ⟨⟨ht,hv⟩,lt_of_le_of_ne ht (fun e => h (Or.inl e.symm)),fun h' => h (Or.inr h')⟩
  refine (dimH_mono hs).trans ?_
  rw [dimH_union,hH.dimH_zero,zero_max]
  by_contra! h
  obtain ⟨x,hx,hbad⟩ := exists_mem_nhdsWithin_lt_dimH_of_lt_dimH h
  have hopen : IsOpen (Ioi 0 \ C) := isOpen_Ioi.inter hc.isClosed.isOpen_compl
  obtain ⟨l,r,hxI,hi⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hopen.mem_nhds hx.2)
  have hu : {p ∈ equilibriumGraph T | p.1 ∈ Ioo l r} ∈ 𝓝[R] x := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (continuous_fst.continuousAt.preimage_mem_nhds
        (isOpen_Ioo.mem_nhds hxI))] with p hp hi'
    exact ⟨hp.1,hi'⟩
  exact (hbad _ hu).not_ge (section_dimension T isOpen_Ioo ⟨x.1,hxI⟩ isPreconnected_Ioo hi)

theorem graph_dimension : dimH (equilibriumGraph T) = 1 := by
  refine le_antisymm (graph_dimension_upper T) ?_
  have hd : dimH (Ici (0 : ℝ)) = 1 := by
    simpa using Real.dimH_of_mem_nhds (Ici_mem_nhds (show (0 : ℝ) < 1 from one_pos))
  have hs : DifferentiableOn ℝ (Prod.fst : ℝ × Valuation S → ℝ) (equilibriumGraph T) :=
    differentiable_fst.differentiableOn
  have hu := hs.dimH_image_le
  rw [sensitivity_image,hd] at hu
  exact hu

theorem projection_dimension {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (f : (ℝ × Valuation S) →L[ℝ] E)
    (h : (interior (f '' equilibriumGraph T)).Nonempty) : Module.finrank ℝ E ≤ 1 := by
  have hl := f.lipschitzWith.dimH_image_le (equilibriumGraph T)
  rw [Real.dimH_of_nonempty_interior h,graph_dimension] at hl
  exact_mod_cast hl

/-- Coordinate projection criterion for dimension one. In the upper bound
all continuous linear maps are allowed, hence in particular every coordinate
projection of the sensitivity and class valuation entries. -/
theorem graph_coordinate_dimension :
    (interior (Prod.fst '' equilibriumGraph T)).Nonempty ∧
    ∀ n : ℕ, ∀ f : (ℝ × Valuation S) →L[ℝ] (Fin n → ℝ),
      (interior (f '' equilibriumGraph T)).Nonempty → n ≤ 1 := by
  constructor
  · rw [sensitivity_image,interior_Ici]
    exact nonempty_Ioi
  intro n f h
  simpa using projection_dimension T f h

end CQL.Direct
