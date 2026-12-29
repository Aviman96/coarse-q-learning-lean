module

public import CQL.Ends.Counting
public import CQL.Ends.Minimum

/-!
# Component membership and index along a continuous SVE branch

The branch stays in one unbounded component. Above the last exceptional
level its index is constant, by the intermediate value property of the
actual state determinant. These arguments also apply to continuous
selections on a shorter final interval.
-/

@[expose] public section
noncomputable section
namespace CQL.Ends
open Set Filter Direct Degree Folds Regularity ExpTangent Tail
open scoped Topology
variable {S : Type*} [Fintype S] [DecidableEq S]
    {T : ReducedTree S} {β γ B A : Sensitivity} {U : Set (ℝ × Valuation S)}
    {f : Sensitivity → Valuation S}
    {n : ℕ} {b : Fin n → ℝ → Valuation S}

structure Selection (T : ReducedTree S) (B : Sensitivity)
    (f : Sensitivity → Valuation S) : Prop where
  continuous : ContinuousOn f (Ioi B)
  equilibrium : ∀ t > B, IsSVE T t (f t)

theorem selection (hs : Sections T (Ioi (B : ℝ)) b) (i : Fin n) :
    Selection T B (fun t => b i t) := by
  refine ⟨Sections.continuous_tail T hs i,fun t ht => ?_⟩
  exact (hs.2 t ht).2.subset ⟨i,rfl⟩

theorem Selection.component (hf : Selection T B f) (hu : Component T U)
    (hβ : B < β) (hγ : B < γ) (hp : f β ∈ slices U β) : f γ ∈ slices U γ := by
  let g (t : Sensitivity) := ((t:ℝ), f t)
  have hc : IsPreconnected (g '' Ioi B) :=
    isPreconnected_Ioi.image g (NNReal.continuous_coe.continuousOn.prodMk hf.continuous)
  have hs : g '' Ioi B ⊆ equilibriumGraph T := by
    rintro _ ⟨t,ht,rfl⟩
    exact graph_point T (hf.equilibrium t ht)
  change g γ ∈ U
  rw [hu.at_point hp]
  exact hc.subset_connectedComponentIn (mem_image_of_mem g (show β ∈ Ioi B from hβ)) hs
    (mem_image_of_mem g (show γ ∈ Ioi B from hγ))

theorem Selection.unbounded (hf : Selection T B f) (hu : Component T U)
    (hβ : B < β) (hp : f β ∈ slices U β) : ¬ Bornology.IsBounded U := by
  intro hbd
  obtain ⟨c,hc⟩ := hu.bounded_iff.mp hbd
  obtain ⟨γ,hγ⟩ := exists_gt (max B c.toNNReal)
  have hv : ((γ:ℝ), f γ) ∈ U :=
    hf.component hu hβ ((le_max_left _ _).trans_lt hγ) hp
  have hlt : c < (γ:ℝ) := (Real.le_coe_toNNReal c).trans_lt
    (NNReal.coe_lt_coe.mpr ((le_max_right _ _).trans_lt hγ))
  exact hlt.not_ge (hc (mem_image_of_mem _ hv))

theorem Selection.index (hf : Selection T A f)
    (hb : IsGreatest (insert (0:ℝ) (exceptional T)) (B : ℝ)) (hba : B ≤ A)
    (hβ : A < β) (hγ : A < γ) :
    equilibriumIndex T β (f β) = equilibriumIndex T γ (f γ) := by
  let d (t : Sensitivity) := orientationDet T t (f t)
  have hc : ContinuousOn d (Ioi A) := by
    have hc' : Continuous (stateDet (equation T)) :=
      continuous_iff_continuousAt.mpr fun p =>
        (analyticAt_stateDet (analytic_equation T p)).continuousAt
    refine (hc'.comp_continuousOn
      (hf.continuous.prodMk NNReal.continuous_coe.continuousOn)).congr ?_
    exact fun t _ => (determinant_eq T t (f t)).symm
  have hr (t : Sensitivity) (ht : A < t) :=
    last_regular hb (hba.trans_lt ht) (f t) (hf.equilibrium t ht)
  have hn {s t : Sensitivity} (hs : A < s) (ht : A < t) (hn' : d s ≤ 0) (hp : 0 < d t) :
      False := by
    obtain ⟨u,hu,he⟩ := isPreconnected_Ioi.intermediate_value
      (show s ∈ Ioi A from hs) (show t ∈ Ioi A from ht) hc ⟨hn',hp.le⟩
    exact orientation_ne T u (hr u hu) he
  rw [regular_rule T β (hf.equilibrium _ hβ) (hr _ hβ),
    regular_rule T γ (hf.equilibrium _ hγ) (hr _ hγ)]
  split_ifs with hp hq hq
  · rfl
  · exact (hn hγ hβ (le_of_not_gt hq) hp).elim
  · exact (hn hβ hγ (le_of_not_gt hp) hq).elim
  · rfl

/-- All components meeting a high regular slice are unbounded. Conversely
every unbounded component meets every such slice, with one common cutoff. -/
theorem Component.high_iff (hu : Component T U) (hs : Sections T (Ioi (B : ℝ)) b)
    (hβ : B < β) : (slices U β).Nonempty ↔ ¬ Bornology.IsBounded U := by
  have point {t : Sensitivity} (ht : B < t) (h : (slices U t).Nonempty) :
      ∃ i, b i t ∈ slices U t := by
    obtain ⟨v,hv⟩ := h
    obtain ⟨i,rfl⟩ := (hs.2 t ht).2.symm.subset (hu.equilibrium hv)
    exact ⟨i,hv⟩
  constructor
  · intro hn
    obtain ⟨i,hi⟩ := point hβ hn
    exact (selection hs i).unbounded hu hβ hi
  intro hn
  obtain ⟨t,ht,h⟩ := hu.arbitrarily_high hn B
  obtain ⟨i,hi⟩ := point ht h
  exact ⟨_,(selection hs i).component hu ht hβ hi⟩

end CQL.Ends
