module

public import CQL.StableGraph.Squeeze
public import CQL.Examples.CyclingSpectrum

/-!
# The three-dimensional graph and its intersection with the invariant plane

The domain of the graph is precisely the set of attainable initial
discrepancies for a converging orbit. There is no global assertion
that this open set is the entire ambient vector space.
-/

@[expose] public section
noncomputable section
namespace CQL.Cycling.Robust

open Set Filter StableGraph
open scoped Topology
variable {θ : Θ} {β : Sensitivity} {V : Valuation Classes}

theorem SourceData.stable_graph (h : SourceData θ β V) :
    AnalyticGraph (θ.readJoint '' jointStableSet θ β V) (shares β V) := by
  obtain ⟨R⟩ := PlanarSource.repeller_of_source (θ.zero_of_sve h.equilibrium)
    (θ.analyticAt_field β (shares_mem β V)).differentiableAt h.positive
  obtain ⟨T,ht,hb⟩ := θ.contraction_time h.equilibrium R
  rw [θ.stable_chart h.equilibrium]
  exact (θ.skew_at h.equilibrium).graph ht hb

theorem SourceData.in_plane (h : SourceData θ β V) :
    jointStableSet θ β V ∩ {y | jointToSufficient y ∈ range θ.plane} =
      {(V,propensity θ.tree β V)} := by
  have he := h.stable_graph.plane
  have hv := θ.physical_equilibrium h.equilibrium
  ext y
  constructor
  · rintro ⟨hy,hm⟩
    have hu : jointToSufficient y ∈ sufficientStateDomain Classes :=
      (jointToSufficient_mem_iff _).mpr hy.1
    have hd : (θ.readJoint y).2 = 0 := by
      rw [← θ.read_transform]
      exact (θ.mem_plane_iff hu).mp hm
    have hi : θ.readJoint y ∈ θ.readJoint '' jointStableSet θ β V ∩ {z | z.2 = 0} :=
      ⟨mem_image_of_mem _ hy,hd⟩
    rw [he,mem_singleton_iff] at hi
    rw [mem_singleton_iff, ← θ.physical_read hy.1, hi, hv]
  · rintro (rfl : y = (V,propensity θ.tree β V))
    have hi := he.symm.subset (mem_singleton _)
    obtain ⟨w,hw,hq⟩ := hi.1
    have hw' : w = (V,propensity θ.tree β V) := by
      rw [← θ.physical_read hw.1,hq,hv]
    exact ⟨hw' ▸ hw, ⟨shares β V,(equilibrium_statistic h.equilibrium).symm⟩⟩

theorem SourceData.normal_injective (h : SourceData θ β V) :
    InjOn (fun y => (θ.readJoint y).2) (jointStableSet θ β V) := by
  obtain ⟨_,g,_,_,_,_,he⟩ := h.stable_graph
  intro u hu v hv hd
  have hu' := ((he _).mp (mem_image_of_mem θ.readJoint hu)).2
  have hv' := ((he _).mp (mem_image_of_mem θ.readJoint hv)).2
  have hr : θ.readJoint u = θ.readJoint v := Prod.ext
    (hu'.trans ((congrArg g hd).trans hv'.symm)) hd
  exact (θ.physical_read hu.1).symm.trans ((congrArg θ.physicalAt hr).trans
    (θ.physical_read hv.1))

theorem normal_dimension : Module.finrank ℝ (Valuation Classes) = 3 := by
  simp [Valuation,Module.finrank_fintype_fun_eq_card,Classes]

end CQL.Cycling.Robust
