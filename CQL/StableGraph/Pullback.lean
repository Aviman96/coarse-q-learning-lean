module

public import CQL.StableGraph.Injection
import Mathlib.Analysis.Analytic.Constructions

/-!
# An embedded analytic stable manifold in both physical charts

The global parameterization has an analytic left inverse on physical
states, given by the three discrepancy coordinates themselves. The
open parameter domain is not assumed to be the entire normal space.
-/

@[expose] public section
noncomputable section
namespace CQL.Cycling.Robust

open Set Filter StableGraph
open scoped Topology
variable {θ : Θ} {β : Sensitivity} {V : Valuation Classes}

structure JointManifold (θ : Θ) (β : Sensitivity) (V : Valuation Classes) : Prop where
  dimension : Module.finrank ℝ JointChart = 5
  normal : Module.finrank ℝ (Valuation Classes) = 3
  chart : IsOpen θ.chartOpen ∧ AnalyticOnNhd ℝ θ.physicalAt θ.chartOpen ∧
    AnalyticOnNhd ℝ θ.readJoint (jointStateDomain Classes) ∧
    BijOn θ.physicalAt θ.chartOpen (jointStateDomain Classes) ∧
    LeftInvOn θ.readJoint θ.physicalAt θ.chartOpen ∧
    LeftInvOn θ.physicalAt θ.readJoint (jointStateDomain Classes)
  graph : AnalyticGraph (θ.readJoint '' jointStableSet θ β V) (shares β V)
  statistic : AnalyticGraph (θ.readStatistic '' (jointToSufficient '' jointStableSet θ β V))
    (shares β V)
  parametric : ∃ (U : Set (Valuation Classes)) (f : Valuation Classes → Joint),
    IsOpen U ∧ 0 ∈ U ∧ f 0 = (V,propensity θ.tree β V) ∧ AnalyticOnNhd ℝ f U ∧
    f '' U = jointStableSet θ β V ∧ (∀ d ∈ U, (θ.readJoint (f d)).2 = d)
  intersection : jointStableSet θ β V ∩ {y | jointToSufficient y ∈ range θ.plane} =
    {(V,propensity θ.tree β V)}

theorem Θ.physical_bijective (θ : Θ) :
    BijOn θ.physicalAt θ.chartOpen (jointStateDomain Classes) := by
  refine ⟨fun z hz => (θ.physical_domain z).mpr hz, ?_, ?_⟩
  · intro z hz w hw he
    exact (θ.read_physical hz).symm.trans ((congrArg θ.readJoint he).trans (θ.read_physical hw))
  · exact fun y hy => ⟨θ.readJoint y,θ.read_domain hy,θ.physical_read hy⟩

theorem SourceData.manifold (h : SourceData θ β V) : JointManifold θ β V := by
  refine ⟨jointChart_dimension, normal_dimension,
    ⟨θ.chart_isOpen,θ.analytic_physicalAt, fun _ _ => θ.analytic_readJoint.contDiffAt.analyticAt,
      θ.physical_bijective, fun _ => θ.read_physical, fun _ => θ.physical_read⟩,
    h.stable_graph, ?_, ?_, h.in_plane⟩
  · rw [image_image, show (fun y => θ.readStatistic (jointToSufficient y)) = θ.readJoint from
      funext θ.read_transform]
    exact h.stable_graph
  obtain ⟨U,g,ho,hu,h₀,ha,hg⟩ := h.stable_graph
  let Z (d : Valuation Classes) := (g d,d)
  have he {d : Valuation Classes} (hd : d ∈ U) :
      Z d ∈ θ.chartOpen ∧ θ.physicalAt (Z d) ∈ jointStableSet θ β V := by
    obtain ⟨w,hw,hh⟩ := (hg (Z d)).mpr ⟨hd,rfl⟩
    rw [← hh, θ.physical_read hw.1]
    exact ⟨θ.read_domain hw.1,hw⟩
  refine ⟨U,θ.physicalAt ∘ Z,ho,hu,?_,?_,?_,?_⟩
  · change θ.physicalAt (g 0,0) = _
    rw [h₀, θ.physical_equilibrium h.equilibrium]
  · intro d hd
    exact (θ.analytic_physicalAt _ (he hd).1).comp_of_eq
      ((ha d hd).prod analyticAt_id) rfl
  · apply Subset.antisymm
    · rintro _ ⟨d,hd,rfl⟩
      exact (he hd).2
    intro w hw
    obtain ⟨hd,hh⟩ := (hg _).mp (mem_image_of_mem θ.readJoint hw)
    have hw' : Z (θ.readJoint w).2 = θ.readJoint w := Prod.ext hh.symm rfl
    exact ⟨_,hd,(congrArg θ.physicalAt hw').trans (θ.physical_read hw.1)⟩
  · intro d hd
    rw [Function.comp_apply, θ.read_physical (he hd).1]

end CQL.Cycling.Robust
