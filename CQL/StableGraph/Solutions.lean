module

public import CQL.StableGraph.Field

/-!
# Exact correspondence with physical solutions

For each admissible pair the global joint solution gives a solution
in the chart. Analytic uniqueness identifies every finite segment.
The inverse is continuous at the stationary point, so convergence in
the chart is equivalent to convergence in physical coordinates.
-/

@[expose] public section
noncomputable section
namespace CQL.Cycling.Robust.Θ

open Set Filter AnalyticFlow StableGraph
open scoped Topology

variable (θ : Θ) {β : Sensitivity} {V : Valuation Classes}
  {z : JointChart} {y : Joint} {p : ℝ × ℝ} {t : ℝ}

theorem read_reaches (β : Sensitivity) (hy : y ∈ jointStateDomain Classes) (ht : 0 ≤ t) :
    Reaches θ.chartOpen (θ.skewField β) (θ.readJoint y) t
      (θ.readJoint (jointFlow θ.tree β t y)) := by
  let γ := fun s => jointFlow θ.tree β s y
  have hh : IsJointTrajectoryOn θ.tree β γ (Ici 0) := jointFlow_trajectory θ.tree β hy
  refine ⟨θ.readJoint ∘ γ, ?_, rfl, ?_, ?_⟩
  · exact congrArg θ.readJoint (jointFlow_zero θ.tree β hy)
  · rw [uIcc_of_le ht]
    exact fun _ hs => θ.read_domain (hh.1 hs.1)
  · rw [uIcc_of_le ht]
    exact (θ.read_curve hh).mono Icc_subset_Ici_self

theorem skew_forward (β : Sensitivity) :
    Forward θ.chartOpen (θ.skewField β) := by
  refine ⟨θ.chart_isOpen,θ.analytic_skewField β,?_⟩
  intro z hz t ht
  have hr := θ.read_reaches β ((θ.physical_domain z).mpr hz) ht
  rw [θ.read_physical hz] at hr
  exact hr.mem_domain

theorem skew_at (hv : IsSVE θ.tree β V) :
    Skew θ.chartOpen (θ.skewField β) (shares β V) := by
  refine ⟨θ.skew_forward β, θ.freq_pos (shares_mem β V), ?_, fun hr => θ.normal_segment hr⟩
  rw [θ.skew_plane β (θ.freq_pos (shares_mem β V)), θ.zero_of_sve hv]
  rfl

theorem physical_equilibrium (hv : IsSVE θ.tree β V) :
    θ.physicalAt (shares β V,0) = (V, propensity θ.tree β V) := by
  simpa only [physicalAt, statisticAt, add_zero, reconstruct, plane] using θ.reconstruct_sve hv

theorem stable_read (hv : IsSVE θ.tree β V) (hy : y ∈ jointStateDomain Classes) :
    y ∈ jointStableSet θ β V ↔
      Converges θ.chartOpen (θ.skewField β) (shares β V,0) (θ.readJoint y) := by
  let p : JointChart := (shares β V,0)
  have hp : p ∈ θ.chartOpen := (θ.skew_at hv).center
  have he : θ.readJoint (V,propensity θ.tree β V) = p := by
    rw [← θ.physical_equilibrium hv]
    exact θ.read_physical hp
  have hr : ∀ t ≥ 0, flow θ.chartOpen (θ.skewField β) (θ.readJoint y,t) =
      θ.readJoint (jointFlow θ.tree β t y) :=
    fun _ ht => (θ.read_reaches β hy ht).flow_eq (θ.analytic_skewField β)
  constructor
  · intro hm
    have hc := (θ.analytic_readJoint.continuous.tendsto _).comp hm.2
    rw [he] at hc
    exact ⟨θ.read_domain hy, hc.congr' ((eventually_ge_atTop (0:ℝ)).mono
      fun t ht => (hr t ht).symm)⟩
  · intro hc
    refine ⟨hy, ?_⟩
    rw [← θ.physical_equilibrium hv]
    apply ((θ.analytic_physicalAt p hp).continuousAt.tendsto.comp hc.2).congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    rw [Function.comp_apply, hr t ht, θ.physical_read (jointFlow_mem _ _ hy ht)]

theorem stable_chart (hv : IsSVE θ.tree β V) :
    θ.readJoint '' jointStableSet θ β V =
      {w | Converges θ.chartOpen (θ.skewField β) (shares β V,0) w} := by
  ext w
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact (θ.stable_read hv hy.1).mp hy
  · intro hw
    have hr := θ.read_physical hw.1
    refine ⟨θ.physicalAt w, (θ.stable_read hv ((θ.physical_domain _).mpr hw.1)).mpr ?_, hr⟩
    rw [hr]
    exact hw

end CQL.Cycling.Robust.Θ
