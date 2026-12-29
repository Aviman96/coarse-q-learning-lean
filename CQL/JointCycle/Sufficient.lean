module

public import CQL.JointCycle.Forward

/-!
# Periodic limits in sufficient statistics

Point convergence in the actual chart forces convergence in sufficient
statistics by continuity. The converse follows on the admissible
equilibrium by continuity of division at positive frequencies.
-/

@[expose] public section
noncomputable section
namespace CQL.Cycling.Robust
open Set Filter
open scoped Topology
variable {θ : Θ} {β : Sensitivity} {V : Valuation Classes}
  {K : Set Joint} {w γ : ℝ → Joint} {z : Joint} {p : ℝ → ℝ × ℝ}

theorem equilibrium_statistic (hv : IsSVE θ.tree β V) :
    jointToSufficient (V,propensity θ.tree β V) = θ.plane (shares β V) := by
  rw [← θ.reconstruct_sve hv]
  exact jointToSufficient_sufficientToJoint
    (mem_positiveFrequencyDomain.mpr (θ.freq_pos (shares_mem β V)))

theorem statistic_stable_iff (hv : IsSVE θ.tree β V)
    (hw : IsSufficientTrajectoryOn θ.tree β w (Ici 0)) :
    sufficientToJoint (w 0) ∈ jointStableSet θ β V ↔
      Tendsto w atTop (𝓝 (θ.plane (shares β V))) := by
  change (sufficientToJoint ∘ w) 0 ∈ jointStableSet θ β V ↔ _
  rw [stable_iff hw.toJoint]
  constructor
  · intro h
    rw [← equilibrium_statistic hv]
    refine ((contDiff_jointToSufficient.continuous.tendsto _).comp h).congr' ?_
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    exact jointToSufficient_sufficientToJoint (mem_positiveFrequencyDomain.mpr (hw.1 ht).1.1)
  · intro h
    rw [← θ.reconstruct_sve hv]
    have hp : (θ.plane (shares β V)).1 ∈ positiveFrequencyDomain Classes :=
      mem_positiveFrequencyDomain.mpr (θ.freq_pos (shares_mem β V))
    exact (differentiableAt_sufficientToJoint (w := θ.plane (shares β V)) hp).continuousAt.tendsto.comp h

theorem SourceData.full_statistic (h : SourceData θ β V)
    (hw : IsSufficientTrajectoryOn θ.tree β w (Ici 0))
    (hn : ¬ Tendsto w atTop (𝓝 (θ.plane (shares β V)))) :
    SufficientOrbit θ β w := by
  obtain ⟨_,_,hp,_⟩ := h.off_plane hw.toJoint
    (mt (statistic_stable_iff h.equilibrium hw).mp hn)
  change StatisticImage θ β (realTimeLimits w)
  rw [statistic_limits hw]
  exact hp.statistic

end CQL.Cycling.Robust
