module

public import CQL.PlaneCycle.Planar

/-!
# Periodic limits in valuation and visit-frequency coordinates

The forward coordinate map is continuous on the ambient space.
Its inverse is used only at positive frequencies, including at the
limiting periodic orbit.
-/

@[expose] public section
noncomputable section
namespace CQL.Cycling.Robust
open Set Filter
open scoped Topology
variable {θ : Θ} {β : Sensitivity} {V : Valuation Classes}
  {p : ℝ → ℝ × ℝ} {w γ : ℝ → Joint}

theorem joint_limits (hw : IsJointTrajectoryOn θ.tree β w (Ici 0))
    (hγ : IsSufficientTrajectoryOn θ.tree β γ univ)
    (he : realTimeLimits (jointToSufficient ∘ w) = range γ) :
    realTimeLimits w = range (sufficientToJoint ∘ γ) := by
  ext x
  constructor
  · rintro ⟨t,ht,hl⟩
    have hm : jointToSufficient x ∈ range γ := by
      rw [← he]
      exact ⟨t,ht,(contDiff_jointToSufficient.continuous.tendsto x).comp hl⟩
    obtain ⟨u,hu⟩ := hm
    have hx : x ∈ jointStateDomain Classes :=
      (jointToSufficient_mem_iff x).mp (hu ▸ hγ.1 (mem_univ u))
    exact ⟨u,(congrArg sufficientToJoint hu).trans
      (sufficientToJoint_jointToSufficient (mem_positiveFrequencyDomain.mpr hx.2.1))⟩
  · rintro ⟨u,rfl⟩
    have hm : γ u ∈ realTimeLimits (jointToSufficient ∘ w) := by rw [he]; exact mem_range_self _
    obtain ⟨t,ht,hl⟩ := hm
    have hpos := mem_positiveFrequencyDomain.mpr (hγ.1 (mem_univ u)).1.1
    refine ⟨t,ht,((differentiableAt_sufficientToJoint hpos).continuousAt.tendsto.comp hl).congr' ?_⟩
    filter_upwards [ht.eventually (eventually_ge_atTop (0:ℝ))] with n hn
    exact sufficientToJoint_jointToSufficient (mem_positiveFrequencyDomain.mpr (hw.1 hn).2.1)

theorem PlanarCycle.joint (h : PlanarCycle θ β V)
    (hw : IsJointTrajectoryOn θ.tree β w (Ici 0))
    (h₀ : jointToSufficient (w 0) ∈ range θ.plane) (hne : ∃ t ≥ 0, w t ≠ w 0) :
    ∃ η : ℝ → Joint, ∃ T > (0:ℝ), IsJointTrajectoryOn θ.tree β η univ ∧
      Function.Periodic η T ∧ (∃ t s, η t ≠ η s) ∧
      range (jointToSufficient ∘ η) ⊆ range θ.plane ∧ realTimeLimits w = range η := by
  obtain ⟨t,ht,hn⟩ := hne
  have he (u : ℝ) (hu : 0 ≤ u) : sufficientToJoint (jointToSufficient (w u)) = w u :=
    sufficientToJoint_jointToSufficient (mem_positiveFrequencyDomain.mpr (hw.1 hu).2.1)
  have hc : jointToSufficient (w t) ≠ jointToSufficient (w 0) :=
    fun e => hn ((he t ht).symm.trans ((congrArg sufficientToJoint e).trans (he 0 le_rfl)))
  obtain ⟨η,T,hT,hd,hper,⟨a,b,hab⟩,hs,hl⟩ :=
    h.sufficient_nonstationary hw.toSufficient h₀ ⟨t,ht,hc⟩
  have hr (u : ℝ) : jointToSufficient (sufficientToJoint (η u)) = η u :=
    jointToSufficient_sufficientToJoint (mem_positiveFrequencyDomain.mpr (hd.1 (mem_univ u)).1.1)
  refine ⟨sufficientToJoint ∘ η,T,hT,hd.toJoint,fun s => congrArg sufficientToJoint (hper s),
    ⟨a,b,fun e => hab ((hr a).symm.trans ((congrArg jointToSufficient e).trans (hr b)))⟩,
    ?_,joint_limits hw hd hl⟩
  rintro _ ⟨s,rfl⟩
  exact hs ⟨s,(hr s).symm⟩

end CQL.Cycling.Robust
