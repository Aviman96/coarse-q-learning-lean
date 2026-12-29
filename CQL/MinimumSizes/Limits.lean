module

public import CQL.MinimumSizes.Forward
public import CQL.Probability.CyclingBounds
public import CQL.Probability.JointLimitSet

/-! # The common chain argument for the deterministic and sampled paths -/

@[expose] public section
noncomputable section
namespace CQL.MinimumSizes

open Set Filter MeasureTheory Probability
open scoped Topology

variable {A S Ω : Type*} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
  [MeasurableSpace A] [MeasurableSpace S] [MeasurableSpace Ω]
  {D : ObjectiveModel A S} {R : RewardLaws A} {X : Draws Ω A S} {P : Measure Ω}
  [IsProbabilityMeasure P] {β : Sensitivity} {κ : Prior S} {v₀ : Valuation S} {M₂ : ℝ}

omit [MeasurableSpace S] in
theorem point_of_singleton {T : ReducedTree S}
    (hn : ∀ L, IsNormalizedChainSet T β L → ∃ p, IsSVE T β p ∧ L = {p})
    (hj : ∀ L, IsJointChainSet T β L → ∃ p, IsSVE T β p ∧ L = {(p,propensity T β p)}) :
    PointConvergent T β := by
  apply pointConvergent_of_trajectories
  · intro v hv
    obtain ⟨p,hp,he⟩ := hn _ (normalized_orbit hv).2.2
    exact ⟨p,hp,hv.tendsto_of_realTimeLimits_eq_singleton he⟩
  · intro z hz
    obtain ⟨p,hp,he⟩ := hj _ (joint_orbit hz).2.2.2.2
    exact ⟨p,hp,hz.tendsto_of_realTimeLimits_eq_singleton he⟩

theorem harmonic_limit (h : ObjectiveSampling D R X P β κ v₀) (hm : RewardMoments D R M₂) :
    ∀ᵐ x ∂P, let L := subsequentialLimits (jointObservationState D X κ v₀ x)
      IsJointChainSet D.reducedTree β L ∧ IsConnected L ∧
        ∀ p ∈ L, ∃ z, z 0 = p ∧ (∀ t, z t ∈ L) ∧ IsJointTrajectoryOn D.reducedTree β z univ ∧
          ∃ M, ∀ t, ‖z t‖ ≤ M := by
  filter_upwards [h.jointLimitSet hm] with x hx
  obtain ⟨hn,hc,hconn,hd,hi,hct⟩ := hx
  have he : IsJointChainSet D.reducedTree β
      (subsequentialLimits (jointObservationState D X κ v₀ x)) :=
    ⟨hn,hc,hd,hi,hct⟩
  exact ⟨he,hconn,fun _ hp => joint_history he hp⟩

end CQL.MinimumSizes
