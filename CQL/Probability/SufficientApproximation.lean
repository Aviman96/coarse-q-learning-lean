module

public import CQL.Dynamics.SufficientEulerTracking
public import CQL.Probability.JointApproximation

/-! Appendix A.5, pp. 50–51, lines 343–383. Realized sufficient-statistic
interpolation, uniform integral residual and the return to joint coordinates. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Interval
namespace CQL.Probability
variable {A S Ω : Type*} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
variable [MeasurableSpace A] [MeasurableSpace S] [mΩ : MeasurableSpace Ω]
variable {D : ObjectiveModel A S} {R : RewardLaws A} {X : Draws Ω A S} {P : Measure Ω}
variable [IsProbabilityMeasure P] {β : Sensitivity} {κ : Prior S} {v₀ : Valuation S} {M₂ : ℝ}

def sufficientInterpolation (D : ObjectiveModel A S) (X : Draws Ω A S) (κ : Prior S) (v₀ : Valuation S)
    (x : Ω) := (retainedMesh D κ).affine (jointToSufficient ∘ jointObservationState D X κ v₀ x)

theorem ObjectiveSampling.sufficientAffineTracking (h : ObjectiveSampling D R X P β κ v₀) (hm : RewardMoments D R M₂) :
    ∀ᵐ x ∂P, let W := sufficientInterpolation D X κ v₀ x
      let QW := sufficientToJoint ∘ W
      (∃ G : Set (Valuation D.ActiveClass × Valuation D.ActiveClass), IsCompact G ∧
        G ⊆ sufficientStateDomain D.ActiveClass ∧ MapsTo W (Ici 0) G) ∧
      Tendsto (fun t => dist (jointInterpolation D X κ v₀ x t) (QW t)) atTop (𝓝 0) ∧
      TracksAllWindows (sufficientFlow D.reducedTree β) W ∧ TracksAllWindows (jointFlow D.reducedTree β) QW ∧
      ∀ b > 0, ∀ ε > 0, ∀ᶠ t in atTop, ∀ u ∈ Icc 0 b,
        ‖W (t+u)-W t-∫ s in (0:ℝ)..u, sufficientDrift D.reducedTree β (W (t+s))‖ < ε := by
  let := D.reducedSupport.nonempty_class
  filter_upwards [h.compact_joint_path hm,h.cumulativeInnovation_converges hm] with x hK hnoise
  obtain ⟨K,hk,_,hd,hz⟩ := hK
  obtain ⟨l,hl⟩ := hnoise
  let z := jointObservationState D X κ v₀ x
  let p := cumulativeInnovation D X β κ v₀ x
  refine (retainedMesh D κ).sufficientEulerTracking D.reducedTree β z p hl
    (harmonicMesh_step_tendsto (retainedPrior D κ)) ?_ hk hd hz
  intro k
  change _ = (harmonicMesh (retainedPrior D κ)).step k • _ + _
  rw [harmonicMesh_step]
  exact calendarEuler D X β κ v₀ x k

/-- The transformed sufficient interpolation has the same complete limit set
as the discretely sampled joint states, although it need not equal their
piecewise affine path between sampling dates. -/
theorem ObjectiveSampling.sufficientInterpolation_limits (h : ObjectiveSampling D R X P β κ v₀)
    (hm : RewardMoments D R M₂) :
    ∀ᵐ x ∂P, realTimeLimits (sufficientToJoint ∘ sufficientInterpolation D X κ v₀ x) =
      subsequentialLimits (jointObservationState D X κ v₀ x) := by
  filter_upwards [h.sufficientAffineTracking hm,h.jointAffineTracking hm] with x hs hz
  rw [← hz.2.2.2.2]
  ext q
  constructor
  · rintro ⟨t,ht,hq⟩
    refine ⟨t,ht,hq.congr_dist ?_⟩
    exact (hs.2.1.comp ht).congr' (.of_forall fun _ => dist_comm _ _)
  · rintro ⟨t,ht,hq⟩
    exact ⟨t,ht,hq.congr_dist (hs.2.1.comp ht)⟩

end CQL.Probability
