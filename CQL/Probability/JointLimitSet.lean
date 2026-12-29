module

public import CQL.Probability.JointApproximation
public import CQL.Dynamics.JointAPTLimits

/-! Proposition A.5, Appendix lines 328–330 and 373–382, pp. 50–51.
The limiting set is defined by strictly increasing subsequences of the
actual physical grid states. Internal chain transitivity is for the actual
joint flow with every intermediate orbit segment inside that same set. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace CQL.Probability
variable {A S Ω : Type*} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
variable [MeasurableSpace A] [MeasurableSpace S] [mΩ : MeasurableSpace Ω]
variable {D : ObjectiveModel A S} {R : RewardLaws A} {X : Draws Ω A S} {P : Measure Ω}
variable [IsProbabilityMeasure P] {β : Sensitivity} {κ : Prior S} {v₀ : Valuation S} {M₂ : ℝ}

theorem ObjectiveSampling.jointLimitSet (h : ObjectiveSampling D R X P β κ v₀) (hm : RewardMoments D R M₂) :
    ∀ᵐ x ∂P, let K := subsequentialLimits (jointObservationState D X κ v₀ x)
      K.Nonempty ∧ IsCompact K ∧ IsConnected K ∧ K ⊆ jointStateDomain D.ActiveClass ∧
      (∀ t ≥ 0, jointFlow D.reducedTree β t '' K = K) ∧
      InternallyChainTransitive (jointFlow D.reducedTree β) K := by
  filter_upwards [h.jointAffineTracking hm] with x hx
  obtain ⟨K,hK,hD,htrap⟩ := hx.2.1
  have he := (eventually_ge_atTop (0:ℝ)).mono fun _ ht => htrap ht
  have limits := jointFlow_compact_limit_properties D.reducedTree β hK hD he hx.1 hx.2.2.2.1
  simpa only [hx.2.2.2.2] using limits

/-- Main Proposition 1 on its single full-measure event. The same physical path
has bounded valuations and positive limiting minimum frequency, tracks the joint
ODE over every finite real-time window, and has this invariant, internally
chain transitive set of discrete subsequential limits. -/
theorem ObjectiveSampling.continuousTimeApproximation (h : ObjectiveSampling D R X P β κ v₀)
    (hm : RewardMoments D R M₂) :
    ∀ᵐ x ∂P,
      let z := jointObservationState D X κ v₀ x
      let Z := jointInterpolation D X κ v₀ x
      let K := subsequentialLimits z
      (∃ B : ℝ, ∀ n, ‖D.restrictValuation (pathValue X κ v₀ n x)‖ ≤ B) ∧
      0 < liminf (fun n => minimumCoordinate D.reducedSupport.nonempty_class (retainedFrequency D κ X n x)) atTop ∧
      MapsTo Z (Ici 0) (jointStateDomain D.ActiveClass) ∧ TracksAllWindows (jointFlow D.reducedTree β) Z ∧
      realTimeLimits Z = K ∧ K.Nonempty ∧ IsCompact K ∧ IsConnected K ∧ K ⊆ jointStateDomain D.ActiveClass ∧
      (∀ t ≥ 0, jointFlow D.reducedTree β t '' K = K) ∧ InternallyChainTransitive (jointFlow D.reducedTree β) K := by
  filter_upwards [h.activeBoundednessAndSampling hm,h.jointAffineTracking hm,h.jointLimitSet hm] with x hb hz hk
  exact ⟨hb.2.1,hb.2.2.1,hz.2.2.1,hz.2.2.2.1,hz.2.2.2.2,hk⟩

end CQL.Probability
