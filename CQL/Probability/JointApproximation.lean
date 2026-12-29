module

public import CQL.Dynamics.JointEulerTracking
public import CQL.Dynamics.JointSemiflow
public import CQL.Probability.CalendarEuler

/-! Proposition A.5, Appendix lines 319–379 (physical PDF pp. 50–51).
Almost surely the actual affine joint process tracks the unique joint flow
on every finite forward window, including starts and ends between the dates
of the retained-prior harmonic clock. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace CQL.Probability
variable {A S Ω : Type*} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
variable [MeasurableSpace A] [MeasurableSpace S] [mΩ : MeasurableSpace Ω]
variable {D : ObjectiveModel A S} {R : RewardLaws A} {X : Draws Ω A S} {P : Measure Ω}
variable [IsProbabilityMeasure P] {β : Sensitivity} {κ : Prior S} {v₀ : Valuation S} {M₂ : ℝ}

def retainedMesh (D : ObjectiveModel A S) (κ : Prior S) : TimeMesh :=
  let := D.reducedSupport.nonempty_class
  harmonicMesh (retainedPrior D κ)

def jointInterpolation (D : ObjectiveModel A S) (X : Draws Ω A S) (κ : Prior S) (v₀ : Valuation S)
    (x : Ω) := (retainedMesh D κ).affine (jointObservationState D X κ v₀ x)

omit [MeasurableSpace A] [MeasurableSpace S] mΩ in
theorem jointInterpolation_eq (D : ObjectiveModel A S) (X : Draws Ω A S) (κ : Prior S) (v₀ : Valuation S)
    (x : Ω) (n : ℕ) (t : ℝ) (ht : t ∈ Icc (learningClock (retainedPrior D κ) n)
      (learningClock (retainedPrior D κ) (n+1))) :
    let τ := learningClock (retainedPrior D κ)
    let z := jointObservationState D X κ v₀ x
    jointInterpolation D X κ v₀ x t = z n + ((t-τ n)/(τ (n+1)-τ n)) • (z (n+1)-z n) :=
  (retainedMesh D κ).affine_on _ n ht

/-- A single full-measure event works for all real starts sufficiently far out,
every positive finite time horizon and all times in that window. The same
compact subset of the relative domain contains every forward interpolation point. -/
theorem ObjectiveSampling.jointAffineTracking (h : ObjectiveSampling D R X P β κ v₀) (hm : RewardMoments D R M₂) :
    ∀ᵐ x ∂P,
      let z := jointObservationState D X κ v₀ x
      let Z := jointInterpolation D X κ v₀ x
      ContinuousOn Z (Ici 0) ∧
      (∃ K : Set (Valuation D.ActiveClass × Valuation D.ActiveClass), IsCompact K ∧
        K ⊆ jointStateDomain D.ActiveClass ∧ MapsTo Z (Ici 0) K) ∧
      MapsTo Z (Ici 0) (jointStateDomain D.ActiveClass) ∧
      TracksAllWindows (jointFlow D.reducedTree β) Z ∧ realTimeLimits Z = subsequentialLimits z := by
  let := D.reducedSupport.nonempty_class
  let M := retainedMesh D κ
  filter_upwards [h.compact_joint_path hm,h.cumulativeInnovation_converges hm] with x hK hnoise
  obtain ⟨K,hk,cv,hd,hz⟩ := hK
  obtain ⟨l,hl⟩ := hnoise
  let z := jointObservationState D X κ v₀ x
  let p := cumulativeInnovation D X β κ v₀ x
  have he (k : ℕ) : jointToSufficient (z (k+1))-jointToSufficient (z k) =
      M.step k • sufficientDrift D.reducedTree β (jointToSufficient (z k)) + (p (k+1)-p k) := by
    change _ = (harmonicMesh (retainedPrior D κ)).step k • _ + _
    rw [harmonicMesh_step]
    exact calendarEuler D X β κ v₀ x k
  have g := M.jointEulerTracking D.reducedTree β z p hl (harmonicMesh_step_tendsto (retainedPrior D κ))
    he hk cv hd hz (jointFlow D.reducedTree β)
    (fun q hq => jointFlow_zero _ _ (hd hq)) (fun q hq => jointFlow_trajectory _ _ (hd hq))
    (fun b => jointFlow_continuousOn_compact _ _ b hk hd)
  exact ⟨M.continuousOn_affine z,⟨K,hk,hd,g.1⟩,fun t ht => hd (g.1 ht),g.2⟩

end CQL.Probability
