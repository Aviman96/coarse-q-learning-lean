module

public import CQL.Probability.IPWAffine
public import CQL.Probability.IPWConditional
public import CQL.Probability.IPWDrift
public import CQL.Probability.IPWFrozen

/-!
# Estimated inverse propensities, Proposition A.9

The valuation coordinate follows the normalized ODE on the slow clock.
The two simultaneous conclusions about the estimator concern a moving
target and a single eventual date common to all active classes.
-/

@[expose] public section
noncomputable section
namespace CQL.Probability.IPW
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology

variable {A S Ω : Type*} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
variable {D : ObjectiveModel A S} {X : Draws Ω A S} {β : Sensitivity}
variable {ℓ v₀ : Valuation S} {x : Ω}

theorem Good.tracks (h : Good D X β ℓ v₀ x) :
    TracksAllWindows (normalizedFlow D.reducedTree β) (mesh.affine (V D X ℓ v₀ x)) := by
  obtain ⟨_, _, hv, _⟩ := h.bounded_tracking
  obtain ⟨l,hp⟩ := h.noise_limit
  refine normalized_tracking D.reducedTree β mesh _ _ _ hp h.error_zero ?_ hv ?_
  · simpa only [show mesh.step = slow from funext mesh_step] using slow_zero
  · intro k
    rw [decomposition D X β ℓ v₀ x k, add_right_inj]
    funext s
    exact (partial_step (fun j => noise D X β ℓ v₀ x j s) k).symm

theorem Sampling.learn [MeasurableSpace A] [MeasurableSpace S] [MeasurableSpace Ω]
    {R : RewardLaws A} {P : Measure Ω} [IsProbabilityMeasure P] {M₂ : ℝ}
    (h : Sampling D R X P β ℓ v₀) (hm : RewardMoments D R M₂)
    (hℓ : D.restrictValuation ℓ ∈ positiveSimplex D.ActiveClass) :
    ∀ᵐ x ∂P,
      (∀ k, Z D X ℓ x k ∈ positiveSimplex D.ActiveClass) ∧
      (∃ B : ℝ, ∀ k, ‖value X ℓ v₀ k x‖ ≤ B) ∧
      (∀ s, Tendsto (fun k => Z D X ℓ x k s -
        propensity D.reducedTree β (V D X ℓ v₀ x k) s) atTop (𝓝 0)) ∧
      (∃ N : ℕ, ∀ k ≥ N, ∀ s : D.ActiveClass,
        cutoff k < Z D X ℓ x k s ∧ denom X ℓ k x s.val = Z D X ℓ x k s) ∧
      TracksAllWindows (normalizedFlow D.reducedTree β) (mesh.affine (V D X ℓ v₀ x)) := by
  filter_upwards [h.good hm] with x hx
  obtain ⟨B,hv,_,ht⟩ := hx.bounded_tracking
  exact ⟨interior D X ℓ x hℓ hx.active, ⟨B,hv⟩, ht, hx.eventual_floor, hx.tracks⟩

end CQL.Probability.IPW
