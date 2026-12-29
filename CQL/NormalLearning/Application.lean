module

public import CQL.NormalLearning.Bayes
public import CQL.NormalLearning.Variance
public import CQL.StochasticCycle.Persistent

/-!
# Vanishing variance on the cycling paths of Theorem 7

December §5.1, lines 1770–1772, and Theorem 7(iii), lines 1023–1033.
The means and their evaluation times are given by normalizing the
subjective likelihood. The observations and their almost-sure statements
use the objective law. All conclusions hold together.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology
namespace CQL.NormalLearning
open Probability Cycling Cycling.Robust

universe a i w
variable {A : Type a} {S : Type i} {Ω : Type w}
  [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
  [MeasurableSpace A] [MeasurableSpace S] [MeasurableSpace Ω]
  {D : ObjectiveModel A S} {X : Draws Ω A S} {R : RewardLaws A}
  {P : Measure Ω} [IsProbabilityMeasure P] {M₂ : ℝ} {β : Sensitivity}
  {κ : Prior S} {v₀ : Valuation S}

def posteriorState (D : ObjectiveModel A S) (v : Noise S) (X : Draws Ω A S)
    (κ : Prior S) (v₀ : Valuation S) (x : Ω) (k : ℕ) :=
  (D.restrictValuation (movingMean v X κ v₀ x k),retainedFrequency D κ X k x)

omit [MeasurableSpace A] [MeasurableSpace S] [MeasurableSpace Ω] in
theorem posterior_path (v : Noise S) (x : Ω) :
    posteriorState D v X κ v₀ x = jointObservationState D X κ v₀ x := by
  funext k
  rw [posteriorState,means]
  rfl

def CyclingBeliefs (θ : Θ) (β : Sensitivity) : Prop :=
  ∀ {A : Type a} {S : Type i} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
    [MeasurableSpace A] [MeasurableSpace S] {Ω : Type w} [MeasurableSpace Ω]
    {D : ObjectiveModel A S} {e : D.ActiveClass ≃ Classes} {R : RewardLaws A}
    {X : Draws Ω A S} {P : Measure Ω} [IsProbabilityMeasure P]
    {κ : Prior S} {v₀ : Valuation S} {M₂ : ℝ},
    TableRelabel D.reducedTree θ.tree e →
    ObjectiveSampling D R X P β κ v₀ → RewardMoments D R M₂ →
    ∀ᵐ x ∂P, ∀ v : Noise S,
      (∀ s : D.ActiveClass, Tendsto (fun k => movingVariance v X κ v₀ x k s.val)
        atTop (𝓝 0)) ∧ Concentrates D v X κ v₀ x ∧
      GridSelection θ D.reducedTree e β (posteriorState D v X κ v₀ x)

theorem cycling_beliefs {θ : Θ} (h : PhysicalSelection.{a,i,w} θ β) :
    CyclingBeliefs.{a,i,w} θ β := by
  intro A I _ _ _ _ _ _ Ω _ D e R X P _ κ v₀ M₂ rel hs hm
  filter_upwards [h rel hs hm,learning_certainty hs hm] with x hx hV v
  rw [posterior_path]
  exact ⟨(hV v).1,(hV v).2,hx⟩

/-- The nonconstant orbit is the entire joint limit set. The posterior
mean path uses the same frequencies and draws as the original process. -/
theorem CyclingBeliefs.joint {θ : Θ} (h : CyclingBeliefs.{a,i,w} θ β)
    {e : D.ActiveClass ≃ Classes} (rel : TableRelabel D.reducedTree θ.tree e)
    (hs : ObjectiveSampling D R X P β κ v₀) (hm : RewardMoments D R M₂) :
    ∀ᵐ x ∂P, ∀ v : Noise S, let z := posteriorState D v X κ v₀ x
      (∀ s : D.ActiveClass, Tendsto (fun k => movingVariance v X κ v₀ x k s.val)
        atTop (𝓝 0)) ∧ Concentrates D v X κ v₀ x ∧
      (∃ γ : ℝ → Valuation D.ActiveClass × Valuation D.ActiveClass, ∃ T > (0:ℝ),
        IsJointTrajectoryOn D.reducedTree β γ univ ∧ Function.Periodic γ T ∧
        (∃ t s, γ t ≠ γ s) ∧ subsequentialLimits z = range γ) ∧
      (¬ ∃ m, Tendsto (fun k => (z k).1) atTop (𝓝 m)) ∧
      (¬ ∃ q, Tendsto (fun k => logitProfile D.reducedTree.support β (z k).1) atTop (𝓝 q)) ∧
      (¬ ∃ p, Tendsto (fun k => propensity D.reducedTree β (z k).1) atTop (𝓝 p)) := by
  filter_upwards [h rel hs hm] with x hx v
  obtain ⟨hv,hc,hg⟩ := hx v
  obtain ⟨γ,T,hT,hd,hper,hn,he,_⟩ := hg.active
  exact ⟨hv,hc,⟨γ,T,hT,hd,hper,hn,he⟩,hg.variation⟩

/-- A common relative open neighborhood of the positive perturbation
and a uniform finite threshold, both chosen before the experiment. -/
theorem persistent_beliefs :
    ∃ U : Set Θ, IsOpen U ∧ plus ∈ U ∧ ∃ b : Sensitivity, 0 < b ∧
      ∀ θ ∈ U, ∀ β ≥ b, RobustCycling.{a,i,w} θ β ∧ CyclingBeliefs.{a,i,w} θ β := by
  obtain ⟨U,hU,hp,b,hb,hr⟩ := uniform_cycling.{a,i,w}
  exact ⟨U,hU,hp,b,hb,fun θ hθ β hβ =>
    ⟨hr θ hθ β hβ,cycling_beliefs (hr θ hθ β hβ).stochastic⟩⟩

end CQL.NormalLearning
