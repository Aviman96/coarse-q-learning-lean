module

public import CQL.NormalLearning.Adaptive
public import CQL.NormalLearning.Concentration
public import CQL.Probability.JointLimitSet

/-!
# Subjective uncertainty under the objective law

Only the original objective moment conditions are used here. Every
finite real history admits the subjective posterior, irrespective of
whether its reward values have atoms under the objective law.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter
open scoped Topology
namespace CQL.NormalLearning
open Probability

universe a i w
variable {A : Type a} {S : Type i} {Ω : Type w}
  [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
  [MeasurableSpace A] [MeasurableSpace S] [MeasurableSpace Ω]
  {D : ObjectiveModel A S} {X : Draws Ω A S} {R : RewardLaws A}
  {P : Measure Ω} [IsProbabilityMeasure P] {M₂ : ℝ} {β : Sensitivity}
  {κ : Prior S} {v₀ : Valuation S} (v : Noise S)

def movingMean (v : Noise S) (X : Draws Ω A S) (κ : Prior S) (v₀ : Valuation S)
    (x : Ω) (k : ℕ) :=
  estimate v κ v₀ (fun j => X.choice j x) (fun j => reward X j x) k

def movingVariance (v : Noise S) (X : Draws Ω A S) (κ : Prior S) (v₀ : Valuation S)
    (x : Ω) (k : ℕ) :=
  uncertainty v κ v₀ (fun j => X.choice j x) (fun j => reward X j x) k

omit [Fintype A] [MeasurableSpace A] [MeasurableSpace S] [MeasurableSpace Ω] in
theorem means (x : Ω) (k : ℕ) :
    movingMean v X κ v₀ x k = pathValue X κ v₀ k x :=
  estimate_eq _ _ _ _ _ k

/-- The probability here is the posterior mass, evaluated on one observed prefix. -/
def Concentrates (D : ObjectiveModel A S) (v : Noise S) (X : Draws Ω A S)
    (κ : Prior S) (v₀ : Valuation S) (x : Ω) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun k =>
    posterior v κ v₀ (fun j => X.choice j x) (fun j => reward X j x) k
      {u | ∃ s : D.ActiveClass, ε ≤ |u s.val - movingMean v X κ v₀ x k s.val|})
      atTop (𝓝 0)

/-- The probability-one event is under the objective law. It works for
all choices of the subjective observation variances and all radii. -/
theorem learning_certainty (h : ObjectiveSampling D R X P β κ v₀) (hm : RewardMoments D R M₂) :
    ∀ᵐ x ∂P, ∀ v : Noise S,
      (∀ s : D.ActiveClass, Tendsto (fun k => movingVariance v X κ v₀ x k s.val)
        atTop (𝓝 0)) ∧ Concentrates D v X κ v₀ x := by
  filter_upwards [h.activeBoundednessAndSampling hm] with x hx v
  have hv (s : D.ActiveClass) :
      Tendsto (fun k => movingVariance v X κ v₀ x k s.val) atTop (𝓝 0) :=
    vanishing v κ v₀ _ _ s.val (hx.2.2.2.1 s)
  exact ⟨hv,fun _ hε => concentration v κ v₀ _ _ (fun s : D.ActiveClass => s.val) hv hε⟩

theorem active_variance (h : ObjectiveSampling D R X P β κ v₀) (hm : RewardMoments D R M₂) :
    ∀ᵐ x ∂P, ∀ s : D.ActiveClass,
      Tendsto (fun k => movingVariance v X κ v₀ x k s.val) atTop (𝓝 0) := by
  filter_upwards [learning_certainty h hm] with x hx
  exact (hx v).1

theorem all_variances (h : ObjectiveSampling D R X P β κ v₀)
    (hm : RewardMoments D R M₂) (hr : ∀ s : S, s ∈ D.activeLabels) :
    ∀ᵐ x ∂P, ∀ s, Tendsto (fun k => movingVariance v X κ v₀ x k s) atTop (𝓝 0) := by
  filter_upwards [active_variance v h hm] with x hx s
  exact hx ⟨s,hr s⟩

end CQL.NormalLearning
