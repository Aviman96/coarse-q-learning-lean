module

public import CQL.StochasticCycle.Limits

/-!
# Almost sure selection at fixed physical primitives

The full-measure event joins the compact observation path, joint
chain theorem and nonconvergence of observables, all for the very
same prior, finite initial valuations, draws and law.
-/

@[expose] public section
noncomputable section
namespace CQL.Cycling.Robust
open Set Filter MeasureTheory Probability
open scoped Topology
universe a i w
variable {θ : Θ} {β : Sensitivity} {V : Valuation Classes}
  {S : Type i} [Fintype S] [DecidableEq S] {U : ReducedTree S}
  {e : S ≃ Classes} {y : ℕ → Valuation S × Valuation S}

def PhysicalSelection (θ : Θ) (β : Sensitivity) : Prop :=
  ∀ {A : Type a} {I : Type i} [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
    [MeasurableSpace A] [MeasurableSpace I] {Ω : Type w} [MeasurableSpace Ω]
    {D : ObjectiveModel A I} {e : D.ActiveClass ≃ Classes} {R : RewardLaws A}
    {X : Draws Ω A I} {P : Measure Ω} [IsProbabilityMeasure P]
    {κ : Prior I} {v₀ : Valuation I} {M₂ : ℝ},
    TableRelabel D.reducedTree θ.tree e →
    ObjectiveSampling D R X P β κ v₀ → RewardMoments D R M₂ →
    ∀ᵐ x ∂P, GridSelection θ D.reducedTree e β (jointObservationState D X κ v₀ x)

theorem physical_selection (h : SourceData θ β V) (hv : PhysicalVariation.{a,i,w} θ β) :
    PhysicalSelection.{a,i,w} θ β := by
  intro A I _ _ _ _ _ _ Ω _ D e R X P _ κ v₀ M₂ rel hs hm
  filter_upwards [hs.jointLimitSet hm, hs.compact_joint_path hm, hv rel hs hm]
    with x hchain hk hvar
  obtain ⟨hn,hc,_,hd,hi,htr⟩ := hchain
  obtain ⟨K,hK,_,_,hy⟩ := hk
  exact grid_selection h rel hK hy ⟨hn,hc,hd,hi,htr⟩ hvar

variable {A : Type a} {I : Type i} [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
    [MeasurableSpace A] [MeasurableSpace I] {Ω : Type w} [MeasurableSpace Ω]
    {D : ObjectiveModel A I} {e' : D.ActiveClass ≃ Classes} {R : RewardLaws A}
    {X : Draws Ω A I} {P : Measure Ω} [IsProbabilityMeasure P]
    {κ : Prior I} {v₀ : Valuation I} {M₂ : ℝ}

theorem PhysicalSelection.joint (h : PhysicalSelection.{a,i,w} θ β)
    (rel : TableRelabel D.reducedTree θ.tree e')
    (hs : ObjectiveSampling D R X P β κ v₀) (hm : RewardMoments D R M₂) :
    ∀ᵐ x ∂P, let z := jointObservationState D X κ v₀ x
      (∃ γ : ℝ → Valuation D.ActiveClass × Valuation D.ActiveClass, ∃ T > (0:ℝ),
        IsJointTrajectoryOn D.reducedTree β γ univ ∧ Function.Periodic γ T ∧
        (∃ t s, γ t ≠ γ s) ∧ subsequentialLimits z = range γ) ∧
      (¬ ∃ v, Tendsto (fun n => (z n).1) atTop (𝓝 v)) ∧
      (¬ ∃ q, Tendsto (fun n => logitProfile D.reducedTree.support β (z n).1) atTop (𝓝 q)) ∧
      (¬ ∃ p, Tendsto (fun n => propensity D.reducedTree β (z n).1) atTop (𝓝 p)) := by
  filter_upwards [h rel hs hm] with x hx
  obtain ⟨γ,T,hT,hd,hper,hn,he,_⟩ := hx.active
  exact ⟨⟨γ,T,hT,hd,hper,hn,he⟩,hx.variation⟩

end CQL.Cycling.Robust
