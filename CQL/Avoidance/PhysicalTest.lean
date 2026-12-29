module

public import CQL.Avoidance.CalibrationCell
public import CQL.Avoidance.PairScore

/-!
# Excitation on the physical filtration

The active set uses sufficient coordinates. The conditional forecast
uses the actual physical class menu, selected arm and selected reward.
-/

@[expose] public section
noncomputable section
namespace CQL.Avoidance
open Set Filter Isolation MeasureTheory ProbabilityTheory Probability Metric
open scoped Topology RealInnerProductSpace
variable {A S Ω : Type*} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
    [MeasurableSpace A] [MeasurableSpace S] [mΩ : MeasurableSpace Ω]
    {D : ObjectiveModel A S} {R : RewardLaws A} {X : Draws Ω A S} {P : Measure Ω}
    [IsProbabilityMeasure P] {β : Sensitivity} {κ : Prior S} {v₀ : Valuation S} {M₂ : ℝ}

omit [MeasurableSpace A] [MeasurableSpace S] mΩ in
theorem physical_ratio (D : ObjectiveModel A S) (X : Draws Ω A S) (κ : Prior S)
    (v₀ : Valuation S) (n : ℕ) (x : Ω) :
    let w := physicalState D X κ v₀ n x
    w.2/w.1 = retainedValue D X κ v₀ n x := by
  let := D.reducedSupport.nonempty_class
  have hp : retainedFrequency D κ X n x ∈ positiveFrequencyDomain D.ActiveClass :=
    mem_positiveFrequencyDomain.mpr fun s => div_pos
      (prior_add_visitsBefore_pos κ (fun j => X.choice j x) n s.val)
      (priorMass_add_time_pos (retainedPrior D κ) n)
  exact congrArg Prod.fst (sufficientToJoint_jointToSufficient
    (z := jointObservationState D X κ v₀ x n) hp)

theorem physical_test (h : ObjectiveSampling D R X P β κ v₀) (hm : RewardMoments D R M₂)
    (L : Obs (Pair D.ActiveClass)) {p : Pair D.ActiveClass} {r b : ℝ}
    {m : Menu D.reducedTree.support} {i : D.ActiveClass} (hi : i ∈ m.val)
    (hs : ∀ w : Pair D.ActiveClass, dist w p < r →
      b ≤ score D.reducedTree β L i m (w.2/w.1)) :
    let Z := fun n => L ∘ noise D X β κ v₀ n
    Test P h.filtration Z (boundedTest P h.filtration Z)
      (active (physicalState D X κ v₀) p r) (‖L‖^2 * (1+M₂)) 2 b := by
  have hz := observed_innovations h hm L
  refine ⟨hz,hz.bounded,?_,projected_moment h hm L,boundedTest_norm _ _ _,?_⟩
  · intro n
    exact (state_known h n) (show MeasurableSet (ball p r) from measurableSet_ball)
  · intro n E hE he
    apply hz.score_lower hE
    filter_upwards [conditional_score h hm L hi n] with x hx
    intro hxE
    have hu := hs _ (he hxE)
    rw [physical_ratio] at hu
    exact hu.trans hx

end CQL.Avoidance
