module

public import CQL.Avoidance.ObservationLimit
public import CQL.Direct.AllFibers

/-!
# Avoidance simultaneously at a fixed sensitivity

Finiteness applies also to exceptional sensitivities. The event of
convergence to an arbitrary unstable equilibrium is null even when
the other eigenvalues include roots on the imaginary axis.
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

def expanding {I : Type*} [Fintype I] [DecidableEq I] (T : ReducedTree I)
    (β : Sensitivity) (v : Valuation I) : Prop :=
  ∃ z ∈ (normalizedJacobian T β v).charpoly.aroots ℂ, 0 < z.re

variable (h : ObjectiveSampling D R X P β κ v₀) (hm : RewardMoments D R M₂)

include h hm
theorem avoids_all :
    ∀ᵐ x ∂P, ∀ v : Valuation D.ActiveClass,
      Tendsto (fun n => retainedValue D X κ v₀ n x) atTop (𝓝 v) →
      IsSVE D.reducedTree β v ∧ ¬ expanding D.reducedTree β v := by
  let V := sveSet D.reducedTree β
  let : Finite V := (Direct.finite_all_fibers D.reducedTree β).to_subtype
  have ha : ∀ᵐ x ∂P, ∀ v : V, expanding D.reducedTree β v.val →
      ¬ Tendsto (fun n => retainedValue D X κ v₀ n x) atTop (𝓝 v.val) := by
    refine ae_all_iff.mpr fun v => ?_
    by_cases he : expanding D.reducedTree β v.val
    · obtain ⟨z,hz,hr⟩ := he
      filter_upwards [avoid_fixed h hm v.property hz hr] with x hx
      exact fun _ => hx
    · exact Eventually.of_forall fun _ h' => (he h').elim
  filter_upwards [h.pathCalibration hm,ha] with x hx hn
  intro v hv
  have hs := (hx.2 v hv).1
  exact ⟨hs,fun he => hn ⟨v,hs⟩ he hv⟩

theorem unstable_null :
    P {x | ∃ v, IsSVE D.reducedTree β v ∧ expanding D.reducedTree β v ∧
      Tendsto (fun n => retainedValue D X κ v₀ n x) atTop (𝓝 v)} = 0 := by
  refine measure_eq_zero_iff_ae_notMem.mpr ?_
  filter_upwards [avoids_all h hm] with x hx
  rintro ⟨v,_,he,hv⟩
  exact (hx v hv).2 he

theorem no_limit_of_all_expanding (he : ∀ v, IsSVE D.reducedTree β v →
    expanding D.reducedTree β v) :
    ∀ᵐ x ∂P, ¬ ∃ v, Tendsto (fun n => retainedValue D X κ v₀ n x) atTop (𝓝 v) := by
  filter_upwards [avoids_all h hm] with x hx
  rintro ⟨v,hv⟩
  exact (hx v hv).2 (he v (hx v hv).1)

end CQL.Avoidance
