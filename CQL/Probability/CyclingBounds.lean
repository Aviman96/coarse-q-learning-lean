module

public import CQL.Probability.TwoMenuConvergence
public import CQL.Probability.SmallSupportConvergence
public import CQL.Dynamics.FourAlternatives

/-!
# Three necessary size bounds

December 24, lines 1046 and 4102–4109. Count retained classes,
physical alternatives appearing with positive availability and
distinct supported class menus separately. Only necessity is proved
here. Attainment of the bounds by a cycle requires a separate example.
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace CQL

variable {A S : Type*} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]

namespace ObjectiveModel

variable (D : ObjectiveModel A S)

/-- The union of the positive-mass physical menus. This includes an
available arm even when its implementation weight is always zero. -/
def availableAlternatives : Finset A := by
  classical
  exact Finset.univ.filter fun a => ∃ ψ, 0 < D.mass ψ ∧ a ∈ ψ.val

omit [Fintype S] in
theorem mem_availableAlternatives (a : A) :
    a ∈ D.availableAlternatives ↔ ∃ ψ, 0 < D.mass ψ ∧ a ∈ ψ.val := by
  classical
  simp only [availableAlternatives, Finset.mem_filter, Finset.mem_univ, true_and]

omit [Fintype S] in
theorem subset_availableAlternatives (ψ) (hψ : 0 < D.mass ψ) :
    ψ.val ⊆ D.availableAlternatives :=
  fun a ha => (D.mem_availableAlternatives a).mpr ⟨ψ,hψ,ha⟩

theorem size_bounds_of_not_pointConvergent {β : Sensitivity}
    (h : ¬PointConvergent D.reducedTree β) :
    3 ≤ Fintype.card D.ActiveClass ∧ 5 ≤ D.availableAlternatives.card ∧
      3 ≤ D.reducedTree.support.menus.card := by
  refine ⟨?_,?_,?_⟩
  · by_contra! hsmall
    exact h (twoClass_pointConvergent D.reducedTree β (by omega))
  · by_contra! hsmall
    exact h (D.pointConvergent_of_four_supported D.availableAlternatives
      (by omega) D.subset_availableAlternatives β)
  · by_contra! hsmall
    exact h (twoMenus_pointConvergent D.reducedTree β (by omega))

end ObjectiveModel

namespace Probability

variable {Ω : Type*} [MeasurableSpace A] [MeasurableSpace S] [MeasurableSpace Ω]
  {D : ObjectiveModel A S} {R : RewardLaws A} {X : Draws Ω A S} {P : Measure Ω}
  [IsProbabilityMeasure P] {β : Sensitivity} {κ : Prior S} {v₀ : Valuation S} {M₂ : ℝ}

/-- Positive probability of any failure of convergence to a joint
equilibrium forces all three size bounds on this same physical model. -/
theorem ObjectiveSampling.size_bounds_of_nonconvergence
    (h : ObjectiveSampling D R X P β κ v₀) (hm : RewardMoments D R M₂)
    (hn : 0 < P {x | ¬ ∃ p, IsSVE D.reducedTree β p ∧
      Tendsto (jointObservationState D X κ v₀ x) atTop (𝓝 (p,propensity D.reducedTree β p))}) :
    3 ≤ Fintype.card D.ActiveClass ∧ 5 ≤ D.availableAlternatives.card ∧
      3 ≤ D.reducedTree.support.menus.card := by
  refine ⟨?_,?_,?_⟩
  · by_contra! hsmall
    exact hn.ne' (ae_iff.mp (h.joint_converges_of_twoClasses hm (by omega)))
  · by_contra! hsmall
    exact hn.ne' (ae_iff.mp (h.joint_converges_of_four_supported hm
      D.availableAlternatives (by omega) D.subset_availableAlternatives))
  · by_contra! hsmall
    exact hn.ne' (ae_iff.mp (h.joint_converges_of_twoMenus hm (by omega)))

end Probability
end CQL
