module

public import CQL.MinimumSizes.Limits
public import CQL.MinimumSizes.Lower
public import CQL.Dynamics.ConstantCompetitivePayoffs
public import CQL.StochasticCycle.Projection

/-! # Lower bounds for harmonic learning and for both flows -/

@[expose] public section
noncomputable section
namespace CQL.MinimumSizes

open Set Filter MeasureTheory Probability
open scoped Topology

variable {A S Ω : Type*} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
  [MeasurableSpace A] [MeasurableSpace S] [MeasurableSpace Ω]
  {D : ObjectiveModel A S} {R : RewardLaws A} {X : Draws Ω A S} {P : Measure Ω}
  [IsProbabilityMeasure P] {β : Sensitivity} {κ : Prior S} {v₀ : Valuation S} {M₂ : ℝ}

open Cycling.Robust

omit [MeasurableSpace S] in
theorem two_classes {T : ReducedTree S} (hs : Fintype.card S ≤ 2) :
    (∀ m : Menu T.support, 2 ≤ m.val.card → m.val = Finset.univ) ∧
    ConstantCompetitivePayoffs T ∧ PointConvergent T β :=
  ⟨fun m hm => Finset.eq_of_subset_of_card_le (Finset.subset_univ m.val)
    (Finset.card_univ.trans_le (hs.trans hm)),
    .of_twoClasses T hs,twoClass_pointConvergent _ _ hs⟩

omit [MeasurableSpace A] [MeasurableSpace S] in
theorem lower_deterministic (h : ¬ PointConvergent D.reducedTree β) :
    3 ≤ Fintype.card D.ActiveClass ∧ 5 ≤ D.availableAlternatives.card ∧
    3 ≤ D.reducedTree.support.menus.card :=
  D.size_bounds_of_not_pointConvergent h

theorem convergence_below (h : ObjectiveSampling D R X P β κ v₀) (hm : RewardMoments D R M₂)
    (hs : Fintype.card D.ActiveClass ≤ 2 ∨ D.availableAlternatives.card ≤ 4 ∨
      D.reducedTree.support.menus.card ≤ 2) :
    ∀ᵐ x ∂P, ∃ p, IsSVE D.reducedTree β p ∧
      Tendsto (jointObservationState D X κ v₀ x) atTop (𝓝 (p,propensity D.reducedTree β p)) := by
  rcases hs with hs | hs | hs
  · exact h.joint_converges_of_twoClasses hm hs
  · by_cases hc : Fintype.card D.ActiveClass ≤ 2
    · exact h.joint_converges_of_twoClasses hm hc
    obtain ⟨j,hj⟩ := constant_other D hs (lt_of_not_ge hc)
    refine h.joint_converges_of_oneClass hm ⟨j,fun i hi => ?_⟩
    obtain ⟨c,hc⟩ := hj i hi
    exact ⟨c,hc β⟩
  · exact h.joint_converges_of_twoMenus hm hs

omit [MeasurableSpace S] in
theorem cycle_not_point {T : ReducedTree S} {y : ℕ → Valuation S × Valuation S}
    (h : GridCycle T β y) {p : Valuation S × Valuation S} : ¬ Tendsto y atTop (𝓝 p) := by
  rintro ht
  obtain ⟨γ,_,_,_,_,⟨t,s,hn⟩,he,_⟩ := h
  have ha (r : ℝ) : γ r = p := by
    obtain ⟨j,hj,hj'⟩ := (show γ r ∈ subsequentialLimits y by rw [he]; exact mem_range_self r)
    exact tendsto_nhds_unique hj' (ht.comp hj.tendsto_atTop)
  exact hn ((ha t).trans (ha s).symm)

theorem lower_harmonic (h : ObjectiveSampling D R X P β κ v₀) (hm : RewardMoments D R M₂)
    (hc : 0 < P {x | GridCycle D.reducedTree β (jointObservationState D X κ v₀ x)}) :
    3 ≤ Fintype.card D.ActiveClass ∧ 5 ≤ D.availableAlternatives.card ∧
    3 ≤ D.reducedTree.support.menus.card := by
  apply h.size_bounds_of_nonconvergence hm
  refine hc.trans_le (measure_mono ?_)
  rintro x hx ⟨p,_,ht⟩
  exact cycle_not_point hx ht

end CQL.MinimumSizes
