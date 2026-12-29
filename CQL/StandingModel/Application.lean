module

public import CQL.StandingModel.Choice
public import CQL.StandingModel.Duplicate
public import CQL.StandingModel.Standing
public import CQL.StandingModel.Reduction
public import CQL.Welfare.OnlineBounds

/-! # The standing reduction and the separate online policy class -/

@[expose] public section
noncomputable section
namespace CQL.StandingModel

open Set Filter
open scoped Topology
open MeasureTheory OnlineWelfare

theorem reduction {A S : Type*} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
    (D : ObjectiveModel A S) (β : Sensitivity) (v : Valuation S) :
    let T := D.reducedTree
    let u := D.restrictValuation v
    T.support.menus.Nonempty ∧ (∀ m, 0 < T.parameters.mass m) ∧
    (∑ m, T.parameters.mass m) = 1 ∧ (∀ s, 0 < availability T s) ∧
    propensity T β u = D.restrictValuation (D.physicalPropensity β v) ∧
    rewardMass T β u = D.restrictValuation (D.physicalRewardMass β v) ∧
    assessment T β u = D.restrictValuation (D.physicalAssessment β v) :=
  ⟨D.reducedSupport.support_ne,D.reducedTree.parameters.mass_pos,
    D.reducedTree.parameters.sum_mass,availability_pos _,D.propensity_reduce β v,
    D.rewardMass_reduce β v,D.assessment_reduce β v⟩

theorem figure_one :
    let D := Figure.model
    (∀ s : Figure.Region, s ∈ D.activeLabels) ∧
    (∀ w, (∃ m : Menu D.reducedSupport, D.originalMenu m.val = w) ↔
      w = Figure.mixed ∨ w = Figure.onlyC) ∧
    Probability.rawMenuMass D Figure.mixed = 4/10 ∧
    Probability.rawMenuMass D Figure.onlyC = 6/10 ∧
    Probability.rawMean D Figure.mixed 0 = 5/2 ∧
    Probability.rawMean D Figure.mixed 1 = 1/2 ∧
    Probability.rawMean D Figure.onlyC 1 = 1 := by
  have hn : Figure.mixed ≠ Figure.onlyC := by decide
  exact ⟨Figure.all_active,Figure.supported,by rw [Figure.masses,ite_eq_left rfl],
    by rw [Figure.masses,ite_eq_right hn,ite_eq_left rfl],Figure.means⟩

/-- Only the separate welfare bound below allows an adapted sensitivity.
The calibration and deterministic-family hypotheses belong to that result. -/
theorem welfare_exception {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (F : ConflictingMenus.Family) (X : Process F.tree P)
    (hdet : X.DeterministicRewards) (hcal : X.CalibratesHomogeneous)
    (b : ℕ → Ω → Sensitivity) (hb : ∀ k, Measurable[X.H k] (b k))
    (h : ∀ᵐ x ∂P, ∀ k, X.profile k x = logitProfile F.tree.support (b k x) (X.score k x)) :
    X.Bounds F.ceiling :=
  family_bounds_of_calibratesHomogeneous F X hdet hcal (Or.inr ⟨b,hb,h⟩)

end CQL.StandingModel
