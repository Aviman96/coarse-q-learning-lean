module

public import CQL.ExpandingVariation.Comparison
public import CQL.ExpandingVariation.Center

/-! # The covariance inequality on the full real expanding space -/

@[expose] public section
noncomputable section
namespace CQL.ExpandingVariation
open Probability Avoidance GenericSelection MeasureTheory
open scoped ENNReal

variable {A S : Type*} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
    {D : ObjectiveModel A S} {R : RewardLaws A} {M₂ : ℝ} {β : Sensitivity}

/-- First sample the supported pair, then its actual reward mixture.
This is the law at a fixed valuation, even at a point of zero hitting probability. -/
theorem frozen_law [MeasurableSpace S] [MeasurableSingletonClass S]
    (D : ObjectiveModel A S) (R : RewardLaws A) (β : Sensitivity)
    (v : Valuation D.ActiveClass) :
    (∃ V, D.restrictValuation V = v) ∧
    ∀ V, D.restrictValuation V = v → ∀ j : Incidence D.reducedTree.support,
      ((reducedStep D R β V).restrict
        (incidenceCell (D.originalMenu j.1.val) j.2.val.val)).map (fun y => y.2.2) =
          ENNReal.ofReal (weights D.reducedTree β v j) • law D R j := by
  refine ⟨D.restrictValuation_surjective v,?_⟩
  intro V hV j
  rw [reducedStep_incidence_map,mass D,original_logit β V j.2.property,hV]
  rfl

variable {v : Valuation D.ActiveClass}

/-- Quadratic form of the full centered observation under the frozen kernel. -/
def fullVariation (D : ObjectiveModel A S) (R : RewardLaws A)
    (β : Sensitivity) (v : Valuation D.ActiveClass)
    (f : plus (derivative D.reducedTree β v) →ₗ[ℝ] ℝ) : ℝ :=
  ∑ j : Incidence D.reducedTree.support, weights D.reducedTree β v j *
    ∫ r, (f (project (derivative D.reducedTree β v)
      (outcome j.2.val r - stationary D.reducedTree β v)))^2 ∂law D R j

theorem frozen_center (hm : RewardMoments D R M₂) (hv : IsSVE D.reducedTree β v)
    (L : Pair D.ActiveClass →ₗ[ℝ] ℝ) :
    (∑ j : Incidence D.reducedTree.support, weights D.reducedTree β v j *
      ∫ r, L (outcome j.2.val r - stationary D.reducedTree β v) ∂law D R j) = 0 := by
  refine Eq.trans ?_ (centered hv L)
  exact Finset.sum_congr rfl fun j _ => congrArg (weights D.reducedTree β v j * ·)
    (conditional_moments hm j L _).2.1

theorem comparison (hm : RewardMoments D R M₂)
    (f : plus (derivative D.reducedTree β v) →ₗ[ℝ] ℝ) :
    meanVariation D.reducedTree β v f ≤ fullVariation D R β v f := by
  let L := f.comp (project (derivative D.reducedTree β v))
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
    (conditional_moments hm j L (stationary D.reducedTree β v)).2.2 (weight_pos j).le

theorem covariance (hm : RewardMoments D R M₂) (hv : IsSVE D.reducedTree β v)
    (he : expanding D.reducedTree β v) :
    let T := D.reducedTree
    let J := derivative T β v
    plus J ≠ ⊥ ∧ plus J ≤ differences T ∧ differences T ≤ LinearMap.ker (total D.ActiveClass) ∧
      Submodule.span ℝ (project J '' gaps T) = ⊤ ∧
      ∀ f : plus J →ₗ[ℝ] ℝ, f ≠ 0 →
        0 < meanVariation T β v f ∧ meanVariation T β v f ≤ fullVariation D R β v f :=
  ⟨nontrivial_expansion hv he,inside ..,tangent _,projected_span ..,
    fun f hf => ⟨definite f hf,comparison hm f⟩⟩

end CQL.ExpandingVariation
