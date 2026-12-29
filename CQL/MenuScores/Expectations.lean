module

public import CQL.MenuScores.Direct
public import CQL.MenuScores.Observed

/-! # Current welfare is the first moment of the actual observation kernel -/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped ENNReal
namespace CQL.MenuScores
open Probability

variable {S A I : Type*} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
  [Fintype I] [DecidableEq I] [MeasurableSpace I]
  {T : ReducedTree S} {B : Menu T.support → PhysicalMenu I} {f : Valuation I}
  {R : RewardLaws I} {M₂ : ℝ}

theorem mean_forecast (h : RewardMoments (experiment T B f) R M₂) (β : Sensitivity)
    (v : Valuation I) :
    (∫ y, y.2.2 ∂scoreStep T B R β v) = forecast T B f β v := by
  let g (y : Observation I) := y.2.2
  have hg : Measurable g := measurable_snd.snd
  let tag (w : Menu T.support) (i : I) (r : ℝ) := ((B w).val,i,r)
  have ht (w : Menu T.support) (i : I) : Measurable (tag w i) := by unfold tag; fun_prop
  have hi (w : Menu T.support) (i : I) : Integrable g ((R.law i).map (tag w i)) := by
    rw [integrable_map_measure hg.aestronglyMeasurable (ht w i).aemeasurable]
    exact h.integrable _ _ i
  have hr (w : Menu T.support) : Integrable g
      (∑ i ∈ (B w).val, ENNReal.ofReal (logit β v (B w).val i) • (R.law i).map (tag w i)) :=
    integrable_finsetSum_measure.mpr fun i _ => (hi w i).smul_measure ENNReal.ofReal_ne_top
  unfold scoreStep forecast
  rw [integral_finsetSum_measure (fun w _ => (hr w).smul_measure ENNReal.ofReal_ne_top)]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (T.parameters.mass_pos w).le,smul_eq_mul,
    integral_finsetSum_measure (integrable_finsetSum_measure.mp (hr w))]
  refine congrArg (T.parameters.mass w * ·) (Finset.sum_congr rfl fun i _ => ?_)
  rw [integral_smul_measure, ENNReal.toReal_ofReal (logit_nonneg _ _ _ _),smul_eq_mul,
    integral_map (ht w i).aemeasurable hg.aestronglyMeasurable]
  exact congrArg (logit β v (B w).val i * ·) (h.mean i)

variable {D : ObjectiveModel A S} {L : RewardLaws A}

theorem mean_cellPeriod [MeasurableSpace (Incidence D.reducedTree.support)]
    (h : RewardMoments D L M₂) (β : Sensitivity) (v : Valuation (Incidence D.reducedTree.support)) :
    (∫ y, y.2.2 ∂cellPeriod D L β v) =
      forecast D.reducedTree cell D.reducedTree.parameters.payoff β v := by
  rw [cellPeriod_eq]
  exact mean_forecast (separate_moments D L h) β v

theorem mean_rankingPeriod [MeasurableSpace (ClassRanking D.ActiveClass)]
    (h : RewardMoments D L M₂) (β : Sensitivity) (v : Valuation (ClassRanking D.ActiveClass)) :
    (∫ y, y.2.2 ∂rankingPeriod D L β v) =
      forecast D.reducedTree (allPlans D.reducedTree) (rankingWelfare D.reducedTree) β v := by
  rw [rankingPeriod_eq]
  exact mean_forecast (plan_moments _ _ (separate_moments D L h)) β v

end CQL.MenuScores
