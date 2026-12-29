module

public import CQL.MenuScores.Efficiency

/-! # Evaluate a complete ranking on the original menu distribution -/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped ENNReal
namespace CQL.MenuScores
open Probability

variable {S : Type*} [Fintype S] [DecidableEq S] (T : ReducedTree S)

def chosen (a : ClassRanking S) (w : Menu T.support) : Incidence T.support :=
  ⟨w,rankingSelector T.support a w⟩

def allPlans (_ : Menu T.support) : PhysicalMenu (ClassRanking S) :=
  ⟨Finset.univ,⟨Fintype.equivFin S,Finset.mem_univ _⟩⟩

def direct := experiment T (allPlans T) (rankingWelfare T)

variable (R : RewardLaws (Incidence T.support))

def planRewards : RewardLaws (ClassRanking S) where
  law a := ∑ w, ENNReal.ofReal (T.parameters.mass w) • R.law (chosen T a w)
  probability a := by
    let : ∀ i, IsProbabilityMeasure (R.law i) := R.probability
    constructor
    simp only [sum_apply,smul_apply,smul_eq_mul,measure_univ,mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun w _ => (T.parameters.mass_pos w).le),
      T.parameters.sum_mass,ENNReal.ofReal_one]

theorem plan_integrable {g : ℝ → ℝ} (h : ∀ i, Integrable g (R.law i)) (a : ClassRanking S) :
    Integrable g ((planRewards T R).law a) :=
  integrable_finsetSum_measure.mpr fun w _ =>
    (h (chosen T a w)).smul_measure ENNReal.ofReal_ne_top

theorem plan_integral {g : ℝ → ℝ} (h : ∀ i, Integrable g (R.law i)) (a : ClassRanking S) :
    (∫ y, g y ∂(planRewards T R).law a) =
      ∑ w, T.parameters.mass w * ∫ y, g y ∂R.law (chosen T a w) := by
  change (∫ y, g y ∂(∑ w, ENNReal.ofReal (T.parameters.mass w) • R.law (chosen T a w))) = _
  rw [integral_finsetSum_measure (fun w _ =>
    (h (chosen T a w)).smul_measure ENNReal.ofReal_ne_top)]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [integral_smul_measure,ENNReal.toReal_ofReal (T.parameters.mass_pos w).le,smul_eq_mul]

theorem plan_moments {M₂ : ℝ} (h : RewardMoments (separate T) R M₂) :
    RewardMoments (direct T) (planRewards T R) M₂ := by
  refine ⟨plan_integrable T R h.squareIntegrable,?_,?_⟩
  · intro a
    rw [plan_integral T R h.squareIntegrable]
    calc
      _ ≤ ∑ w : Menu T.support, T.parameters.mass w * M₂ :=
        Finset.sum_le_sum fun w _ =>
          mul_le_mul_of_nonneg_left (h.secondMoment _) (T.parameters.mass_pos w).le
      _ = M₂ := by rw [← Finset.sum_mul,T.parameters.sum_mass,one_mul]
  · intro a
    rw [plan_integral T R (h.integrable (separate T) R)]
    change _ = rankingWelfare T a
    refine Finset.sum_congr rfl fun w _ => congrArg (T.parameters.mass w * ·) ?_
    exact (h.mean _).trans (same_mean T w _)

end CQL.MenuScores
