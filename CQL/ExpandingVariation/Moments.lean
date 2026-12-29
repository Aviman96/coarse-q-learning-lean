module

public import CQL.ExpandingVariation.Span
import Mathlib.Tactic.Linarith

/-! # Exact calendar recursion and an envelope for the innovation -/

@[expose] public section
noncomputable section
namespace CQL.ExpandingVariation
open Avoidance Probability MeasureTheory

variable {I : Type*} [Fintype I] [DecidableEq I]

def cap (T : ReducedTree I) : ℝ :=
  ∑ i, ∑ w ∈ menusFor T.support i, T.parameters.mass w * ‖outcome i (payoff0 T w.val i)‖

theorem bounded (T : ReducedTree I) (β : Sensitivity) (v : Valuation I) :
    ‖prediction T β v‖ ≤ cap T := by
  rw [prediction_eq]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ => ?_))
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg
    (mul_nonneg (T.parameters.mass_pos w).le (logit_nonneg ..))]
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (T.parameters.mass_pos w).le (logit_le_one ..)) (norm_nonneg _)

theorem draw_bound (i : I) (r : ℝ) : ‖outcome i r‖ ≤ 1 + |r| := by
  have hp : (0:ℝ) ≤ 1 + |r| := by positivity
  rw [outcome,Prod.norm_def]
  apply max_le <;> refine (pi_norm_le_iff_of_nonneg hp).mpr fun j => ?_
  · by_cases h : j = i
    · simp [h]
    · simpa [Pi.single_apply,h] using hp
  · by_cases h : j = i
    · simp [h]
    · simpa [Pi.single_apply,h] using hp

variable {A S Ω : Type*} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
    [MeasurableSpace A] [MeasurableSpace S] [mΩ : MeasurableSpace Ω]
    {D : ObjectiveModel A S} {R : RewardLaws A} {X : Draws Ω A S} {P : Measure Ω}
    [IsProbabilityMeasure P] {β : Sensitivity} {κ : Prior S} {v₀ : Valuation S} {M₂ : ℝ}

omit [MeasurableSpace A] [MeasurableSpace S] mΩ in
theorem recursion (D : ObjectiveModel A S) (X : Draws Ω A S) (β : Sensitivity)
    (κ : Prior S) (v₀ : Valuation S) (x : Ω) (n : ℕ) :
    let w := fun k => physicalState D X κ v₀ k x
    w (n+1) = w n + commonGain (retainedPrior D κ) n •
      (prediction D.reducedTree β ((w n).2/(w n).1) - w n + noise D X β κ v₀ n x) := by
  intro w
  rw [add_comm (w n),← sub_eq_iff_eq_add]
  exact calendarDecomposition D X β κ v₀ x n

theorem envelope (h : ObjectiveSampling D R X P β κ v₀) (hm : RewardMoments D R M₂) :
    ∀ᵐ x ∂P, ∀ n : ℕ, ‖noise D X β κ v₀ n x‖ ≤ 1 + cap D.reducedTree + |reward X n x| := by
  filter_upwards [h.activeBoundednessAndSampling hm] with x hx n
  let i : D.ActiveClass := ⟨X.choice n x,hx.1 n⟩
  rw [choice_eq i n rfl]
  exact (norm_sub_le _ _).trans ((add_le_add (draw_bound _ _) (bounded _ _ _)).trans
    (le_of_eq (add_right_comm ..)))

end CQL.ExpandingVariation
