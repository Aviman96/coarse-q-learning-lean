module

public import CQL.Probability.IPWCalendar
public import CQL.Core.Dynamics
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The predictable valuation increment, (A.14)

An identity for the full, unlocalized process at each finite date.
Integrability at a fixed time is proved before computing the conditional
expectation. Bounds used here may depend on the date.
-/

@[expose] public section
noncomputable section
namespace CQL.Probability.IPW.Sampling
open MeasureTheory ProbabilityTheory Filter

variable {A S Ω : Type*} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
variable [MeasurableSpace A] [MeasurableSpace S] [mΩ : MeasurableSpace Ω]
variable {D : ObjectiveModel A S} {X : Draws Ω A S} {R : RewardLaws A}
variable {ℓ v₀ : Valuation S} {P : Measure Ω} [IsProbabilityMeasure P] {M₂ : ℝ} {β : Sensitivity}
variable (h : Sampling D R X P β ℓ v₀) (hm : RewardMoments D R M₂)

include h

omit [IsProbabilityMeasure P] in
private theorem factor (k : ℕ) (s : S) {f : Ω → ℝ} (hf : Integrable f P) :
    Integrable (fun x => weight X ℓ k x s * f x) P := by
  let := h.classDiscrete
  have hw := (weight_measurable D X ℓ k s).mono (h.filtration.le k) le_rfl
  refine hf.bdd_mul hw.aestronglyMeasurable (c := scale k) (.of_forall fun x => ?_)
  obtain ⟨hp, hb⟩ := weight_bounds X ℓ k x s
  exact (Real.norm_eq_abs _).trans_le ((abs_of_pos hp).trans_le hb)

omit [IsProbabilityMeasure P] in
private theorem indicator (k : ℕ) (s : S) {f : Ω → ℝ} (hf : Integrable f P) :
    Integrable (fun x => choiceIndicator X k s x * f x) P := by
  let := h.classDiscrete
  have hi : Measurable (choiceIndicator X k s) :=
    Measurable.ite ((h.classMeasurable k) (measurableSet_singleton s)) measurable_const measurable_const
  exact hf.bdd_mul hi.aestronglyMeasurable (c := 1)
    (.of_forall fun x => by unfold choiceIndicator visitIndicator; split <;> norm_num)

include hm

private theorem raw_integrable (k : ℕ) : Integrable (reward X k) P :=
  ((memLp_two_iff_integrable_sq (h.rewardMeasurable k).aestronglyMeasurable).mpr
    ((h.adaptiveMoments hm).squareIntegrable k)).integrable one_le_two

theorem finite_date (k : ℕ) (s : S) : Integrable (fun x => value X ℓ v₀ k x s) P := by
  induction k with
  | zero => exact integrable_const _
  | succ k ih =>
    refine (ih.add (h.factor k s (h.indicator k s ((h.raw_integrable hm k).sub ih)))).congr ?_
    exact .of_forall fun x => by
      change value X ℓ v₀ k x s + weight X ℓ k x s *
        (choiceIndicator X k s x * (reward X k x - value X ℓ v₀ k x s)) = _
      rw [← mul_assoc]; rfl

theorem conditional_increment (k : ℕ) (s : D.ActiveClass) :
    P[fun x => value X ℓ v₀ (k+1) x s.val - value X ℓ v₀ k x s.val | beforeMenu X k] =ᵐ[P]
    fun x => slow k * (propensity D.reducedTree β (D.restrictValuation (value X ℓ v₀ k x)) s /
      denom X ℓ k x s.val) * normalizedDrift D.reducedTree β (D.restrictValuation (value X ℓ v₀ k x)) s := by
  let := h.classDiscrete
  let w (x : Ω) := weight X ℓ k x s.val
  let v (x : Ω) := value X ℓ v₀ k x s.val
  let I := choiceIndicator X k s.val
  let Y := indicatedReward X k s.val
  have mw : Measurable[beforeMenu X k] w := weight_measurable D X ℓ k s.val
  have mv : Measurable[beforeMenu X k] v := (measurable_pi_apply s.val).comp
    ((history_measurable D X ℓ v₀ k).2.mono (observedInfo_le_beforeMenu D X k) le_rfl)
  have ih : Integrable I P := by
    simpa only [mul_one] using h.indicator k s.val (integrable_const (1:ℝ))
  have iy : Integrable Y P := h.indicator k s.val (h.raw_integrable hm k)
  have iv : Integrable (v * I) P := by
    simpa only [Pi.mul_def, mul_comm, v, I] using h.indicator k s.val (h.finite_date hm k s.val)
  have diff : (fun x => value X ℓ v₀ (k+1) x s.val - value X ℓ v₀ k x s.val) =
      w * (Y - v * I) := by
    funext x
    change v x + w x * I x * (reward X k x - v x) - v x =
      w x * (I x * reward X k x - v x * I x)
    ring
  rw [diff]
  have hw := condExp_mul_of_stronglyMeasurable_left mw.stronglyMeasurable
    (h.factor k s.val (iy.sub iv)) (iy.sub iv)
  have hi := condExp_mul_of_stronglyMeasurable_left mv.stronglyMeasurable iv ih
  have hc := (condExp_sub (m := beforeMenu X k) iy iv).trans ((h.conditionalMeans hm k s.val).2.sub
    (hi.trans (Filter.EventuallyEq.rfl.mul (h.conditionalMeans hm k s.val).1)))
  refine hw.trans ?_
  filter_upwards [hc] with x hx
  rw [Pi.mul_apply, hx, Pi.sub_apply, Pi.mul_apply]
  have eq := propensity_mul_normalizedDrift D.reducedTree β
    (D.restrictValuation (value X ℓ v₀ k x)) s
  rw [D.propensity_reduce, D.rewardMass_reduce] at eq
  rw [D.propensity_reduce]
  simp only [w, v, weight, ObjectiveModel.restrictValuation, div_eq_mul_inv] at eq ⊢
  linear_combination -(slow k * (denom X ℓ k x s.val)⁻¹) * eq

end CQL.Probability.IPW.Sampling
