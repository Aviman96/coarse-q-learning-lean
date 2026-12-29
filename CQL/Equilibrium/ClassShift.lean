module

public import CQL.Core.ParameterSpace
public import CQL.Dynamics.ConstantCompetitivePayoffs
public import CQL.Dynamics.LocalCorrespondence
public import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Within-family regularity, the fixed-sensitivity step of Q-001

Add the same amount to a class on every supported incidence, including
its singleton when present. The normalized field translates by that
amount and its derivative is unchanged. For each fixed sensitivity the
critical shifts are a null set by equal-dimensional Sard.
-/

@[expose] public section
noncomputable section
namespace CQL.Regularity
open Set MeasureTheory

variable {S : Type*} [Fintype S] [DecidableEq S]

def lift (H : MenuSupport S) : Valuation S →ₗ[ℝ] (Incidence H → ℝ) where
  toFun u i := u i.2.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (T : ReducedTree S) (u : Valuation S) (β : Sensitivity) (v : Valuation S)

def translate : ReducedTree S :=
  ⟨T.support,{T.parameters with payoff := T.parameters.payoff + lift T.support u}⟩

theorem preserves (h : ConstantCompetitivePayoffs T) :
    ConstantCompetitivePayoffs (translate T u) := by
  rw [ConstantCompetitivePayoffs.iff_incidence] at *
  intro i
  obtain ⟨b,hb⟩ := h i
  refine ⟨b + u i,?_⟩
  intro ω hi hc
  exact congrArg (· + u i) (hb ω hi hc)

theorem translate_payoff (ω : Menu T.support) {i : S} (hi : i ∈ ω.val) :
    payoff0 (translate T u) ω.val i = payoff0 T ω.val i + u i := by
  rw [payoff0_of_mem (translate T u) ω.property hi,payoff0_of_mem T ω.property hi]
  rfl

theorem translate_assessment :
    assessment (translate T u) β v = assessment T β v + u := by
  funext i
  rw [Pi.add_apply,assessment_eq_weightedSum,assessment_eq_weightedSum]
  calc
    _ = ∑ ω ∈ menusFor T.support i, conditionalWeight T β v i ω * (payoff0 T ω.val i + u i) := by
      apply Finset.sum_congr rfl
      intro ω hω
      rw [translate_payoff T u ω (mem_menusFor.mp hω)]
      rfl
    _ = _ := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_conditionalWeight, one_mul]

theorem translate_drift :
    normalizedDrift (translate T u) β = fun w => normalizedDrift T β w + u := by
  funext w
  rw [normalizedDrift,normalizedDrift,translate_assessment,add_sub_right_comm]

theorem translate_jacobian :
    normalizedJacobian (translate T u) β v = normalizedJacobian T β v := by
  rw [← fderiv_normalizedDrift_eq_normalizedJacobian,← fderiv_normalizedDrift_eq_normalizedJacobian,
    translate_drift,fderiv_add_const]

def RegularAt : Prop := LinearMap.det (normalizedJacobian T β v) ≠ 0

def Regular : Prop := ∀ w, IsSVE T β w → RegularAt T β w

theorem singular_iff :
    ¬ Regular (translate T (-u)) β ↔ u ∈ normalizedDrift T β '' {w | ¬ RegularAt T β w} := by
  have eq (w : Valuation S) : IsSVE (translate T (-u)) β w ↔ normalizedDrift T β w = u := by
    rw [IsSVE,translate_assessment,normalizedDrift,← sub_eq_add_neg,eq_sub_iff_add_eq,
      sub_eq_iff_eq_add',eq_comm]
  simp only [Regular, not_forall, exists_prop, mem_image, mem_ofPred_eq, eq,
    RegularAt,translate_jacobian, and_comm]

theorem regular_ae_translate :
    ∀ᵐ a : Valuation S, Regular (translate T (-a)) β := by
  rw [ae_iff]
  have h : {a | ¬ Regular (translate T (-a)) β} =
      normalizedDrift T β '' {w | ¬ RegularAt T β w} := Set.ext (fun a => singular_iff T a β)
  rw [h]
  refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
    (f' := fderiv ℝ (normalizedDrift T β))
    (fun w _ => ((contDiff_normalizedDrift T β).differentiable (by simp) w).hasFDerivAt.hasFDerivWithinAt) ?_
  intro w hw
  change ¬ RegularAt T β w at hw
  change LinearMap.det (fderiv ℝ (normalizedDrift T β) w).toLinearMap = 0
  rw [fderiv_normalizedDrift_eq_normalizedJacobian]
  exact not_not.mp hw

end CQL.Regularity
