module

public import CQL.Dynamics.ThreeIndex
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.NormNum

/-! # The polynomial of the relative map, for any reference class -/

@[expose] public section
noncomputable section
namespace CQL.ThreeArguments

open Set Filter ThreeClass
open scoped Topology ContDiff

variable {S : Type*} [Fintype S] [DecidableEq S]
variable {T : ReducedTree S} {β : Sensitivity} {v c : Valuation S} {t : ℝ}

open Polynomial

theorem two_by_two (L : Module.End ℝ (Valuation S)) (hs : Fintype.card S = 2) :
    L.charpoly = X ^ 2 - C (LinearMap.trace ℝ (Valuation S) L) * X + C (LinearMap.det L) := by
  let b := Pi.basisFun ℝ S
  rw [← LinearMap.charpoly_toMatrix L b,Matrix.charpoly_of_card_eq_two _ hs,
    LinearMap.det_toMatrix,LinearMap.trace_eq_matrix_trace ℝ b]

theorem quotient_trace (T : ReducedTree S) (β : Sensitivity) (v : Valuation S)
    (hs : Fintype.card S = 3) (a : S) :
    LinearMap.trace ℝ (Valuation (Other a)) (relative a (assessmentMap T β v)) =
      statistic T β v := by
  obtain ⟨z,w,h⟩ := two hs a (assessmentMap T β v)
  have he : complexCharacteristicRoots (assessmentMap T β v - 1) = {z,w} + {-1} :=
    (split T β v a).trans (congrArg (· + {-1}) h)
  apply Complex.ofReal_injective
  have ht := full_trace (relative a (assessmentMap T β v))
  rw [h,Complex.coe_algebraMap] at ht
  rw [← trace_formula T β v hs,← pair_trace he,ht]
  simp

theorem quotient_det (T : ReducedTree S) (β : Sensitivity) (v : Valuation S)
    (hs : Fintype.card S = 3) (a : S) :
    LinearMap.det (relative a (assessmentMap T β v)) = d T β v := by
  have ho : Fintype.card (Other a) = 2 := by rw [other_card,hs]
  have he : (assessmentMap T β v - 1).charpoly.eval 0 = d T β v := by
    rw [LinearMap.eval_charpoly,map_zero,zero_sub,neg_sub]
    rfl
  rw [relative_polynomial a (assessmentMap T β v) (fderiv_assessment_one T β v),two_by_two _ ho] at he
  simpa using he

theorem quadratic (T : ReducedTree S) (β : Sensitivity) (v : Valuation S)
    (hs : Fintype.card S = 3) (a : S) :
    (relative a (assessmentMap T β v)).charpoly =
      X ^ 2 - C (statistic T β v) * X + C (d T β v) := by
  rw [two_by_two _ (by rw [other_card,hs]),quotient_trace T β v hs,quotient_det T β v hs]

end CQL.ThreeArguments
