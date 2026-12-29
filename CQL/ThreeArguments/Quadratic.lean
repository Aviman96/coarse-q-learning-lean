module

public import CQL.ThreeArguments.Relative
import Mathlib.Tactic.Linarith

/-! # The common-shift factor and the frequency directions -/

@[expose] public section
noncomputable section
namespace CQL.ThreeArguments

open Set Filter ThreeClass
open scoped Topology ContDiff

variable {S : Type*} [Fintype S] [DecidableEq S]
variable {T : ReducedTree S} {β : Sensitivity} {v c : Valuation S} {t : ℝ}

open Polynomial

theorem trace_assessment (T : ReducedTree S) (β : Sensitivity) (v : Valuation S)
    (hs : Fintype.card S = 3) :
    LinearMap.trace ℝ (Valuation S) (assessmentMap T β v) = statistic T β v + 2 := by
  have he := trace_formula T β v hs
  rw [map_sub,show (1:Module.End ℝ (Valuation S)) = LinearMap.id from rfl,
    LinearMap.trace_id,Module.finrank_pi,hs] at he
  push_cast at he
  linarith

theorem shift (T : ReducedTree S) (β : Sensitivity) (v : Valuation S) :
    assessmentMap T β v 1 = 0 ∧ normalizedJacobian T β v 1 = -1 := by
  have he : assessmentMap T β v 1 = 0 := fderiv_assessment_one T β v
  exact ⟨he,by rw [normalized_eq,LinearMap.sub_apply,he,zero_sub]; rfl⟩

theorem polynomial (T : ReducedTree S) (β : Sensitivity) (v : Valuation S)
    (hs : Fintype.card S = 3) :
    (normalizedJacobian T β v).charpoly =
      (X + 1) * (X ^ 2 - C (statistic T β v) * X + C (d T β v)) := by
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card S by rw [hs]; decide)
  rw [normalized_eq,relative_polynomial a _ (shift T β v).1,quadratic T β v hs,mul_comm]

theorem stable_roots (T : ReducedTree S) (β : Sensitivity) (v : Valuation S)
    (hs : Fintype.card S = 3) (a : S) :
    normalized T β v = relativeSpectrum T β v a + {-1} ∧
    joint T β v = normalized T β v + Multiset.replicate 2 (-1) := by
  refine ⟨split T β v a,?_⟩
  rw [joint,jointTangentJacobian_complexRoots,hs]

end CQL.ThreeArguments
