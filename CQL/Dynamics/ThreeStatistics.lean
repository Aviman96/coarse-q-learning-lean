module

public import CQL.Dynamics.LowTraceSpectrum
public import CQL.Equilibrium.PrimitiveCovariance
import Mathlib.Tactic.Linarith

/-!
# The two statistics in the three-class criterion

The trace sums over ordered distinct pairs of classes. The determinant
uses the residual map with positive identity term.
-/

@[expose] public section
noncomputable section
namespace CQL.ThreeClass
open Finset

variable {S : Type*} [Fintype S] [DecidableEq S]
variable (T : ReducedTree S) (β : Sensitivity) (v : Valuation S)

def assessmentMap : Module.End ℝ (Valuation S) := (fderiv ℝ (assessment T β) v).toLinearMap

def d : ℝ := LinearMap.det (1 - assessmentMap T β v)

def statistic : ℝ :=
  -2 + (β : ℝ) * ∑ s, ∑ r ∈ univ.erase s, payoffCrowdingCovariance T β v s r

theorem normalized_eq : normalizedJacobian T β v = assessmentMap T β v - 1 := rfl

theorem diagonal (s : S) :
    fderiv ℝ (assessment T β) v (Pi.single s 1) s =
      (β : ℝ) * ∑ r ∈ univ.erase s, payoffCrowdingCovariance T β v s r := by
  let f := fun r => fderiv ℝ (assessment T β) v (Pi.single r 1) s
  have he : f s + ∑ r ∈ univ.erase s, f r = 0 :=
    (add_sum_erase _ f (mem_univ s)).trans (sum_assessment_partial T β v s)
  have hc : ∑ r ∈ univ.erase s, f r =
      -(β : ℝ) * ∑ r ∈ univ.erase s, payoffCrowdingCovariance T β v s r := by
    rw [mul_sum]
    exact sum_congr rfl fun r _ => assessment_partial_eq_neg_cov T β v s r
  rw [hc, neg_mul, ← sub_eq_add_neg] at he
  exact eq_of_sub_eq_zero he

theorem trace_formula (hs : Fintype.card S = 3) :
    LinearMap.trace ℝ (Valuation S) (assessmentMap T β v - 1) + 1 = statistic T β v := by
  change LinearMap.trace ℝ (Valuation S)
    ((fderiv ℝ (assessment T β) v).toLinearMap - LinearMap.id) + 1 = _
  rw [map_sub, LinearMap.trace_id, Module.finrank_pi, hs, HighSingleton.assessment_trace_diagonal]
  simp_rw [diagonal, ← Finset.mul_sum]
  unfold statistic
  norm_num
  ring

theorem nonpositive_covariances
    (hc : ∀ s r, s ≠ r → payoffCrowdingCovariance T β v s r ≤ 0) :
    statistic T β v ≤ -2 := by
  apply add_le_of_nonpos_right
  exact mul_nonpos_of_nonneg_of_nonpos β.property (sum_nonpos
    fun s _ => sum_nonpos fun r hr => hc s r (mem_erase.mp hr).1.symm)

end CQL.ThreeClass
