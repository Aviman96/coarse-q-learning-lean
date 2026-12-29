module

public import CQL.CorankOne.Mass
import Mathlib.Tactic.Ring

/-! # The response to a direction in menu probabilities -/

@[expose] public section
noncomputable section
namespace CQL.CorankOne
open Set Filter FoldIndex
open scoped ContDiff Topology
variable {S : Type*} [Fintype S] [DecidableEq S]
    (T : ReducedTree S) (β : Sensitivity) (v : Valuation S)

def moment : (Menu T.support → ℝ) →ₗ[ℝ] Valuation S where
  toFun a s := ∑ m ∈ menusFor T.support s,
    conditionalWeight T β v s m * (v s - payoff0 T m.val s) * a m
  map_add' a b := by
    funext s
    simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' c a := by
    funext s
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

theorem moment_apply (a : Menu T.support → ℝ) (i : S) :
    moment T β v a i = ∑ m ∈ menusFor T.support i,
      conditionalWeight T β v i m * (v i - payoff0 T m.val i) * a m := rfl

theorem moment_smooth (a : Menu T.support → ℝ) :
    ContDiff ℝ ∞ (fun w => moment T β w a) := by
  apply contDiff_pi.mpr
  intro i
  simp only [moment_apply,conditionalWeight]
  apply ContDiff.sum
  intro m _
  have hw := (contDiff_const (c := T.parameters.mass m) |>.mul (contDiff_logit β m.val i)).div
    (contDiff_pi.mp (contDiff_propensity T β) i) (fun w => (propensity_pos T β w i).ne')
  exact (hw.mul ((contDiff_apply ℝ (fun _ : S => ℝ) i).sub contDiff_const)).mul contDiff_const

theorem moment_one (hv : IsSVE T β v) : moment T β v (fun _ => 1) = 0 := by
  funext i
  rw [moment_apply,Pi.zero_apply]
  calc
    _ = -(∑ m ∈ menusFor T.support i, conditionalWeight T β v i m *
        (payoff0 T m.val i - assessment T β v i)) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro m _
      rw [← show v i = assessment T β v i from congrFun hv i]
      ring
    _ = 0 := by rw [sum_conditionalWeight_payoff_sub_assessment,neg_zero]

theorem moment_centered (hv : IsSVE T β v) (a : Menu T.support → ℝ) :
    moment T β v (centered T a) = moment T β v a := by
  let c := ∑ m, T.parameters.mass m * a m
  have he : centered T a = a - c • (fun _ => (1:ℝ)) := by
    funext m
    simp [centered,c]
  rw [he,map_sub,map_smul,moment_one T β v hv,smul_zero,sub_zero]

def menuMean (b : Valuation S) (m : Menu T.support) : ℝ :=
  (β:ℝ) * ∑ r, logit β v m.val r * b r

theorem derivative_mean (hv : IsSVE T β v) (b : Valuation S) :
    moment T β v (menuMean T β v b) = fderiv ℝ (assessment T β) v b := by
  let L := fderiv ℝ (assessment T β) v
  have he : (∑ r, b r • (Pi.single r 1 : Valuation S)) = b := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply,mul_ite]
  funext i
  symm
  calc
    L b i = L (∑ r, b r • (Pi.single r 1 : Valuation S)) i := congrArg (fun y => L y i) he.symm
    _ = ∑ r, fderiv ℝ (assessment T β) v (Pi.single r 1) i * b r := by
      simp [L,map_sum,Finset.sum_apply,mul_comm]
    _ = _ := by
      simp only [assessment_partial_eq_centered,Finset.mul_sum,Finset.sum_mul]
      rw [Finset.sum_comm,moment_apply]
      apply Finset.sum_congr rfl
      intro m _
      simp only [menuMean,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      rw [← show v i = assessment T β v i from congrFun hv i]
      ring

end CQL.CorankOne
