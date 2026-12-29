module

public import CQL.Equilibrium.ClassShift
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real

/-!
# The derivative of propensity is positive semidefinite

The covariance formula uses the full class space, including classes
unavailable in the given menu. A singleton contributes the zero matrix.
-/

@[expose] public section
noncomputable section
namespace CQL.Regularity
open Matrix
variable {S : Type*} [Fintype S] [DecidableEq S]

def centeredChoice (p : S → ℝ) (s i : S) : ℝ := (if s = i then 1 else 0) - p i

def covariance (p : S → ℝ) : Matrix S S ℝ :=
  ∑ s, p s • vecMulVec (centeredChoice p s) (star (centeredChoice p s))

theorem covariance_psd {p : S → ℝ} (hp : ∀ s, 0 ≤ p s) :
    (covariance p).PosSemidef :=
  posSemidef_sum _ fun s _ => (posSemidef_vecMulVec_self_star _).smul (hp s)

theorem covariance_apply {p : S → ℝ} (hp : ∑ s, p s = 1) (i j : S) :
    covariance p i j = p i * ((if i = j then 1 else 0) - p j) := by
  have hc : ∑ s, p s * centeredChoice p s j = 0 := by
    simp only [centeredChoice,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hp]
    simp [mul_ite]
  simp only [covariance,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,vecMulVec_apply,
    star_trivial]
  calc
    _ = ∑ s, ((if s = i then p s * centeredChoice p s j else 0) -
        p i * (p s * centeredChoice p s j)) := by
      apply Finset.sum_congr rfl
      intro s _
      rw [show centeredChoice p s i = (if s = i then 1 else 0) - p i from rfl]
      split <;> ring
    _ = _ := by
      rw [Finset.sum_sub_distrib,← Finset.mul_sum,hc]
      simp [centeredChoice]

variable (T : ReducedTree S) (β : Sensitivity) (v : Valuation S)

def response : Matrix S S ℝ :=
  ∑ ω : Menu T.support, (T.parameters.mass ω * (β : ℝ)) • covariance (logit β v ω.val)

theorem response_psd : (response T β v).PosSemidef :=
  posSemidef_sum _ fun ω _ => (covariance_psd (logit_nonneg β v ω.val)).smul
    (mul_nonneg (T.parameters.mass_pos ω).le β.coe_nonneg)

theorem response_apply (i j : S) :
    response T β v i j = ∑ ω ∈ menusFor T.support i, T.parameters.mass ω * (β : ℝ) *
      (logit β v ω.val i * ((if i = j then 1 else 0) - logit β v ω.val j)) := by
  simp only [response,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  have h (ω : Menu T.support) :=
    covariance_apply (sum_logit_univ β v (T.support.menu_ne _ ω.property)) i j
  simp_rw [h]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro ω _ hi
  simp [logit_of_notMem β v (show i ∉ ω.val from fun he => hi (mem_menusFor.mpr he))]

theorem response_derivative (i j : S) :
    response T β v i j =
      fderiv ℝ (fun u => propensity T β u i) v (Pi.single j 1) := by
  rw [response_apply,(hasFDerivAt_propensity_coord T β v i).fderiv]
  simp only [_root_.sum_apply,_root_.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro ω _
  rw [← (hasFDerivAt_logit β v ω.val i).fderiv,logit_partial]
  ring

end CQL.Regularity
