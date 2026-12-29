module

public import CQL.Math.CharacteristicFactors
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.LinearAlgebra.Charpoly.BaseChange
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# A nonzero left observation for each complex characteristic root

Use scalar extension only for the algebraic step. A functional vanishing
on the range of the shifted complexified operator restricts to a continuous
real-linear observation. Multiplicities and defective roots are allowed.
-/

@[expose] public section
noncomputable section
namespace CQL.LinearStability
open Polynomial TensorProduct Isolation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem left_observation (A : Module.End ℝ E) {z : ℂ} (hz : z ∈ A.charpoly.aroots ℂ) :
    ∃ L : Obs E, L ≠ 0 ∧ pull A L = z • L := by
  let B : Module.End ℂ (ℂ ⊗[ℝ] E) := A.baseChange ℂ
  have he : B.HasEigenvalue z := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly]
    rw [aroots_def, ← LinearMap.charpoly_baseChange] at hz
    exact (mem_roots (LinearMap.charpoly_monic B).ne_zero).mp hz
  rw [Module.End.hasEigenvalue_iff,Module.End.eigenspace_def,ne_eq,
    LinearMap.ker_eq_bot_iff_range_eq_top] at he
  obtain ⟨g,hg,hker⟩ := (LinearMap.range (B - z • 1)).exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr he)
  let L : Obs E :=
    ((g.restrictScalars ℝ).comp (TensorProduct.mk ℝ ℂ E 1)).toContinuousLinearMap
  refine ⟨L,?_,?_⟩
  · intro hL
    apply hg
    apply LinearMap.ext
    intro x
    change g x = 0
    induction x using TensorProduct.inductionOn with
    | tmul a x =>
      have hi : g (1 ⊗ₜ[ℝ] x) = 0 := by
        change L x = 0
        rw [hL]; rfl
      have hh : a • g (1 ⊗ₜ[ℝ] x) = a • (0 : ℂ) := congrArg (fun y => a • y) hi
      rw [← map_smul,smul_tmul',smul_eq_mul,mul_one,smul_zero] at hh
      exact hh
    | add x y hx hy => rw [map_add,hx,hy,zero_add]
  · apply ContinuousLinearMap.ext
    intro x
    have hh := LinearMap.mem_ker.mp (hker (LinearMap.mem_range_self (B - z • 1)
      (1 ⊗ₜ[ℝ] x)))
    rw [LinearMap.sub_apply,LinearMap.smul_apply,one_apply_eq_self,map_sub,
      map_smul,sub_eq_zero] at hh
    exact hh

end CQL.LinearStability
