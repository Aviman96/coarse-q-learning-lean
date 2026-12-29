module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Characteristic factors acting on complex observations

Act on real-linear complex observables by precomposition with the real
generator. Its real characteristic polynomial annihilates this action.
Over the complex numbers we may peel off one factor at a time, retaining
multiplicities and nonreal characteristic roots.
-/

@[expose] public section
noncomputable section
namespace CQL.Isolation
open Polynomial
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

abbrev Obs (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] ℂ

def pull (A : Module.End ℝ E) : Module.End ℂ (Obs E) where
  toFun L := L.comp (LinearMap.toContinuousLinearMap A)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem pull_apply (A : Module.End ℝ E) (L : Obs E) (x : E) :
    pull A L x = L (A x) := rfl

theorem pull_pow (A : Module.End ℝ E) (n : ℕ) (L : Obs E) (x : E) :
    (pull A ^ n) L x = L ((A ^ n) x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp,pull_apply,ih,pow_succ,mul_apply_eq_comp]

theorem pull_poly (A : Module.End ℝ E) (p : ℝ[X]) (L : Obs E) (x : E) :
    (aeval (pull A) p) L x = L ((aeval A p) x) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add,LinearMap.add_apply,add_apply,hp,hq]
  | monomial n c =>
    rw [aeval_monomial,aeval_monomial,← Algebra.smul_def,← Algebra.smul_def]
    change c • ((pull A ^ n) L x) = L (c • ((A ^ n) x))
    rw [map_smul,pull_pow]

def factors (r : Multiset ℂ) : ℂ[X] := (r.map (fun z => X - C z)).prod

theorem factors_action (A : Module.End ℝ E) :
    aeval (pull A) (factors (A.charpoly.aroots ℂ)) = 0 := by
  let p := A.charpoly.map (algebraMap ℝ ℂ)
  have he : factors (A.charpoly.aroots ℂ) = p :=
    ((IsAlgClosed.splits p).eq_prod_roots_of_monic
      ((LinearMap.charpoly_monic A).map (algebraMap ℝ ℂ))).symm
  rw [he]
  unfold p
  rw [aeval_map_algebraMap]
  apply LinearMap.ext
  intro L
  apply ContinuousLinearMap.ext
  intro x
  rw [pull_poly,LinearMap.aeval_self_charpoly,LinearMap.zero_apply,map_zero]
  rfl

theorem remove_factor (A : Module.End ℝ E) (L : Obs E) (z : ℂ) (r : Multiset ℂ)
    (h : aeval (pull A) (factors (z ::ₘ r)) L = 0) :
    aeval (pull A) (factors r) (pull A L - z • L) = 0 := by
  rw [factors,Multiset.map_cons,Multiset.prod_cons,mul_comm,map_mul,mul_apply_eq_comp,
    map_sub,aeval_X,aeval_C,LinearMap.sub_apply] at h
  exact h

end CQL.Isolation
