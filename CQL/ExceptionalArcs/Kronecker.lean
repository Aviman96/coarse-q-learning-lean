module

public import CQL.Math.ImaginaryRoot
public import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.Ring

/-!
# The Kronecker sum and the imaginary-axis test

December 24, lines 2860–2867, equation (B.7). A single eigenvector and
its conjugate give a nonzero vector in the kernel of the Kronecker sum.
The argument applies unchanged to the root zero and to multiple roots.
-/

@[expose] public section
noncomputable section
namespace CQL.ExceptionalArcs
open Matrix ComplexConjugate Polynomial

variable {S : Type*} [DecidableEq S]
variable {R R' : Type*} [CommRing R] [CommRing R']

def pairSum (J : Matrix S S R) : Matrix (S × S) (S × S) R :=
  kronecker J (1 : Matrix S S R) + kronecker (1 : Matrix S S R) J

theorem pairSum_apply (J : Matrix S S R) (i j k l : S) :
    pairSum J (i,j) (k,l) =
      J i k * (if j = l then 1 else 0) + (if i = k then 1 else 0) * J j l := by
  simp only [pairSum,Matrix.add_apply,kronecker,kroneckerMap_apply,Matrix.one_apply]

theorem pairSum_map (f : R →+* R') (J : Matrix S S R) :
    (pairSum J).map f = pairSum (J.map f) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp only [Matrix.map_apply,pairSum_apply,map_add,map_mul,apply_ite f,map_one,map_zero]

variable [Fintype S]

theorem pairSum_product (J : Matrix S S R) (x y : S → R) (i j : S) :
    (pairSum J *ᵥ (fun p : S × S => x p.1 * y p.2)) (i,j) =
      (J *ᵥ x) i * y j + x i * (J *ᵥ y) j := by
  simp only [mulVec,dotProduct,Fintype.sum_prod_type,pairSum_apply,
    add_mul,Finset.sum_add_distrib,Finset.sum_mul,Finset.mul_sum]
  simp only [mul_ite,ite_mul,mul_one,mul_zero,one_mul,zero_mul,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true]
  congr 1
  · exact Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
  · rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

private theorem eigenvector {J : Matrix S S ℝ} {z : ℂ}
    (hz : z ∈ J.charpoly.aroots ℂ) :
    ∃ x : S → ℂ, x ≠ 0 ∧ J.map (algebraMap ℝ ℂ) *ᵥ x = z • x := by
  have he := (mem_aroots.mp hz).2
  rw [aeval_def,eval₂_eq_eval_map,← charpoly_map,eval_charpoly] at he
  obtain ⟨x,hx,h⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr he
  rw [Matrix.sub_mulVec,sub_eq_zero] at h
  refine ⟨x,hx,h.symm.trans ?_⟩
  funext i
  simp [scalar_apply,mulVec,dotProduct,diagonal_apply,ite_mul]

/-- Only the forward implication is used. The sum can also be singular
for a pair of opposite nonzero real roots. -/
theorem imaginary_root_test {J : Matrix S S ℝ} {z : ℂ}
    (hz : z ∈ J.charpoly.aroots ℂ) (hr : z.re = 0) : (pairSum J).det = 0 := by
  obtain ⟨x,hx,he⟩ := eigenvector hz
  have hc : J.map (algebraMap ℝ ℂ) *ᵥ (fun i => conj (x i)) =
      conj z • (fun i => conj (x i)) := by
    funext j
    simpa [mulVec,dotProduct] using congrArg (starRingEnd ℂ) (congrFun he j)
  apply (algebraMap ℝ ℂ).injective
  rw [map_zero,RingHom.map_det,RingHom.mapMatrix_apply,pairSum_map]
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨fun p : S × S => x p.1 * conj (x p.2),?_,?_⟩
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
    intro hn
    exact mul_ne_zero hi ((map_ne_zero (starRingEnd ℂ)).mpr hi) (congrFun hn (i,i))
  · funext ⟨i,j⟩
    rw [pairSum_product _ x (fun k => conj (x k)),he,hc]
    change z * x i * conj (x j) + x i * (conj z * conj (x j)) = 0
    have hz' : z + conj z = 0 := by simp [Complex.add_conj,hr]
    calc
      _ = (z + conj z) * (x i * conj (x j)) := by ring
      _ = 0 := by rw [hz',zero_mul]

end CQL.ExceptionalArcs
