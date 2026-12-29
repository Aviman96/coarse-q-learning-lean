module

public import CQL.BlockDeterminants.Partition
public import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Determinant specializations

A homogeneous linear form in group i scales with that group. Hence
the entire determinant has degree at most one in the group. Keeping
just the variables in a chosen set of rows gives the principal minor.
-/

@[expose] public section
noncomputable section
namespace CQL.BlockDeterminants
open MvPolynomial Finset Matrix
variable {S I K : Type*} [DecidableEq S] [Field K]
    {r : I → S} {A : Matrix S S (MvPolynomial I K)}

/-- Both substitutions are identities of formal polynomials. -/
structure RowForms (r : I → S) (A : Matrix S S (MvPolynomial I K)) : Prop where
  retain : ∀ s i j, keep r s (A i j) = if i ∈ s then A i j else 0
  scale : ∀ k i j, dilate r k (A i j) =
    if i = k then Polynomial.X * Polynomial.C (A i j) else Polynomial.C (A i j)

variable [Fintype S]

theorem RowForms.subset (h : RowForms r A) (s : Finset S) :
    RowForms r ((keep r s).mapMatrix A) := by
  constructor
  · intro t i j
    by_cases hi : i ∈ s <;> simp [h.retain,hi]
  · intro k i j
    by_cases hi : i ∈ s <;> simp [h.retain,h.scale,hi]

theorem RowForms.origin (h : RowForms r A) : keep r ∅ (1 - A).det = 1 := by
  have he : (keep r ∅).mapMatrix A = 0 := by apply Matrix.ext; intro i j; simp [h.retain]
  rw [RingHom.map_det,map_sub,map_one,he,sub_zero,det_one]

theorem RowForms.principal (h : RowForms r A) (s : Finset S) :
    keep r s (1 - A).det = ((1 - A).toSquareBlockProp fun i => i ∈ s).det := by
  let M := (1 : Matrix S S (MvPolynomial I K)) - (keep r s).mapMatrix A
  have ho : ∀ i, i ∉ s → ∀ j, j ∈ s → M i j = 0 := by
    intro i hi j hj
    have ne : i ≠ j := by rintro rfl; exact hi hj
    simp [M,h.retain,hi,ne]
  have hi : (M.toSquareBlockProp fun i => i ∈ s) =
      ((1 - A).toSquareBlockProp fun i => i ∈ s) := by
    apply Matrix.ext; intro i j
    simp [M,toSquareBlockProp,h.retain,i.property]
  have he : (M.toSquareBlockProp fun i => i ∉ s) = 1 := by
    apply Matrix.ext; intro i j
    simp [M,toSquareBlockProp,h.retain,i.property,Matrix.one_apply,Subtype.ext_iff]
  rw [RingHom.map_det,map_sub,map_one,twoBlockTriangular_det M (fun i => i ∈ s) ho,
    hi,he,det_one,mul_one]
  rw [Subsingleton.elim (Subtype.fintype (fun i => i ∈ s)) (Finset.Subtype.fintype s)]

theorem RowForms.one_row (h : RowForms r A) (i : S) :
    keep r {i} (1 - A).det = 1 - A i i := by
  let U : Matrix S Unit (MvPolynomial I K) := Matrix.of fun k _ => if k = i then 1 else 0
  let V : Matrix Unit S (MvPolynomial I K) := Matrix.of fun _ k => A i k
  have he : (keep r {i}).mapMatrix A = U * V := by
    apply Matrix.ext; intro k l
    by_cases h₁ : k = i <;> simp [h.retain,h₁,U,V,Matrix.mul_apply]
  rw [RingHom.map_det,map_sub,map_one,he,det_one_sub_mul_comm,det_unique]
  simp [U,V,Matrix.mul_apply,mul_ite]

theorem RowForms.two_rows (h : RowForms r A) {i j : S} (hne : i ≠ j) :
    keep r {i,j} (1 - A).det = (1 - A i i) * (1 - A j j) - A i j * A j i := by
  let U : Matrix S (Fin 2) (MvPolynomial I K) := Matrix.of fun k t =>
    if t = 0 then if k = i then 1 else 0 else if k = j then 1 else 0
  let V : Matrix (Fin 2) S (MvPolynomial I K) := Matrix.of fun t k =>
    if t = 0 then A i k else A j k
  have he : (keep r {i,j}).mapMatrix A = U * V := by
    apply Matrix.ext; intro k l
    by_cases h₁ : k = i
    · simp [h.retain,h₁,U,V,Matrix.mul_apply,Fin.sum_univ_two,hne]
    by_cases h₂ : k = j <;> simp [h.retain,h₁,h₂,U,V,Matrix.mul_apply,Fin.sum_univ_two,hne.symm]
  rw [RingHom.map_det,map_sub,map_one,he,det_one_sub_mul_comm,det_fin_two]
  simp [U,V,Matrix.mul_apply,mul_ite]

theorem RowForms.affine (h : RowForms r A) (i : S) :
    rowDegree r i (1 - A).det ≤ 1 := by
  let M := (Polynomial.C.mapMatrix (1 - A))
  let u := (1 : Matrix S S (Polynomial (MvPolynomial I K))) i
  let v := -(Polynomial.C.mapMatrix A) i
  have he : (dilate r i).mapMatrix (1 - A) = M.updateRow i (u + (Polynomial.X : Polynomial (MvPolynomial I K)) • v) := by
    apply Matrix.ext; intro j k
    by_cases hj : j = i
    · subst j
      simp [M,u,v,h.scale,Matrix.one_apply,sub_eq_add_neg]
    simp [M,h.scale,Matrix.one_apply,hj,apply_ite Polynomial.C]
  have hu : M.updateRow i u =
      Polynomial.C.mapMatrix ((1 - A).updateRow i ((1 : Matrix S S (MvPolynomial I K)) i)) := by
    apply Matrix.ext; intro j k
    by_cases hj : j = i <;> simp [M,u,hj,Matrix.one_apply,apply_ite Polynomial.C]
  have hv : M.updateRow i v = Polynomial.C.mapMatrix ((1 - A).updateRow i (- A i)) := by
    apply Matrix.ext; intro j k
    by_cases hj : j = i <;> simp [M,v,hj]
  rw [rowDegree,RingHom.map_det,he,det_updateRow_add,det_updateRow_smul,hu,hv,
    ← RingHom.map_det,← RingHom.map_det]
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · simp
  exact (Polynomial.natDegree_mul_C_le _ _).trans (le_of_eq Polynomial.natDegree_X)

theorem RowForms.degree_one (h : RowForms r A) {i : S} (hi : A i i ≠ 0) :
    rowDegree r i (1 - A).det = 1 := by
  have hd := h.affine i
  by_contra hn
  have h₀ : rowDegree r i (1 - A).det = 0 := by omega
  have he := erase_of_degree_zero h₀ {i}
  rw [h.one_row,erase_singleton,h.origin,sub_eq_self] at he
  exact hi he

theorem RowForms.degree_zero (h : RowForms r A) {i : S} (hi : ∀ j, A i j = 0) :
    rowDegree r i (1 - A).det = 0 := by
  have he : (keep r (univ.erase i)).mapMatrix A = A := by
    apply Matrix.ext; intro j k
    by_cases hj : j = i <;> simp [h.retain,hj,hi]
  rw [zero_degree_iff,RingHom.map_det,map_sub,map_one,he]

end CQL.BlockDeterminants
