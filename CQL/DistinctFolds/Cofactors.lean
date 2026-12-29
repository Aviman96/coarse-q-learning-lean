module

public import CQL.DistinctFolds.Differential
public import CQL.BlockDeterminants.Application

/-!
# Principal cofactors and the two null lines

December 24, lines 3083–3090. The polynomial test for a connected
support concerns principal minors indexed by erased finite sets.
Identify them with the actual adjugate entries before taking the
outer product. A singular point forces at least one repeated class.
-/

@[expose] public section
noncomputable section
namespace CQL.DistinctFolds
open Folds Critical BlockDeterminants Regularity Matrix Finset
open scoped Matrix
variable {S : Type*} [Fintype S] [DecidableEq S]
    {T : ReducedTree S} {β : Sensitivity} {v ℓ : Valuation S}

theorem diagonal_adjugate (A : Matrix S S ℝ) (i : S) :
    A.adjugate i i = (A.toSquareBlockProp fun j => j ∈ univ.erase i).det := by
  let s := univ.erase i
  let M := A.updateRow i (Pi.single i 1)
  have he (j : S) : j ∉ s ↔ j = i := by simp [s]
  have h : ∀ j, j ∉ s → ∀ k, k ∈ s → M j k = 0 := by
    intro j hj k hk
    rw [(he j).mp hj]
    simp [M,(mem_erase.mp hk).1]
  have hu : (M.toSquareBlockProp fun j => j ∈ s) =
      (A.toSquareBlockProp fun j => j ∈ s) := by
    apply Matrix.ext
    intro j k
    simp [M,toSquareBlockProp,(mem_erase.mp j.property).1]
  have hw : (M.toSquareBlockProp fun j => j ∉ s) = 1 := by
    apply Matrix.ext
    intro j k
    have hj := (he j).mp j.property
    have hk := (he k).mp k.property
    simp [M,toSquareBlockProp,hj,hk,Matrix.one_apply,Subtype.ext_iff]
  rw [adjugate_apply,twoBlockTriangular_det M (fun j => j ∈ s) h,hu,hw,det_one,mul_one]

theorem active_of_singular (hs : ¬ RegularAt T β v) : ∃ i, Active T.support i := by
  by_contra! h
  have he : jacobian T β v = 0 := Matrix.ext fun i j => inactive_jacobian T β v (h i) j
  have hz := singular_det hs
  rw [state,he,sub_zero,det_one] at hz
  exact one_ne_zero hz

theorem single_menu_regular (hm : Fintype.card (Menu T.support) = 1)
    (β : Sensitivity) (v : Valuation S) : RegularAt T β v := by
  obtain ⟨ω,hω⟩ := Fintype.card_eq_one_iff.mp hm
  by_contra hs
  obtain ⟨_,τ,σ,_,_,hne⟩ := active_of_singular hs
  exact hne ((hω τ).trans (hω σ).symm)

def Cofactors (T : ReducedTree S) (β : Sensitivity) (v : Valuation S) :=
  ∀ i, Active T.support i → (state T β v).adjugate i i ≠ 0

theorem cofactors (hd : Nondegenerate T) (hc : GraphConnected T.support)
    (hv : IsSVE T β v) (hs : ¬ RegularAt T β v) : Cofactors T β v := by
  intro i hi
  let s := univ.erase i
  rw [diagonal_adjugate,Subsingleton.elim (Subtype.fintype (fun j => j ∈ s))
    (Finset.Subtype.fintype s)]
  exact (hd β v hv hs).2.2.1 hc i hi

theorem Cofactors.left_exists (h : Cofactors T β v) (hs : ¬ RegularAt T β v) :
    ∃ ℓ, LeftNull T β v ℓ ∧ ℓ ≠ 0 := by
  obtain ⟨i,hi⟩ := active_of_singular hs
  exact ⟨_,adjugate_left hs i,fun hz => h i hi (congrFun hz i)⟩

theorem Cofactors.active_ne (h : Cofactors T β v) (hj : simple T β v)
    (hs : ¬ RegularAt T β v) (hl : LeftNull T β v ℓ) (hn : ℓ ≠ 0)
    (i : S) (hi : Active T.support i) : ℓ i ≠ 0 := by
  intro hz
  apply h i hi
  rw [(adjugate_formula hj hs hl hn).2 i i,hz,zero_div,mul_zero]

/-- At every fold passing the cofactor test, any nonzero left nullvector
gives both null lines and the exact rank-one adjugate factorization. -/
theorem Cofactors.kernels (h : Cofactors T β v) (hj : simple T β v)
    (hs : ¬ RegularAt T β v) (hl : LeftNull T β v ℓ) (hn : ℓ ≠ 0) :
    (ℓ ⬝ᵥ column T β v) ≠ 0 ∧
    (∀ i, Active T.support i → ℓ i ≠ 0) ∧
    (∀ r, LeftNull T β v r → ∃ c : ℝ, r = c • ℓ) ∧
    ∃ a : Valuation S, a ≠ 0 ∧ state T β v *ᵥ a = 0 ∧
      (∀ u, state T β v *ᵥ u = 0 → ∃ c : ℝ, u = c • a) ∧
      ∀ i j, (state T β v).adjugate i j = a i * (ℓ j / (ℓ ⬝ᵥ column T β v)) := by
  refine ⟨hl.nonzero hj hn,h.active_ne hj hs hl hn,?_,?_⟩
  · intro r hr
    refine ⟨(r ⬝ᵥ column T β v) / (ℓ ⬝ᵥ column T β v),?_⟩
    funext i
    rw [hl.line hj hn hr,Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div,mul_div_assoc]
  let a := (state T β v).adjugate *ᵥ column T β v
  obtain ⟨ha,he⟩ := adjugate_formula hj hs hl hn
  have hn' : a ≠ 0 := by
    obtain ⟨i,hi⟩ := active_of_singular hs
    intro hz
    apply h i hi
    rw [he i i,show ((state T β v).adjugate *ᵥ column T β v) i = 0 from congrFun hz i,zero_mul]
  exact ⟨a,hn',ha,hj.right_line ha hn',he⟩

end CQL.DistinctFolds
