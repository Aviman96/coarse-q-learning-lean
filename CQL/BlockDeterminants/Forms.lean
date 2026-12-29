module

public import CQL.BlockDeterminants.Derivative
public import CQL.BlockDeterminants.Components
public import CQL.BlockDeterminants.Base
public import CQL.BlockDeterminants.Irreducible
public import CQL.BlockDeterminants.Projection
public import Mathlib.Analysis.Complex.Basic

/-!
# The polynomial matrix of the model

At fixed base, the coefficient of a free entry is minus sensitivity
times a difference of two menu shares. Under distinct denominators a
neighbor of an active class has at least one nonzero such coefficient.
The assertion concerns a linear form, not its value at every point.
-/

@[expose] public section
noncomputable section
namespace CQL.BlockDeterminants
open Folds Critical MvPolynomial Finset Matrix
variable {S : Type*} [Fintype S] [DecidableEq S] {H : MenuSupport S}
    (a : Omitted H) {w : Plane S} {i j : S}

def forms (w : Plane S) : Matrix S S (MvPolynomial (Free a) ℂ) :=
  Matrix.of fun i j => ∑ ω : Other a i, C (coefficient a w i j ω : ℂ) * X ⟨i,ω⟩

def polynomial (w : Plane S) := (1 - forms a w).det

theorem row_forms (w : Plane S) : RowForms Sigma.fst (forms a w) := by
  constructor
  · intro s i j
    by_cases h : i ∈ s <;> simp [forms,h]
  · intro k i j
    by_cases h : i = k
    · simp only [forms,of_apply,map_sum,map_mul,dilate_C,dilate_X,ite_eq_left h,
        Finset.mul_sum]
      exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
    simp [forms,h]

theorem inactive_form (hi : ¬Active H i) (w : Plane S) (j : S) : forms a w i j = 0 := by
  have := inactive_empty a hi
  simp [forms]

theorem absent_form (h : ¬Together H i j) (w : Plane S) : forms a w i j = 0 := by
  have hn (ω : Entry H i) : j ∉ ω.val.val := fun hj => h ⟨ω.val,ω.property,hj⟩
  apply sum_eq_zero
  intro ω _
  simp [coefficient,share,hn]

theorem share_ne (hd : Distinct H w) {ω τ : Menu H} (hne : ω ≠ τ) (hj : j ∈ ω.val) :
    share w ω.val j ≠ share w τ.val j := by
  rw [share,ite_eq_left hj,share]
  by_cases ht : j ∈ τ.val
  · rw [ite_eq_left ht]
    intro he
    have h := (div_eq_div_iff (Z_pos w ω).ne' (Z_pos w τ).ne').mp he
    exact hne (hd (mul_left_cancel₀ (Real.exp_pos _).ne' h.symm))
  rw [ite_eq_right ht]
  exact (div_pos (Real.exp_pos _) (Z_pos _ _)).ne'

theorem coefficient_ne (hb : w.2 ≠ 0) (hd : Distinct H w)
    (hi : Active H i) (hj : Together H i j) : ∃ ω, coefficient a w i j ω ≠ 0 := by
  obtain ⟨τ,hτ,ht⟩ := hj
  by_cases he : τ = (a i).val
  · obtain ⟨ω⟩ := active_nonempty a hi
    have hn : (a i).val ≠ ω.val.val := fun h => ω.property (Subtype.ext h.symm)
    refine ⟨ω,mul_ne_zero (neg_ne_zero.mpr hb) (sub_ne_zero.mpr ?_)⟩
    exact (share_ne hd hn (he ▸ ht)).symm
  let ω : Other a i := ⟨⟨τ,hτ⟩,fun h => he (congrArg Subtype.val h)⟩
  exact ⟨ω,mul_ne_zero (neg_ne_zero.mpr hb) (sub_ne_zero.mpr (share_ne hd he ht))⟩

theorem form_ne (hb : w.2 ≠ 0) (hd : Distinct H w)
    (hi : Active H i) (hj : Together H i j) : forms a w i j ≠ 0 := by
  obtain ⟨ω,hω⟩ := coefficient_ne a hb hd hi hj
  let e : Free a := ⟨i,ω⟩
  have he : eval (Pi.single e 1) (forms a w i j) = (coefficient a w i j ω : ℂ) := by
    simp only [forms,of_apply,map_sum,map_mul,eval_C,eval_X]
    rw [sum_eq_single ω]
    · simp [e]
    · intro τ _ hτ
      have hn : (⟨i,τ⟩ : Free a) ≠ e :=
        fun h => hτ (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
      rw [Pi.single_eq_of_ne hn,mul_zero]
    · simp
  intro hz
  rw [hz,map_zero] at he
  exact hω (Complex.ofReal_eq_zero.mp he.symm)

theorem eval_forms (x : Chart a) (i j : S) :
    realEval x.2 (forms a x.1 i j) = (response a x i j : ℂ) := by
  simp [realEval,forms,response,Complex.ofReal_sum]

theorem eval_polynomial (x : Chart a) :
    realEval x.2 (polynomial a x.1) = (determinant a x : ℂ) := by
  have he : (realEval x.2).mapMatrix (forms a x.1) = Complex.ofRealHom.mapMatrix (response a x) := by
    apply Matrix.ext
    exact eval_forms a x
  change _ = Complex.ofRealHom (1 - response a x).det
  rw [polynomial,RingHom.map_det,RingHom.map_det,map_sub,map_one,map_sub,map_one,he]

theorem polynomial_origin (w : Plane S) : eval 0 (polynomial a w) = 1 := by
  have h := (row_forms a w).origin
  rw [keep_empty] at h
  exact C_injective _ _ (h.trans (map_one C).symm)

theorem polynomial_neq_zero (w : Plane S) : polynomial a w ≠ 0 := by
  intro h
  have he := polynomial_origin a w
  rw [h,map_zero] at he
  exact zero_ne_one he

theorem polynomial_block_product (w : Plane S) :
    polynomial a w = ∏ c ∈ univ.image (label H),
      ((1 - forms a w).toSquareBlock (label H) c).det := by
  apply block_product
  intro i j h
  have hn : i ≠ j := by rintro rfl; exact h .refl
  simp [hn,absent_form a (fun h' => h (linked h')) w]

end CQL.BlockDeterminants
