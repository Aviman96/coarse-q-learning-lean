module

public import CQL.Critical.GenericCritical
public import CQL.BlockDeterminants.Derivative
public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# State kernels at a simple fold

The augmented derivative is invertible. Its first rows span the
residual space and its last row separates vectors in the right kernel.
In particular the sensitivity column normalizes every nonzero left
nullvector without a choice of sign.
-/

@[expose] public section
noncomputable section
namespace CQL.DistinctFolds
open Folds Critical BlockDeterminants Regularity Matrix
open scoped Matrix
variable {S : Type*} [Fintype S] [DecidableEq S]
    (T : ReducedTree S) (β : Sensitivity) (v : Valuation S)

def state : Matrix S S ℝ := 1 - jacobian T β v

def column : Valuation S := fderiv ℝ (equation T) (v,(β:ℝ)) (0,1)

def simple := foldJacobian (equation T) (v,(β:ℝ)) ≠ 0

def LeftNull (ℓ : Valuation S) : Prop :=
  ∀ u, ℓ ⬝ᵥ ((state T β v) *ᵥ u) = 0

theorem state_det : (state T β v).det = orientationDet T β v := by
  rw [orientationDet,← LinearMap.det_toMatrix',map_sub,LinearMap.toMatrix'_one]
  rfl

theorem horizontal (u : Valuation S) :
    fderiv ℝ (equation T) (v,(β:ℝ)) (u,0) = state T β v *ᵥ u := by
  have he : (fun y => equation T (y,(β:ℝ))) = fun y => y - assessment T β y := by
    funext y
    rw [equation,evaluate_at]
  have h := (analytic_equation T (v,(β:ℝ))).differentiableAt.hasFDerivAt.comp
    (f := fun y : Valuation S => (y,(β:ℝ))) v (hasFDerivAt_prodMk_left v (β:ℝ))
  simp only [Function.comp_def,he] at h
  have hh := h.unique ((hasFDerivAt_id v).sub
    (((contDiff_assessment T β).differentiable (by simp) v).hasFDerivAt))
  have hr : state T β v = LinearMap.toMatrix'
      (1 - (fderiv ℝ (assessment T β) v).toLinearMap) := by
    rw [map_sub,LinearMap.toMatrix'_one]
    rfl
  rw [hr,LinearMap.toMatrix'_mulVec]
  exact DFunLike.congr_fun hh u

theorem differential (d : Plane S) :
    fderiv ℝ (equation T) (v,(β:ℝ)) d =
      state T β v *ᵥ d.1 + d.2 • column T β v := by
  rw [← horizontal,column,← map_smul,← map_add]
  congr 1
  ext <;> simp

theorem augmented_fst (d : Plane S) :
    (fderiv ℝ (foldMap (equation T)) (v,(β:ℝ)) d).1 =
      fderiv ℝ (equation T) (v,(β:ℝ)) d := by
  have ha := analytic_equation T (v,(β:ℝ))
  exact DFunLike.congr_fun ((analyticAt_foldMap ha).differentiableAt.hasFDerivAt.fst.unique
    ha.differentiableAt.hasFDerivAt) d

variable {T β v} {a ℓ : Valuation S}

theorem simple.onto (h : simple T β v) :
    Function.Surjective (fderiv ℝ (equation T) (v,(β:ℝ))) := by
  intro z
  let L := fderiv ℝ (foldMap (equation T)) (v,(β:ℝ))
  obtain ⟨d,hd⟩ := (onto_iff L.toLinearMap).mpr h (z,0)
  exact ⟨d,(augmented_fst T β v d).symm.trans (congrArg Prod.fst hd)⟩

theorem simple.spans (h : simple T β v) (z : Valuation S) :
    ∃ (u : Valuation S) (t : ℝ), state T β v *ᵥ u + t • column T β v = z := by
  obtain ⟨d,hd⟩ := h.onto z
  exact ⟨d.1,d.2,(differential _ _ _ d).symm.trans hd⟩

theorem simple.right_line (h : simple T β v) (ha : state T β v *ᵥ a = 0) (hn : a ≠ 0)
    (u : Valuation S) (hu : state T β v *ᵥ u = 0) :
    ∃ c : ℝ, u = c • a := by
  let L := fderiv ℝ (foldMap (equation T)) (v,(β:ℝ))
  have hi : Function.Injective L := foldJacobian_ne_zero_iff.mp h
  have ha' : (L (a,0)).1 = 0 := (augmented_fst T β v _).trans ((horizontal T β v a).trans ha)
  have hu' : (L (u,0)).1 = 0 := (augmented_fst T β v _).trans ((horizontal T β v u).trans hu)
  have hz : (L (a,0)).2 ≠ 0 := by
    intro hz
    have he : (a,(0:ℝ)) = 0 := hi ((Prod.ext ha' hz).trans (map_zero L).symm)
    exact hn (congrArg Prod.fst he)
  let c := (L (u,0)).2 / (L (a,0)).2
  have he : (u,(0:ℝ)) = c • (a,0) := by
    apply hi
    rw [map_smul]
    exact Prod.ext (by rw [hu',Prod.smul_fst,ha',smul_zero])
      (div_mul_cancel₀ _ hz).symm
  exact ⟨c,congrArg Prod.fst he⟩

theorem LeftNull.pair (hℓ : LeftNull T β v ℓ) (d : Plane S) :
    ℓ ⬝ᵥ (fderiv ℝ (equation T) (v,(β:ℝ)) d) = d.2 * (ℓ ⬝ᵥ column T β v) := by
  rw [differential,dotProduct_add,hℓ,dotProduct_smul,zero_add,smul_eq_mul]

theorem LeftNull.nonzero (hℓ : LeftNull T β v ℓ) (h : simple T β v) (hn : ℓ ≠ 0) :
    ℓ ⬝ᵥ column T β v ≠ 0 := by
  intro hz
  apply hn
  funext i
  obtain ⟨d,hd⟩ := h.onto (Pi.single i 1)
  have he := hℓ.pair d
  rw [hd,dotProduct_single_one,hz,mul_zero] at he
  exact he

theorem LeftNull.line (hℓ : LeftNull T β v ℓ) (h : simple T β v) (hn : ℓ ≠ 0)
    {r : Valuation S} (hr : LeftNull T β v r) (i : S) :
    r i = (r ⬝ᵥ column T β v) * (ℓ i / (ℓ ⬝ᵥ column T β v)) := by
  obtain ⟨d,hd⟩ := h.onto (Pi.single i 1)
  have hl := hℓ.pair d
  have he := hr.pair d
  rw [hd,dotProduct_single_one] at hl he
  rw [he,hl,mul_div_cancel_right₀ _ (hℓ.nonzero h hn),mul_comm]

theorem singular_det (hs : ¬ RegularAt T β v) : (state T β v).det = 0 := by
  rw [state_det,← determinant_eq,← not_ne_iff,state_regular]
  exact hs

theorem adjugate_left (hs : ¬ RegularAt T β v) (i : S) :
    LeftNull T β v ((state T β v).adjugate i) := by
  intro u
  change ((state T β v).adjugate *ᵥ (state T β v *ᵥ u)) i = 0
  rw [mulVec_mulVec,adjugate_mul,singular_det hs,zero_smul,zero_mulVec]
  rfl

/-- With this specific right nullvector the scalar factor of the
outer product is exactly the reciprocal of the left pairing. -/
theorem adjugate_formula (h : simple T β v) (hs : ¬ RegularAt T β v)
    (hℓ : LeftNull T β v ℓ) (hn : ℓ ≠ 0) :
    let a := (state T β v).adjugate *ᵥ column T β v
    state T β v *ᵥ a = 0 ∧
      ∀ i j, (state T β v).adjugate i j = a i * (ℓ j / (ℓ ⬝ᵥ column T β v)) := by
  refine ⟨?_,fun i j => hℓ.line h hn (adjugate_left hs i) j⟩
  rw [mulVec_mulVec,mul_adjugate,singular_det hs,zero_smul,zero_mulVec]

end CQL.DistinctFolds
