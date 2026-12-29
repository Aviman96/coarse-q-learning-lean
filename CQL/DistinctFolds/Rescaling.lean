module

public import CQL.DistinctFolds.Product

/-!
# Scaling payoffs in one component

December 24, lines 3110–3116. Rescaling the actual incidence array
does not change any mass. The equilibrium equations are conjugate
under the state and sensitivity change. The state determinant is
preserved, and the conjugacy of augmented equations preserves simple
folds. The derivative of the difference from an unchanged level is
strictly negative at a coincidence.
-/

@[expose] public section
noncomputable section
namespace CQL.DistinctFolds
open Folds BlockDeterminants Regularity
variable {S : Type*} [Fintype S] [DecidableEq S]

def scaleTree (T : ReducedTree S) (c : ℝ) : ReducedTree S :=
  ⟨T.support,{T.parameters with payoff := c • T.parameters.payoff}⟩

def scaleBlock (T : ReducedTree S) (i : Block T.support) (c : ℝ) : ReducedTree S :=
  ⟨T.support,{T.parameters with
    payoff := fun e => if index T.support e.2.val = i then c * T.parameters.payoff e
      else T.parameters.payoff e}⟩

theorem scale_self (T : ReducedTree S) (i : Block T.support) (c : ℝ) :
    tree (scaleBlock T i c) i = scaleTree (tree T i) c := by
  have he : localPayoff (scaleBlock T i c).parameters (rep i) =
      c • localPayoff T.parameters (rep i) := by
    funext e
    exact ite_eq_left (index_iff.mpr e.2.val.property)
  exact congrArg (fun π => (⟨localSupport T.support (rep i),
    table (normalized (masses T) (rep i)) π⟩ : ReducedTree (Nodes i))) he

theorem scale_other (T : ReducedTree S) {i j : Block T.support} (h : j ≠ i) (c : ℝ) :
    tree (scaleBlock T i c) j = tree T j := by
  have he : localPayoff (scaleBlock T i c).parameters (rep j) = localPayoff T.parameters (rep j) := by
    funext e
    have hj : index T.support e.2.val.val = j := index_iff.mpr e.2.val.property
    exact ite_eq_right (hj.trans_ne h)
  exact congrArg (fun π => (⟨localSupport T.support (rep j),
    table (normalized (masses T) (rep j)) π⟩ : ReducedTree (Nodes j))) he

theorem scale_assessment (T : ReducedTree S) (β : Sensitivity) (v : Valuation S) (c : ℝ) :
    assessment (scaleTree T c) β v = c • assessment T β v := by
  have he : scaleTree T c = changePayoff T 0 (fun _ => c) := by
    have he : c • T.parameters.payoff = act 0 (fun _ => c) T.parameters.payoff := by
      funext i
      simp [act]
    rw [scaleTree,he]
    rfl
  rw [he,changePayoff_assessment,add_zero]
  rfl

variable (T : ReducedTree S) {c : ℝ}

def dilate (c : ℝ) : Valuation S →L[ℝ] Valuation S := c • .id ℝ _

def rescale (c : ℝ) : Plane S →L[ℝ] Plane S :=
  (dilate c).prodMap (c⁻¹ • .id ℝ _)

def rescaleTest (c : ℝ) : Plane S →L[ℝ] Plane S :=
  (dilate c).prodMap (.id ℝ _)

theorem scale_equation (hc : c ≠ 0) (x : Plane S) :
    equation (scaleTree T c) (rescale c x) = c • equation T x := by
  change c • x.1 - assessment (scaleTree T c) 1 ((c⁻¹ * x.2) • c • x.1) = _
  rw [scale_assessment,smul_smul,mul_comm (c⁻¹),mul_assoc,inv_mul_cancel₀ hc,mul_one,
    equation,evaluate,smul_sub]

theorem scale_differential (hc : c ≠ 0) (x d : Plane S) :
    fderiv ℝ (equation (scaleTree T c)) (rescale c x) (rescale c d) =
      c • fderiv ℝ (equation T) x d := by
  have he : equation (scaleTree T c) ∘ rescale c = dilate c ∘ equation T :=
    funext (scale_equation T hc)
  have hl := (analytic_equation (scaleTree T c) (rescale c x)).differentiableAt.hasFDerivAt.comp
    x (rescale c).hasFDerivAt
  have hr := (dilate c).hasFDerivAt.comp x (analytic_equation T x).differentiableAt.hasFDerivAt
  rw [he] at hl
  exact DFunLike.congr_fun (hl.unique hr) d

theorem scale_determinant (hc : c ≠ 0) (x : Plane S) :
    stateDet (equation (scaleTree T c)) (rescale c x) = stateDet (equation T) x := by
  unfold stateDet
  congr 1
  apply LinearMap.ext
  intro u
  have hh := scale_differential T hc x (u,0)
  have he : rescale c (u,0) = c • (u,(0:ℝ)) := Prod.ext rfl (by
    change c⁻¹ * 0 = c * 0
    simp)
  rw [he,map_smul] at hh
  exact smul_right_injective _ hc hh

theorem scale_augmented (hc : c ≠ 0) (x d : Plane S) :
    fderiv ℝ (foldMap (equation (scaleTree T c))) (rescale c x) (rescale c d) =
      rescaleTest c (fderiv ℝ (foldMap (equation T)) x d) := by
  have he : foldMap (equation (scaleTree T c)) ∘ rescale c =
      rescaleTest c ∘ foldMap (equation T) :=
    funext fun y => Prod.ext (scale_equation T hc y) (scale_determinant T hc y)
  have hl := (analyticAt_foldMap (analytic_equation (scaleTree T c)
    (rescale c x))).differentiableAt.hasFDerivAt.comp x (rescale c).hasFDerivAt
  have hr := (rescaleTest c).hasFDerivAt.comp x
    (analyticAt_foldMap (analytic_equation T x)).differentiableAt.hasFDerivAt
  rw [he] at hl
  exact DFunLike.congr_fun (hl.unique hr) d

theorem scale_simple (hc : c ≠ 0) (x : Plane S) :
    foldJacobian (equation (scaleTree T c)) (rescale c x) ≠ 0 ↔
      foldJacobian (equation T) x ≠ 0 := by
  have hi : Function.Injective (rescale (S := S) c) := by
    intro u v e
    exact Prod.ext (smul_right_injective _ hc (congrArg Prod.fst e))
      (mul_left_cancel₀ (inv_ne_zero hc) (congrArg Prod.snd e))
  have hs : Function.Surjective (rescale (S := S) c) :=
    LinearMap.injective_iff_surjective.mp (show Function.Injective (rescale (S := S) c).toLinearMap from hi)
  have ho : Function.Injective (rescaleTest (S := S) c) := by
    intro u v e
    have h2 := congrArg Prod.snd e
    exact Prod.ext (smul_right_injective _ hc (congrArg Prod.fst e)) h2
  rw [foldJacobian_ne_zero_iff,foldJacobian_ne_zero_iff]
  constructor
  · intro h u v e
    apply hi
    apply h
    rw [scale_augmented T hc,scale_augmented T hc,e]
  intro h u v
  obtain ⟨u,rfl⟩ := hs u
  obtain ⟨v,rfl⟩ := hs v
  rw [scale_augmented T hc,scale_augmented T hc]
  exact fun e => congrArg (rescale c) (h (ho e))

theorem scale_laws {r : Sensitivity} (hr : 0 < r) (β : Sensitivity) (v : Valuation S) :
    (IsSVE (scaleTree T r) (β/r) ((r:ℝ) • v) ↔ IsSVE T β v) ∧
    (RegularAt (scaleTree T r) (β/r) ((r:ℝ) • v) ↔ RegularAt T β v) ∧
    (simple (scaleTree T r) (β/r) ((r:ℝ) • v) ↔ simple T β v) := by
  have hc : (r:ℝ) ≠ 0 := (show (0:ℝ) < r from hr).ne'
  have he : ((r:ℝ) • v,((β/r:Sensitivity):ℝ)) = rescale (r:ℝ) (v,(β:ℝ)) :=
    Prod.ext rfl (by
      change ((β/r:Sensitivity):ℝ) = (r:ℝ)⁻¹ * (β:ℝ)
      rw [NNReal.coe_div,div_eq_inv_mul])
  rw [← equation_iff,← equation_iff,← state_regular,← state_regular,simple,simple,he,
    scale_equation T hc,scale_determinant T hc,scale_simple T hc]
  simp [smul_eq_zero,hc]

theorem scale_block_laws {i : Block T.support} {r : Sensitivity} (hr : 0 < r)
    (β : Sensitivity) (v : Valuation (Nodes i)) :
    (IsSVE (tree (scaleBlock T i r) i) (β/r) ((r:ℝ) • v) ↔ IsSVE (tree T i) β v) ∧
    (RegularAt (tree (scaleBlock T i r) i) (β/r) ((r:ℝ) • v) ↔ RegularAt (tree T i) β v) ∧
    (simple (tree (scaleBlock T i r) i) (β/r) ((r:ℝ) • v) ↔ simple (tree T i) β v) := by
  rw [scale_self]
  exact scale_laws (tree T i) hr β v

theorem scale_transverse {β : Sensitivity} {v : Valuation S}
    (hv : IsSVE T β v) (hs : ¬ RegularAt T β v) :
    HasDerivAt (fun r : ℝ => (β:ℝ)/r - (β:ℝ)) (-(β:ℝ)) 1 ∧ -(β:ℝ) < 0 := by
  refine ⟨?_,neg_neg_of_pos (singular_pos hv hs)⟩
  simpa using (((hasDerivAt_const (1:ℝ) (β:ℝ)).div (hasDerivAt_id' 1)
    one_ne_zero).sub_const (β:ℝ))

end CQL.DistinctFolds
