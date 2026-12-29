module

public import CQL.Hopf.Drift
public import CQL.Math.UniformGraph
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uniform C¹ control on an annulus around the emerging branch -/

@[expose] public section
noncomputable section
namespace CQL.Cycling.Hopf
open Real Set Filter
open scoped Topology

abbrev X := Pair × ℝ
abbrev Param := X × ℝ
def annulus : Set X := unit ×ˢ Icc (3/4) (5/4)

theorem compact_unit : IsCompact unit := by
  have hc : Continuous energy := by unfold energy; fun_prop
  refine (isCompact_Icc (a := ((-2:ℝ),(-2:ℝ))) (b := ((2:ℝ),(2:ℝ)))).of_isClosed_subset
    (isClosed_eq hc continuous_const) ?_
  intro n hn
  change n.1^2+n.2^2/3 = 1 at hn
  exact ⟨⟨by nlinarith [sq_nonneg (n.1+2),sq_nonneg n.2],
    by nlinarith [sq_nonneg (n.2+2),sq_nonneg n.1]⟩,
    ⟨by nlinarith [sq_nonneg (n.1-2),sq_nonneg n.2],
    by nlinarith [sq_nonneg (n.2-2),sq_nonneg n.1]⟩⟩

theorem compact_annulus : IsCompact annulus := compact_unit.prod isCompact_Icc

def reg (p : Param) := Regular p.2 (polar p.2 p.1.1 p.1.2)
def R (p : Param) := radius p.2 p.1.1 p.1.2
def D (p : Param) := dr p.2 p.1.1 p.1.2
def S (p : Param) := speed p.2 p.1.1 p.1.2
def L (p : Param) := rate p.2 p.1.1 p.1.2
def dL (p : Param) := fderiv ℝ L p ((0,1),0)
def QR (p : Param) := toPlane p.2 (polar p.2 p.1.1 p.1.2)

@[fun_prop] theorem R_smooth : ContDiff ℝ 1 R := by
  unfold R radius a b
  fun_prop

@[fun_prop] theorem D_smooth : ContDiff ℝ 1 D := by
  unfold D dr a b
  fun_prop

@[fun_prop] theorem polar_smooth : ContDiff ℝ 1 (fun p : Param => polar p.2 p.1.1 p.1.2) := by
  change ContDiff ℝ 1 (fun p : Param => R p • p.1.1)
  fun_prop

@[fun_prop] theorem QR_smooth : ContDiff ℝ 1 QR := by
  have h := polar_smooth
  unfold QR toPlane mid
  fun_prop

theorem S_L_smooth {p : Param} (hr : reg p) (hR : R p ≠ 0) :
    ContDiffAt ℝ 1 S p ∧ (D p ≠ 0 → S p ≠ 0 → ContDiffAt ℝ 1 L p) := by
  have hc : ContDiffAt ℝ 1 (fun t : Param => cubic t.2 (polar t.2 t.1.1 t.1.2)) p :=
    by
      have hh := cubic_smooth p.2 (polar p.2 p.1.1 p.1.2) hr
      have hh' := hh.comp (f := fun t : Param => (polar t.2 t.1.1 t.1.2,t.2))
        p (polar_smooth.contDiffAt.prodMk contDiffAt_snd)
      exact hh'
  have hv : ContDiff ℝ 1 v := by unfold v tangent quad; fun_prop
  have hθ : ContDiffAt ℝ 1 (fun t : Param => angleTail t.2 t.1.1 t.1.2) p := by
    change ContDiffAt ℝ 1 (fun t : Param => R t*v t.1.1 +
      t.2*tangent t.1.1 (cubic t.2 (polar t.2 t.1.1 t.1.2)) / R t) p
    unfold tangent
    fun_prop (disch := exact hR)
  have hS : ContDiffAt ℝ 1 S p := by unfold S speed; fun_prop
  refine ⟨hS, fun hd hs => ?_⟩
  have hred : ContDiffAt ℝ 1 (fun t : Param => reduced t.2 t.1.1 t.1.2) p := by
    have hu : ContDiff ℝ 1 u := by unfold u radial quad; fun_prop
    have ha : ContDiff ℝ 1 a := by unfold a; fun_prop
    have hb : ContDiff ℝ 1 b := by unfold b; fun_prop
    have hdb : ContDiff ℝ 1 db := by unfold db energy w radial cube; fun_prop
    unfold reduced radial
    have h := R_smooth
    unfold R at h
    fun_prop
  exact hred.div (D_smooth.contDiffAt.mul hS) (mul_ne_zero hd hs)

theorem L_partial {s : ℝ} {n : Pair} {r : ℝ} (h : ContDiffAt ℝ 1 L ((n,r),s)) :
    HasDerivAt (rate s n) (dL ((n,r),s)) r := by
  have hh : HasDerivAt (fun x => ((n,x),s)) ((0,1),0) r :=
    ((hasDerivAt_const _ n).prodMk (hasDerivAt_id' r)).prodMk (hasDerivAt_const _ s)
  have hh' := (h.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt r hh
  exact hh'

theorem dL_cont {p : Param} (h : ContDiffAt ℝ 1 L p) : ContinuousAt dL p :=
  (h.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const

theorem zero_smooth (x : X) (hx : x ∈ annulus) :
    ContDiffAt ℝ 1 S (x,0) ∧ ContDiffAt ℝ 1 L (x,0) := by
  have hR : R (x,0) ≠ 0 := by
    simp only [R,radius_zero]
    linarith [hx.2.1]
  obtain ⟨h,h'⟩ := S_L_smooth (p := (x,0)) (by simp [reg, Regular]) hR
  exact ⟨h,h' (by simp [D]) (by simp [S])⟩

theorem dL_zero (x : X) (hx : x ∈ annulus) :
    dL (x,0) = 97/27*(1-3*x.2^2) := by
  have h := L_partial (zero_smooth x hx).2
  rw [funext (rate_zero hx.1)] at h
  have h' := hasDerivAt_id' x.2
  refine h.unique (((h'.const_mul (97/27)).mul ((h'.pow 2).const_sub 1)).congr_deriv ?_)
  simp only [Pi.pow_apply]
  ring

end CQL.Cycling.Hopf
