module

public import CQL.Examples.CyclingPlane
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! Fréchet derivatives of the actual planar and five-dimensional joint fields at
the centered equilibrium of Appendix E.1, PDF pp. 82–84, equations (E.3)–(E.7). -/

@[expose] public section
noncomputable section

open Set Filter
open scoped Topology
namespace CQL.Cycling

def center : ℝ × ℝ := (1/2,1/2)

/-- A zero numerator removes the first-order contribution of the varying denominator. -/
theorem hasFDerivAt_ratio_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u w : E → ℝ} {D : E →L[ℝ] ℝ} {p : E} (hu : HasFDerivAt u D p) (hz : u p = 0)
    (hw : DifferentiableAt ℝ w p) (hne : w p ≠ 0) :
    HasFDerivAt (fun x => u x / w x) ((w p)⁻¹ • D) p := by
  rw [show (fun x => u x / w x) = u * w⁻¹ from funext fun _ => div_eq_mul_inv _ _]
  apply (hu.mul (hw.inv hne).hasFDerivAt).congr_fderiv
  simp [hz]

/-- At tied valuations a binary logit multiplies the utility-gap differential by β/4. -/
theorem hasFDerivAt_tied_share {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (β : Sensitivity) {u : E → ℝ} {D : E →L[ℝ] ℝ} {p : E}
    (hu : HasFDerivAt u D p) (hz : u p = 0) :
    HasFDerivAt (fun x => Real.sigmoid ((β:ℝ)*u x)) (((β:ℝ)/4) • D) p := by
  have hs : HasDerivAt Real.sigmoid (1/4) 0 := by convert Real.hasDerivAt_sigmoid 0 using 1; norm_num
  have hh := hs.comp_hasFDerivAt_of_eq p (hu.const_mul (β:ℝ)) (by simp [hz])
  apply hh.congr_fderiv
  rw [smul_smul]
  congr 1
  ring

abbrev qProj := ContinuousLinearMap.fst ℝ ℝ ℝ
abbrev rProj := ContinuousLinearMap.snd ℝ ℝ ℝ

def planarJacobian (β : Sensitivity) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  ((((β:ℝ)/4-1) • qProj - ((β:ℝ)/4) • rProj).prod (((β:ℝ)/4) • qProj - rProj))

theorem planarJacobian_apply (β : Sensitivity) (h : ℝ × ℝ) :
    planarJacobian β h = (((β:ℝ)/4-1)*h.1 - ((β:ℝ)/4)*h.2, ((β:ℝ)/4)*h.1-h.2) := rfl

theorem hasFDerivAt_planarDrift (β : Sensitivity) : HasFDerivAt (planarDrift β) (planarJacobian β) center := by
  have dq := qProj.hasFDerivAt (x := center)
  have dr := rProj.hasFDerivAt (x := center)
  have db : HasFDerivAt (fun p : ℝ×ℝ => bValue p.1 p.2) (rProj-qProj) center := by
    have H := hasFDerivAt_ratio_zero (dr.sub dq) (by norm_num [center,qProj,rProj])
      (w := fun p : ℝ×ℝ => 2-p.1-p.2) (by fun_prop) (by norm_num [center])
    apply H.congr_fderiv
    norm_num [center]
  have dc : HasFDerivAt (fun p : ℝ×ℝ => cValue (3/2) p.2) rProj center := by
    have H := hasFDerivAt_ratio_zero ((dr.sub_const (1/2)).const_mul (3/2:ℝ))
      (by norm_num [center,rProj]) (w := fun p : ℝ×ℝ => 1+p.2) (by fun_prop) (by norm_num [center])
    apply H.congr_fderiv
    norm_num [center,smul_smul]
  have hb : bValue center.1 center.2 = 0 := by norm_num [bValue,center]
  have hc : cValue (3/2) center.2 = 0 := by norm_num [cValue,center]
  have ha := (hasFDerivAt_tied_share β db.neg (by simp [hb])).sub dq
  have hz := (hasFDerivAt_tied_share β (dc.sub db) (by simp [hb,hc])).sub dr
  rw [funext (planarDrift_eq β)]
  apply (ha.prodMk hz).congr_fderiv
  apply ContinuousLinearMap.ext
  intro h
  apply Prod.ext <;> simp [planarJacobian,qProj,rProj]
  ring

@[simp] theorem planarDrift_center (β : Sensitivity) : planarDrift β center = 0 := by
  rw [planarDrift_eq]
  norm_num [center,bValue,cValue]

end CQL.Cycling
