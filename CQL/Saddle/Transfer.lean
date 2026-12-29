module

public import CQL.Saddle.ScaleTest
public import CQL.Saddle.Spectrum
public import CQL.Folds.SingularTest

/-!
# Identification with the valuation Jacobian
-/

@[expose] public section
noncomputable section
namespace CQL.Saddle
open CQL.Folds CQL.Critical Set Filter MeasureTheory
open scoped Topology
variable {S : Type*} [Fintype S] [DecidableEq S] {H : MenuSupport S} {T : ReducedTree S}
open Regularity Matrix

theorem state_matrix_det (g : Assessment S) (x : Plane S) :
    (stateMatrix g x).det = stateDet g x := by
  rw [stateDet,← LinearMap.det_toMatrix']
  rfl

theorem valuation_matrix (T : ReducedTree S) (β : Sensitivity) (v : Valuation S) :
    (- stateMatrix (equation T) (v,(β:ℝ))).toLin' = normalizedJacobian T β v := by
  have he : (fun y => equation T (y,(β:ℝ))) = Regularity.residual T β := by
    funext y
    rw [equation,evaluate_at]
    rfl
  have hh := (analytic_equation T (v,(β:ℝ))).differentiableAt.hasFDerivAt.comp
    (f := fun y : Valuation S => (y,(β:ℝ))) v (hasFDerivAt_prodMk_left v (β:ℝ))
  simp only [Function.comp_def,he] at hh
  have hf := hh.fderiv
  change fderiv ℝ (id - assessment T β) v = _ at hf
  rw [fderiv_sub differentiableAt_id ((contDiff_assessment T β).differentiable (by simp) v),
    fderiv_id] at hf
  apply (LinearMap.toMatrix' (R := ℝ)).injective
  rw [LinearMap.toMatrix'_toLin']
  ext i j
  rw [LinearMap.toMatrix'_apply]
  have h := congrArg (fun f : Valuation S →L[ℝ] Valuation S => f (Pi.single j 1) i) hf
  change (Pi.single j 1 : Valuation S) i - fderiv ℝ (assessment T β) v (Pi.single j 1) i =
    fderiv ℝ (equation T) (v,(β:ℝ)) (Pi.single j 1,0) i at h
  change - fderiv ℝ (equation T) (v,(β:ℝ)) (Pi.single j 1,0) i =
    fderiv ℝ (assessment T β) v (Pi.single j 1) i - (Pi.single j 1 : Valuation S) i
  rw [← h,neg_sub]

theorem Passes.normalized (h : Passes (equation T)) {β : Sensitivity} {v : Valuation S}
    (hv : IsSVE T β v) (hs : ¬ RegularAt T β v) :
    SimpleCenter (complexCharacteristicRoots (normalizedJacobian T β v)) := by
  have hd := not_ne_iff.mp (mt (state_regular T β v).mp hs)
  have he := (equation_iff T β v).mpr hv
  rw [← valuation_matrix]
  exact (nonresonant (h _ he hd)).neg.center (by rw [det_neg,state_matrix_det,hd,mul_zero])

theorem Passes.joint (h : Passes (equation T)) {β : Sensitivity} {v : Valuation S}
    (hv : IsSVE T β v) (hs : ¬ RegularAt T β v) :
    SimpleCenter (complexCharacteristicRoots (jointTangentJacobian T β v)) := by
  rw [jointTangentJacobian_complexRoots]
  exact (h.normalized hv hs).adjoin _

end CQL.Saddle
