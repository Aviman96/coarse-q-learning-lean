module

public import CQL.GenericSelection.Variation
public import Mathlib.LinearAlgebra.Projection
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp

/-! # The tangent space spanned by differences of conditional means -/

@[expose] public section
noncomputable section
namespace CQL.ExpandingVariation
open Avoidance GenericSelection

variable {I : Type*} [Fintype I] [DecidableEq I] (T : ReducedTree I)

def mean (j : Incidence T.support) : Pair I :=
  outcome j.2.val (payoff0 T j.1.val j.2.val)

def gaps : Set (Pair I) := {u | ∃ i j : Incidence T.support, u = mean T i - mean T j}

def differences := Submodule.span ℝ (gaps T)

def total (I : Type*) [Fintype I] : Pair I →ₗ[ℝ] ℝ where
  toFun w := ∑ i, w.1 i
  map_add' x y := by simp [Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.mul_sum]

theorem tangent : differences T ≤ LinearMap.ker (total I) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,j,rfl⟩
  rw [SetLike.mem_coe,LinearMap.mem_ker,map_sub]
  simp [mean,total,outcome,Pi.single_apply]

theorem invariant_mean (β : Sensitivity) (v : Valuation I)
    (Q : Pair I →L[ℝ] Pair I) (hQ : ∀ x ∈ differences T, Q x = 0)
    (j : Incidence T.support) : Q (prediction T β v) = Q (mean T j) := by
  rw [prediction_eq,map_sum]
  calc
    _ = ∑ i, propensity T β v i • Q (mean T j) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sum,propensity,selectionMass,Finset.sum_smul]
      refine Finset.sum_congr rfl fun w hw => ?_
      let k : Incidence T.support := ⟨w,⟨i,mem_menusFor.mp hw⟩⟩
      have hh := hQ (mean T k - mean T j) (Submodule.subset_span ⟨k,j,rfl⟩)
      rw [map_sub,sub_eq_zero] at hh
      rw [map_smul]
      change _ • Q (mean T k) = _
      rw [hh]
      rfl
    _ = _ := by rw [← Finset.sum_smul,sum_propensity,one_smul]

/-- Globally the prediction is constant modulo the difference span.
Consequently the derivative of the drift acts as minus the identity
on the quotient, also when restricted to the affine constraint. -/
theorem quotient (β : Sensitivity) (v : Valuation I) (x : Pair I) :
    derivative T β v x + x ∈ differences T := by
  obtain ⟨K,hK⟩ := Submodule.exists_isCompl (differences T)
  let Q := (K.projection _ hK.symm).toContinuousLinearMap
  have he (y : Pair I) : Q y = 0 ↔ y ∈ differences T :=
    Submodule.projection_apply_eq_zero_iff hK.symm
  obtain ⟨w,hw⟩ := T.support.support_ne
  obtain ⟨i,hi⟩ := T.support.menu_ne w hw
  let j : Incidence T.support := ⟨⟨w,hw⟩,⟨i,hi⟩⟩
  let p := stationary T β v
  have ha : Q ∘ sufficientDrift T β = fun y => Q (mean T j) - Q y := by
    funext y
    change Q (prediction T β (y.2/y.1) - y) = _
    rw [map_sub,invariant_mean T _ _ Q (fun y hy => (he y).mpr hy) j]
  have hd := Q.hasFDerivAt.comp p ((stationary_smooth T β v).differentiableAt
    (by simp)).hasFDerivAt
  rw [ha] at hd
  have hh := hd.unique ((hasFDerivAt_const (Q (mean T j)) p (𝕜 := ℝ)).sub Q.hasFDerivAt)
  have ho := DFunLike.congr_fun hh x
  change Q (derivative T β v x) = 0 - Q x at ho
  rw [← he,map_add,ho,sub_add_cancel]

end CQL.ExpandingVariation
