module

public import CQL.Saddle.JointFamily

/-!
# Projection of the full derivative to the valuation equations

This includes the parameter column. The term differentiating the
frequency factor vanishes at the equilibrium.
-/

@[expose] public section
noncomputable section
namespace CQL.Saddle
open CQL.Folds CQL.Critical Set Filter MeasureTheory
open scoped Topology
variable {S : Type*} [Fintype S] [DecidableEq S] {H : MenuSupport S} {T : ReducedTree S}
open Regularity
open scoped ContDiff
variable (T : ReducedTree S) (β : Sensitivity) (v : Valuation S)

omit [DecidableEq S] in
theorem model_deriv (z u : Extended S) :
    fderiv ℝ (model v) z u = (u.1.1,u.2) := by
  have hh := hasFDerivAt_id (𝕜 := ℝ) z
  have he := (hh.fst.fst.const_add v).prodMk hh.snd
  rw [show fderiv ℝ (model v) z = _ from he.fderiv]
  rfl

theorem physical_derivative (hv : IsSVE T β v) (u : Extended S) :
    (fderiv ℝ (physical T β v) (center β S) u).1 =
      fderiv ℝ (normalized T) (v,(β:ℝ)) (u.1.1,u.2) := by
  have hm := ((model_smooth v).differentiable (by simp) (center β S)).hasFDerivAt
  have hn := ((normalized_smooth T (model v (center β S))).differentiableAt
    (by simp)).hasFDerivAt.comp (center β S) hm
  have hf := ((factor_smooth T β v).differentiableAt (by simp)).hasFDerivAt
  have hp := ((physical_smooth T β v).differentiableAt (by simp)).hasFDerivAt.fst
  have he : (fun z => (physical T β v z).1) =
      factor T β v * (normalized T ∘ model v) := projected T β v
  rw [he] at hp
  have hz : normalized T (v,(β:ℝ)) = 0 := by
    simp [normalized,(equation_iff T β v).mpr hv]
  have hi := hp.unique (hf.mul hn)
  simp only [factor_one,one_smul,Function.comp_apply,model_center,hz,zero_smul,add_zero] at hi
  rw [← model_deriv v (center β S) u]
  exact DFunLike.congr_fun hi u

def liftedRow (L : Valuation S →L[ℝ] ℝ) : Tangent S →L[ℝ] ℝ :=
  L.comp (ContinuousLinearMap.fst ℝ (Valuation S) (frequencyTangent S))

variable {T β v}

theorem physical_left {g x} (c : IsCramerChart (equation T) (v,(β:ℝ)) g x)
    (hv : IsSVE T β v) (u : Extended S) :
    liftedRow (-inverseRow g) (fderiv ℝ (physical T β v) (center β S) u) = u.2 := by
  change (-inverseRow g) (fderiv ℝ (physical T β v) (center β S) u).1 = _
  rw [physical_derivative T β v hv]
  exact negative_row c (analytic_equation T _) (u.1.1,u.2)

end CQL.Saddle
