module

public import CQL.Folds.Projection
public import CQL.Folds.Augmented
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FunProp

/-!
# Restricting the regular projection to fixed scales

The derivative on the scale slice is injective by composing the
augmented map with the affine inclusion. This step uses no implicit
choice of scale as a function of the sensitivity.
-/

@[expose] public section
noncomputable section
namespace CQL.Folds
open Function
variable {ι : Type*} [Fintype ι] {g : Assessment ι}

theorem analytic_residual (hg : ∀ x, AnalyticAt ℝ g x) (c l : ι → ℝ) (x : Plane ι) :
    AnalyticAt ℝ (residual g c l) x :=
  analyticAt_fst.sub ((analyticAt_const.mul (hg x)).add analyticAt_const)

theorem slice_injective {E F G H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {J : E → F} {K : G → H} {D : F → H} {V : E → G} {x : E}
    (hJ : DifferentiableAt ℝ J x) (hK : DifferentiableAt ℝ K (V x))
    (hD : DifferentiableAt ℝ D (J x)) (hV : DifferentiableAt ℝ V x)
    (he : D ∘ J = K ∘ V) (hj : Injective (fderiv ℝ J x))
    (hd : Injective (fderiv ℝ D (J x))) :
    Injective (fderiv ℝ V x) := by
  have hh := congrArg (fun R => fderiv ℝ R x) he
  rw [fderiv_comp _ hD hJ,fderiv_comp _ hK hV] at hh
  intro u v huv
  apply hj
  apply hd
  change ((fderiv ℝ D (J x)).comp (fderiv ℝ J x)) u =
    ((fderiv ℝ D (J x)).comp (fderiv ℝ J x)) v
  rw [hh,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,huv]

theorem fixed_scale [DecidableEq ι] (hg : ∀ x, AnalyticAt ℝ g x)
    (c l : ι → ℝ) (x : Plane ι)
    (hd : Injective (fderiv ℝ (fun y => (scaleMap g y,rowsDet (stateMatrix g) y)) (x,l))) :
    Injective (fderiv ℝ (foldMap (residual g c l)) x) := by
  let J : Plane ι → Rows (Plane ι) ι := fun y => (y,l)
  let K : Plane ι → ((ι → ℝ) × (ι → ℝ)) × ℝ := fun z => ((z.1+c,l),z.2)
  have hJ := (hasFDerivAt_id x (𝕜 := ℝ)).prodMk (hasFDerivAt_const l x (𝕜 := ℝ))
  have hK : Differentiable ℝ K := by unfold K; fun_prop
  refine slice_injective (J := J) (K := K) (D := fun y => (scaleMap g y,rowsDet (stateMatrix g) y))
    hJ.differentiableAt (hK _) ((analytic_scale hg _).prod (analytic_rows hg _)).differentiableAt
    (analyticAt_foldMap (analytic_residual hg c l x)).differentiableAt ?_ ?_ hd
  · funext y
    simp only [comp_apply, J,K,scaleMap,foldMap,residual_det y (hg y).differentiableAt]
    congr 2
    unfold residual
    abel
  · change HasFDerivAt J _ x at hJ
    rw [hJ.fderiv]
    intro u v he
    exact congrArg Prod.fst he

end CQL.Folds
