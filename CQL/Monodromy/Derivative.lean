module

public import CQL.Monodromy.Normal

/-!
# The derivative on the normal quotient

The projection onto discrepancies is surjective, with kernel
the tangent directions of the invariant plane. Intertwining it
with the actual derivative identifies the induced map uniquely.
No condition is imposed on the planar response to discrepancies.
-/

@[expose] public section
noncomputable section
namespace CQL.Cycling.Monodromy
open Real Set Filter
open scoped Topology ContDiff
variable {β : Sensitivity} {u v : JointChart} {t P : ℝ}

open AnalyticFlow

def normal (t : ℝ) : Module.End ℝ Normal := exp (-t) • LinearMap.id

def tangent (β : Sensitivity) (t : ℝ) (u : JointChart) : Module.End ℝ JointChart :=
  (fderiv ℝ (timeMap β t) u).toLinearMap

theorem normal_apply (t : ℝ) (w : Normal) : normal t w = exp (-t) • w := rfl

theorem normal_derivative (h : Reaches admissible (chartDrift β) u t v) :
    HasFDerivAt (fun z => (timeMap β t z).2)
      (exp (-t) • ContinuousLinearMap.snd ℝ (ℝ × ℝ) Normal) u := by
  apply ((hasFDerivAt_snd (𝕜 := ℝ) (p := u)).const_smul (exp (-t))).congr_of_eventuallyEq
  exact (normal_map h).2.mono fun _ hz => hz.2

theorem lower_block (h : Reaches admissible (chartDrift β) u t v) (w : JointChart) :
    (tangent β t u w).2 = normal t w.2 := by
  have hd := (analytic_timeMap h).differentiableAt.hasFDerivAt
  have he := hd.snd.unique (normal_derivative h)
  exact congrArg (fun L : JointChart →L[ℝ] Normal => L w) he

theorem quotient_unique (h : Reaches admissible (chartDrift β) u t v) :
    ∃! N : Module.End ℝ Normal, ∀ w : JointChart, (tangent β t u w).2 = N w.2 := by
  refine ⟨normal t,lower_block h,?_⟩
  intro N hN
  apply LinearMap.ext
  intro w
  exact (hN (0,w)).symm.trans (lower_block h (0,w))

theorem invariant_tangent (h : Reaches admissible (chartDrift β) u t v)
    (w : ℝ × ℝ) : (tangent β t u (w,0)).2 = 0 := by
  rw [lower_block h]
  exact map_zero _

end CQL.Cycling.Monodromy
