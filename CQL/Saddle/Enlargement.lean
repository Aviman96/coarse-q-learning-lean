module

public import CQL.Saddle.Curvature

/-!
# A left null functional from the enlarged equation

The last row of the inverse derivative kills the vertical axis
because height is stationary there. On the other columns it gives
a functional normalized to take the value one on the parameter
derivative. Its negative has that normalization for the negative field.
-/

@[expose] public section
noncomputable section
namespace CQL.Saddle
open Filter Function
open scoped Topology ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E × ℝ → E} {p : E × ℝ} {a : E} {x : ℝ → E × ℝ} {L : E →L[ℝ] ℝ}
open Folds
variable {g : E × ℝ → E × ℝ}

theorem height_slope (hx : DifferentiableAt ℝ x 0) :
    deriv (fun t => (x t).2) 0 = (deriv x 0).2 :=
  by
    have h : HasDerivAt (fun t => (x t).2) (deriv x 0).2 0 :=
      (hasFDerivAt_snd (p := x 0) (𝕜 := ℝ)).comp_hasDerivAt 0 hx.hasDerivAt
    exact h.deriv

theorem height_accel (hx : ContDiffAt ℝ ∞ x 0) :
    deriv (deriv (fun t => (x t).2)) 0 = (deriv (deriv x) 0).2 := by
  have he : deriv (fun t => (x t).2) =ᶠ[𝓝 0] fun t => (deriv x t).2 := by
    filter_upwards [eventual_diff hx] with t ht
    exact (hasFDerivAt_snd.comp_hasDerivAt t ht.hasDerivAt).deriv
  exact he.deriv.self_of_nhds.trans (height_slope (second_diff hx))

theorem chart_accel [CompleteSpace E] (c : IsCramerChart F p g x) :
    (deriv (deriv x) 0).2 ≠ 0 := by
  have he : ContDiffAt ℝ ∞ x 0 := c.analytic.contDiffAt
  rw [← height_accel he,c.second.deriv,← c.iterated]
  exact c.nondegenerate

theorem inverse_slope (c : IsCramerChart F p g x) :
    (fderiv ℝ g 0 (0,1)).2 = 0 := by
  have h := c.inverse_analytic.differentiableAt.hasFDerivAt
  have ht : HasDerivAt (fun t : ℝ => ((0:E),t)) (0,1) 0 := (hasDerivAt_const (0:ℝ) (0:E)).prodMk (hasDerivAt_id' (0:ℝ))
  have hg : HasFDerivAt g (fderiv ℝ g 0) ((0:E),(0:ℝ)) := h
  have hh : HasDerivAt x (fderiv ℝ g 0 (0,1)) 0 :=
    (hg.comp_hasDerivAt (f := fun t => ((0:E),t)) 0 ht).congr_of_eventuallyEq
      (.of_forall c.curve)
  exact (hasFDerivAt_snd.comp_hasDerivAt 0 hh).unique c.first

/-- The last row of the inverse derivative on the residual coordinates. -/
def inverseRow (g : E × ℝ → E × ℝ) : E →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ E ℝ).comp
    ((fderiv ℝ g 0).comp (ContinuousLinearMap.inl ℝ E ℝ))

theorem inverse_row [FiniteDimensional ℝ E] (c : IsCramerChart F p g x) (hF : AnalyticAt ℝ F p)
    (v : E × ℝ) : inverseRow g (fderiv ℝ F p v) = v.2 := by
  have he : foldMap F p = 0 := by
    have hh := c.equations.self_of_nhds
    rw [c.at_zero] at hh
    exact Prod.ext hh.1 hh.2
  have hg : HasFDerivAt g (fderiv ℝ g 0) (foldMap F p) := by
    rw [he]
    exact c.inverse_analytic.differentiableAt.hasFDerivAt
  have hm := (analyticAt_foldMap hF).differentiableAt.hasFDerivAt
  have hi : g ∘ foldMap F =ᶠ[𝓝 p] id := c.left_inverse
  have hv : fderiv ℝ g 0 (fderiv ℝ (foldMap F) p v) = v :=
    DFunLike.congr_fun ((hg.comp p hm).unique
      ((hasFDerivAt_id p).congr_of_eventuallyEq hi)) v
  have ha : (fderiv ℝ (foldMap F) p v).1 = fderiv ℝ F p v :=
    DFunLike.congr_fun (hm.fst.unique hF.differentiableAt.hasFDerivAt) v
  let w := fderiv ℝ (foldMap F) p v
  have hw : w = (fderiv ℝ F p v, (0:ℝ)) + w.2 • ((0:E), (1:ℝ)) := by
    ext <;> simp [w,ha]
  change fderiv ℝ g 0 w = v at hv
  rw [hw,map_add,map_smul] at hv
  have hs := congrArg Prod.snd hv
  simp only [Prod.snd_add,Prod.smul_snd,inverse_slope c,smul_zero,add_zero] at hs
  exact hs

theorem negative_row [FiniteDimensional ℝ E] (c : IsCramerChart F p g x) (hF : AnalyticAt ℝ F p)
    (v : E × ℝ) : (-inverseRow g) (fderiv ℝ (-F) p v) = v.2 := by
  rw [fderiv_neg,neg_apply,neg_apply,map_neg,
    neg_neg,inverse_row c hF]

end CQL.Saddle
