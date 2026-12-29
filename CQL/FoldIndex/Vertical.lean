module

public import CQL.Folds.CramerPair
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Linarith

/-!
# Preservation of the side of a fold

If the last component of a strictly differentiable map fixes the
two coordinate slices through a point, its vertical derivative is one.
The sign assertion is uniform in the first coordinate.
-/

@[expose] public section
noncomputable section
namespace CQL.FoldIndex
open Folds Set Filter
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H K : E × ℝ → E} {p : E × ℝ}
    {g : E × ℝ → E × ℝ} {x : ℝ → E × ℝ}

theorem vertical_derivative {f : E × ℝ → ℝ} (hf : AnalyticAt ℝ f p)
    (hv : ∀ᶠ t in 𝓝 p.2, f (p.1,t) = t) :
    fderiv ℝ f p (0,1) = 1 := by
  have hc : HasDerivAt (fun t : ℝ => (p.1,t)) (0,1) p.2 :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
  have he : HasDerivAt (f ∘ fun t => (p.1,t)) 1 p.2 :=
    (hasDerivAt_id' _).congr_of_eventuallyEq hv
  exact (hf.hasStrictFDerivAt.hasFDerivAt.comp_hasDerivAt _ hc).unique he

theorem vertical_side {f : E × ℝ → ℝ} (hf : AnalyticAt ℝ f p)
    (hh : ∀ᶠ v in 𝓝 p.1, f (v,p.2) = p.2)
    (hv : ∀ᶠ t in 𝓝 p.2, f (p.1,t) = t) (J : ℝ) :
    ∀ᶠ y in 𝓝 p, J * (y.2 - p.2) < 0 → J * (f y - p.2) < 0 := by
  have hd := vertical_derivative hf hv
  have ht : Tendsto (fun y : E × ℝ => (y,(y.1,p.2))) (𝓝 p) (𝓝 (p,p)) :=
    tendsto_id.prodMk_nhds (continuous_fst.continuousAt.tendsto.prodMk_nhds tendsto_const_nhds)
  have ha := ht.eventually (hf.hasStrictFDerivAt.isLittleO.def (show 0 < (1/2:ℝ) by norm_num))
  filter_upwards [ha,continuous_fst.continuousAt.eventually hh] with y hy he
  change ‖f y - f (y.1,p.2) - fderiv ℝ f p (y - (y.1,p.2))‖ ≤
    1/2 * ‖y - (y.1,p.2)‖ at hy
  rw [he,show y - (y.1,p.2) = ((0:E),y.2 - p.2) by ext <;> simp] at hy
  have ha' : fderiv ℝ f p (0,y.2 - p.2) = y.2 - p.2 := by
    rw [show ((0:E),y.2 - p.2) = (y.2 - p.2) • ((0:E),(1:ℝ)) from
      Prod.ext (smul_zero _).symm (mul_one _).symm,map_smul,hd,smul_eq_mul,mul_one]
  rw [ha',Prod.norm_mk,norm_zero,max_eq_right (norm_nonneg _),Real.norm_eq_abs,
    Real.norm_eq_abs] at hy
  intro hn
  rcases mul_neg_iff.mp hn with ⟨hj,hm⟩|⟨hj,hm⟩
  · rw [abs_of_neg hm] at hy
    exact mul_neg_of_pos_of_neg hj (by linarith [(abs_le.mp hy).2])
  · rw [abs_of_pos hm] at hy
    exact mul_neg_of_neg_of_pos hj (by linarith [(abs_le.mp hy).1])

end CQL.FoldIndex
