module

public import CQL.TransverseEscape.Bounds
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Tactic.NormNum

/-!
# Rescaling a smooth cutoff

December 24, Appendix A, lines 2586–2591 and 2601–2602.
The cutoff acts on the argument of a nonlinear remainder. Rescaling
`κ` to `x ↦ r • κ (r⁻¹ • x)` shrinks its range while preserving its
derivative bound. This works also for the maximum norm on a product.
-/

@[expose] public section
noncomputable section

namespace CQL.TransverseEscape

open Set Filter
open scoped Topology

variable {U Z : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]

variable [FiniteDimensional ℝ U]

/-- A fixed smooth truncation which equals the identity at every point
in a neighborhood of the origin. -/
theorem cap :
    ∃ κ : U → U, ContDiff ℝ 2 κ ∧ HasCompactSupport κ ∧ κ =ᶠ[𝓝 0] id := by
  let c : ContDiffBump (0 : U) := ⟨1, 2, one_pos, by norm_num⟩
  refine ⟨fun x => c x • x, c.contDiff.smul contDiff_id, ?_, ?_⟩
  · exact HasCompactSupport.smul_right (f' := id) c.hasCompactSupport
  · filter_upwards [c.eventuallyEq_one] with x hx
    change c x = (1:ℝ) at hx
    simp [hx]

omit [FiniteDimensional ℝ U] in
/-- Scaling the argument and value by reciprocal factors keeps the
derivative bound fixed, while shrinking the range. -/
theorem shrink {κ : U → U} (hk : ContDiff ℝ 2 κ) (hs : HasCompactSupport κ)
    (he : κ =ᶠ[𝓝 0] id) {D : ℝ} (hd : ∀ x, ‖fderiv ℝ κ x‖ ≤ D)
    {r : ℝ} (hr : 0 < r) :
    let a := fun x : U => r • κ (r⁻¹ • x)
    ContDiff ℝ 2 a ∧ HasCompactSupport a ∧ a =ᶠ[𝓝 0] id ∧
      ∀ x, ‖fderiv ℝ a x‖ ≤ D := by
  intro a
  let T : U →L[ℝ] U := r⁻¹ • ContinuousLinearMap.id ℝ U
  have ht : Tendsto T (𝓝 0) (𝓝 0) := by simpa using T.continuous.tendsto 0
  have hp := hk.comp T.contDiff
  refine ⟨contDiff_const.smul hp, ?_, ?_, ?_⟩
  · exact (hs.comp_smul (inv_ne_zero hr.ne')).comp_left (g := fun y : U => r • y)
      (smul_zero _)
  · filter_upwards [ht.eventually he] with x hx
    change r • κ (T x) = x
    rw [hx, id_eq]
    exact smul_inv_smul₀ hr.ne' x
  · intro x
    change ‖fderiv ℝ (fun y => r • (κ ∘ T) y) x‖ ≤ D
    rw [fderiv_fun_const_smul ((hp.differentiable (by norm_num)) x),
      fderiv_comp _ ((hk.differentiable (by norm_num)) (T x)) (T.differentiable x), T.fderiv]
    have eq : r • (fderiv ℝ κ (T x)).comp T = fderiv ℝ κ (T x) := by
      ext y
      change r • (fderiv ℝ κ (T x)) (r⁻¹ • y) = _
      rw [map_smul, smul_inv_smul₀ hr.ne']
    rw [eq]
    exact hd _

omit [FiniteDimensional ℝ U] in
theorem compact_lip {f : U → Z} (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) :
    ∃ L ≥ (0:ℝ), ∀ x y, ‖f x - f y‖ ≤ L * ‖x - y‖ := by
  obtain ⟨L, hl⟩ := (hs.fderiv ℝ).exists_bound_of_continuous
    (hf.continuous_fderiv one_ne_zero)
  refine ⟨L, (norm_nonneg _).trans (hl 0), ?_⟩
  intro x y
  exact (convex_univ : Convex ℝ (univ : Set U)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hf.differentiable one_ne_zero z) (fun z _ => hl z) (mem_univ y) (mem_univ x)

omit [FiniteDimensional ℝ U] in
theorem bounded_derivative {f : U → Z} (hf : ContDiff ℝ 2 f) (hs : HasCompactSupport f)
    {D : ℝ} (hd : ∀ x, ‖fderiv ℝ f x‖ ≤ D) :
    ∃ L ≥ (0:ℝ), Bound f D L := by
  have h : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  obtain ⟨L, hL, hb⟩ := compact_lip h (hs.fderiv ℝ)
  exact ⟨L, hL, hf.differentiable (by norm_num), hd, hb⟩

end CQL.TransverseEscape
