module

public import CQL.TransverseEscape.CapEasy
public import CQL.TransverseEscape.Transform

/-!
# Global extension of a local nonlinear remainder

December 24, Appendix A, lines 2585–2591 and 2601–2602.
A remainder vanishing to first order has small derivative near zero.
Precomposing with a rescaled cutoff gives a bounded global extension
with arbitrarily small first derivative and Lipschitz derivative.
-/

@[expose] public section
noncomputable section

namespace CQL.TransverseEscape

open Set Filter
open scoped Topology

variable {U Z : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]

variable [FiniteDimensional ℝ U]

/-- Without changing the germ at zero, arrange a small global Lipschitz
constant, a globally Lipschitz derivative and a bounded range. -/
theorem cutoff {f : U → Z} (hf : ContDiffAt ℝ 2 f 0) (hf0 : f 0 = 0)
    (hd0 : fderiv ℝ f 0 = 0) {ε : ℝ} (he : 0 < ε) :
    ∃ (F : U → Z) (L K : ℝ), F =ᶠ[𝓝 0] f ∧ 0 ≤ L ∧ 0 ≤ K ∧
      Bound F ε L ∧ ∀ x, ‖F x‖ ≤ K := by
  obtain ⟨κ, hk, hs, hid⟩ := cap (U := U)
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuous hk.continuous
  obtain ⟨D, hD⟩ := (hs.fderiv ℝ).exists_bound_of_continuous
    (hk.continuous_fderiv (by norm_num))
  let M := max 1 D
  have hm : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have he' : ‖fderiv ℝ f 0‖ < ε / M := by rw [hd0, norm_zero]; exact div_pos he hm
  have he'' := (hf.continuousAt_fderiv (by norm_num)).norm.eventually
    (gt_mem_nhds he')
  obtain ⟨δ, hδ, ball⟩ := Metric.mem_nhds_iff.mp ((hf.eventually (by norm_num)).and he'')
  have ht : Tendsto (fun r : ℝ => r*C) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (s := Set.Ioi (0:ℝ)) (continuous_id.continuousAt (x := (0:ℝ)))).mul_const C
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  obtain ⟨r, hr, hlt⟩ := (hpos.and (ht.eventually (gt_mem_nhds hδ))).exists
  change 0 < r at hr
  let a := fun x : U => r • κ (r⁻¹ • x)
  obtain ⟨ha, hsa, hea, hda⟩ := shrink hk hs hid hD hr
  have hnear (x : U) : ContDiffAt ℝ 2 f (a x) ∧ ‖fderiv ℝ f (a x)‖ < ε / M := by
    apply ball
    rw [Metric.mem_ball, dist_zero_right]
    change ‖r • κ (r⁻¹ • x)‖ < δ
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hC _) hr.le) hlt
  have hc : ContDiff ℝ 2 (f ∘ a) :=
    contDiff_iff_contDiffAt.mpr fun x => (hnear x).1.comp x (ha.contDiffAt)
  have hsc : HasCompactSupport (f ∘ a) := hsa.comp_left hf0
  have bd (x : U) : ‖fderiv ℝ (f ∘ a) x‖ ≤ ε := by
    rw [fderiv_comp _ ((hnear x).1.differentiableAt (by norm_num)) (ha.differentiable
      (by norm_num) x)]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have h' : ‖fderiv ℝ a x‖ ≤ M := (hda x).trans (le_max_right _ _)
    exact (mul_le_mul (hnear x).2.le h' (norm_nonneg _) (div_pos he hm).le).trans
      (div_mul_cancel₀ ε hm.ne').le
  obtain ⟨L, hl, hb⟩ := bounded_derivative hc hsc bd
  obtain ⟨K, hK⟩ := hsc.exists_bound_of_continuous hc.continuous
  refine ⟨f ∘ a, L, K, ?_, hl, (norm_nonneg _).trans (hK 0), hb, hK⟩
  filter_upwards [hea] with x hx
  exact congrArg f hx

end CQL.TransverseEscape
