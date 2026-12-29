module

public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Ring

/-!
# Rescaling a quadratic leading term

At a fixed parameter, division by r² after dilation extends continuously
through zero scale. This is the compactness input for the shrinking boxes
of Appendix B.1, December 24 manuscript, physical page 66.
-/

@[expose] public section
noncomputable section

open Filter
open scoped Topology
namespace CQL.SparseBox

/-- Extend the rescaled residual jointly in scale and direction. Directions
may include the zero vector, and no differentiability is needed. -/
theorem exists_continuous_dilation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F Q : E → ℝ} (hf : Continuous F) (hq : Continuous Q)
    (hs : ∀ (r : ℝ) v, Q (r • v) = r^2 * Q v)
    (he : (fun v => F v - Q v) =o[𝓝 0] (fun v => ‖v‖ ^ 2)) :
    ∃ d : ℝ → E → ℝ, Continuous (fun z : ℝ × E => d z.1 z.2) ∧ d 0 = Q ∧
      ∀ r : ℝ, r ≠ 0 → ∀ v, d r v = F (r • v) / r^2 := by
  let ρ (v : E) := (F v - Q v) / ‖v‖ ^ 2
  have hzero : F 0 - Q 0 = 0 := by simpa using he.eventuallyLE.self_of_nhds
  have hρ : Continuous ρ := by
    refine continuous_iff_continuousAt.mpr ?_
    intro v
    by_cases hv : v = 0
    · subst v
      change Tendsto ρ (𝓝 0) (𝓝 (ρ 0))
      rw [show ρ 0 = 0 by simp [ρ]]
      exact he.tendsto_div_nhds_zero
    · exact (hf.continuousAt.sub hq.continuousAt).div (continuousAt_id.norm.pow 2)
        (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv))
  have cancel (v : E) : ρ v * ‖v‖ ^ 2 = F v - Q v := by
    apply div_mul_cancel_of_imp
    intro hz
    rw [norm_eq_zero.mp (sq_eq_zero_iff.mp hz)]
    exact hzero
  refine ⟨fun r v => Q v + ρ (r • v) * ‖v‖ ^ 2,
    (hq.comp continuous_snd).add
      ((hρ.comp (continuous_fst.smul continuous_snd)).mul (continuous_snd.norm.pow 2)),
    ?_, ?_⟩
  · funext v
    simp [ρ]
  · intro r hr v
    rw [eq_div_iff (pow_ne_zero 2 hr)]
    calc
      _ = Q (r • v) + ρ (r • v) * ‖r • v‖ ^ 2 := by
        rw [hs, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        ring
      _ = F (r • v) := by rw [cancel]; ring

end CQL.SparseBox
