module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Scalar transition with positive slope at the origin

Use the mean value theorem to locate a positive slope. A scaling and
translation puts it at zero while confining the other slopes to a
prescribed closed interval.
-/

@[expose] public section
noncomputable section
namespace CQL.Orientation
open Real Set Filter
open scoped ContDiff Topology

structure Transition (δ : ℝ) where
  f : ℝ → ℝ
  smooth : ContDiff ℝ ∞ f
  mono : Monotone f
  slope : 0 < deriv f 0
  flat : ∀ t, δ < |t| → deriv f t = 0

theorem transition_exists {δ : ℝ} (hd : 0 < δ) : Nonempty (Transition δ) := by
  have hs : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  obtain ⟨c, hc, he⟩ := exists_deriv_eq_slope smoothTransition zero_lt_one
    hs.continuous.continuousOn (hs.differentiable (by simp)).differentiableOn
  rw [smoothTransition.one_of_one_le le_rfl, smoothTransition.zero_of_nonpos le_rfl,
    sub_zero, div_one] at he
  let a := fun t : ℝ => t / δ + c
  have ha : ContDiff ℝ ∞ a :=
    (contDiff_id.div_const δ).add contDiff_const
  have hm : Monotone a :=
    fun _ _ ht => add_le_add (div_le_div_of_nonneg_right ht hd.le) le_rfl
  refine ⟨⟨smoothTransition ∘ a, hs.comp ha, smoothTransition.monotone.comp hm, ?_, ?_⟩⟩
  · have h0 : deriv smoothTransition (a 0) = 1 := by simpa [a] using he
    have d := ((hs.differentiable (by simp) (a 0)).hasDerivAt).comp 0
      (((hasDerivAt_id' (0 : ℝ)).div_const δ).add_const c)
    change HasDerivAt (smoothTransition ∘ a)
      (deriv smoothTransition (a 0) * (1 / δ)) 0 at d
    rw [d.deriv, h0, one_mul]
    exact one_div_pos.mpr hd
  · intro t ht
    rcases lt_abs.mp ht with h | h
    · have h1 : 1 < a t := lt_trans (one_lt_div hd |>.mpr h)
        (lt_add_of_pos_right _ hc.1)
      have hz : (smoothTransition ∘ a) =ᶠ[𝓝 t] (fun _ => 1) := by
        filter_upwards [ha.continuous.continuousAt.eventually (Ioi_mem_nhds h1)] with x hx
        exact smoothTransition.one_of_one_le (le_of_lt hx)
      simp only [hz.deriv_eq, deriv_const]
    · have hn : t / δ < -1 := (div_lt_iff₀ hd).mpr (by linarith)
      have h0 : a t < 0 := by unfold a; linarith [hc.2]
      have hz : (smoothTransition ∘ a) =ᶠ[𝓝 t] (fun _ => 0) := by
        filter_upwards [ha.continuous.continuousAt.eventually (Iio_mem_nhds h0)] with x hx
        exact smoothTransition.zero_of_nonpos (le_of_lt hx)
      simp only [hz.deriv_eq, deriv_const]

end CQL.Orientation
