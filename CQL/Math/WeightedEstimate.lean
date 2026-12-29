module

public import CQL.Math.LinearFactors
public import CQL.Math.WeightedPath

/-!
# Absorbing the nonlinear error on a finite time interval

Choose the relative error before the radius of the neighborhood. The two
constants below are independent of the path, the radius and the terminal time.
-/

@[expose] public section
noncomputable section
namespace CQL.LinearStability
open Set Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def Control (A : Module.End ℝ E) (α d C : ℝ) : Prop :=
  ∀ {δ r T : ℝ} {F : E → E} {p : E} {γ : ℝ → E},
    Remainder F A p δ r → 0 ≤ δ → δ ≤ d → 0 ≤ T →
    IsIntegralCurveOn γ (fun _ => F) (Icc 0 T) →
    MapsTo γ (Icc 0 T) (closedBall p r) →
    EndBound (A.charpoly.aroots ℂ) α T (weighted α p γ) →
    (∀ t ∈ Icc 0 T, ‖weighted α p γ t‖ ≤ C * dist (γ 0) p) ∧
      Window A α (δ * (C * dist (γ 0) p)) T (weighted α p γ)

theorem control (A : Module.End ℝ E) (α : ℝ)
    (ha : ∀ z ∈ A.charpoly.aroots ℂ, z.re + α ≠ 0) :
    ∃ d > (0:ℝ), ∃ C > (0:ℝ), Control A α d C := by
  obtain ⟨B,hB,h⟩ := window_bound A α ha
  refine ⟨1 / (2 * B),by positivity,2 * B,by positivity,?_⟩
  intro δ r T F p γ hr hd hδ hT hc hk hend
  obtain ⟨x,hx,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT)
    (weighted_continuous hc.continuousOn α p).norm
  have hw := weighted_window hr hd hc hk α (fun _ hu => hmax hu)
  have he := h hw (mul_nonneg hd (norm_nonneg _)) hend x hx
  rw [weighted_zero,← dist_eq_norm] at he
  have hsmall : B * δ ≤ 1 / 2 := by
    have hu := (le_div_iff₀ (by positivity : 0 < 2 * B)).mp hδ
    linarith
  have hp : ‖weighted α p γ x‖ ≤ 2 * B * dist (γ 0) p := by
    linarith only [he,mul_le_mul_of_nonneg_right hsmall (norm_nonneg (weighted α p γ x))]
  have hall (t : ℝ) (ht : t ∈ Icc 0 T) : ‖weighted α p γ t‖ ≤ 2 * B * dist (γ 0) p :=
    le_trans (hmax ht) hp
  exact ⟨hall,weighted_window hr hd hc hk α hall⟩

end CQL.LinearStability
