module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# A bounded test against a variable of small essential diameter

All bounds scale with the mass of the history event. The exceptional
event is paid for by a second moment of X and a pointwise bound on Y.
-/

@[expose] public section
noncomputable section
namespace CQL.Avoidance
open Set Filter MeasureTheory
open scoped RealInnerProductSpace

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X Y : Ω → ℂ} {B R C t δ ε η : ℝ} {S : Set Ω}

theorem anchor_exists (hm : 0 < μ.real univ) (hS : MeasurableSet S)
    (ht : 0 < t) (hR : 0 < R) (hC : 2*C < R^2)
    (hi : Integrable (fun ω => ‖X ω‖^2) μ)
    (hx : ∫ ω, ‖X ω‖^2 ∂μ ≤ C * t^2 * μ.real univ)
    (hs : μ.real S ≤ μ.real univ / 2) :
    ∃ ω ∉ S, ‖X ω‖ ≤ R*t := by
  by_contra! h
  have he : ∀ ω, (R*t)^2 ≤ ‖X ω‖^2 + S.indicator (fun _ => (R*t)^2) ω := by
    intro ω
    by_cases hw : ω ∈ S
    · rw [indicator_of_mem hw]
      exact le_add_of_nonneg_left (sq_nonneg _)
    · rw [indicator_of_notMem hw,add_zero]
      exact pow_le_pow_left₀ (by positivity) (h ω hw).le _
  have hu := integral_mono (integrable_const _) (hi.add ((integrable_const _).indicator hS)) he
  simp only [Pi.add_apply] at hu
  rw [integral_const,integral_add hi ((integrable_const _).indicator hS),
    integral_indicator_const _ hS,smul_eq_mul,smul_eq_mul] at hu
  linarith only [hu,hx,mul_le_mul_of_nonneg_right hs (sq_nonneg (R*t)),
    mul_lt_mul_of_pos_right hC (show 0 < t^2 * μ.real univ by positivity)]

omit [MeasurableSpace Ω] in
theorem test_error (ht : 0 < t) (hB : 0 < B) (hδ : 0 < δ) (he : 0 < ε)
    (hy : ∀ ω, ‖Y ω‖ ≤ B*t)
    (hd : ∀ i ∉ S, ∀ j ∉ S, dist (X i) (X j) ≤ ε*t)
    {i : Ω} (hi : i ∉ S) (hx : ‖X i‖ ≤ R*t) (ω : Ω) :
    ⟪X ω,Y ω⟫ - ⟪X i,Y ω⟫ ≤ B*ε*t^2 + δ*‖X ω‖^2 +
      S.indicator (fun _ => (B*R+B^2/δ)*t^2) ω := by
  rw [← inner_sub_left]
  refine (real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left (hy ω)
    (norm_nonneg _)).trans ?_)
  by_cases hw : ω ∈ S
  · rw [indicator_of_mem hw]
    have hu := mul_le_mul_of_nonneg_right ((norm_sub_le (X ω) (X i)).trans
      (add_le_add le_rfl hx)) (show 0 ≤ B*t by positivity)
    have hv : B*t*‖X ω‖ ≤ δ*‖X ω‖^2 + B^2/δ*t^2 := by
      field_simp
      nlinarith only [sq_nonneg (δ*‖X ω‖-B*t),show 0 ≤ δ*‖X ω‖*(B*t) by positivity]
    linarith only [hu,hv,show 0 ≤ B*ε*t^2 by positivity]
  rw [indicator_of_notMem hw,add_zero]
  have hu := hd ω hw i hi
  rw [dist_eq_norm] at hu
  linarith only [mul_le_mul_of_nonneg_right hu (show 0 ≤ B*t by positivity),
    show 0 ≤ δ*‖X ω‖^2 by positivity]

theorem test_bound (hm : 0 < μ.real univ) (hS : MeasurableSet S)
    (ht : 0 < t) (hB : 0 < B) (hR : 0 < R) (hC : 2*C < R^2)
    (hδ : 0 < δ) (hε : 0 < ε) (hη : η ≤ 1/2)
    (hi : Integrable (fun ω => ‖X ω‖^2) μ) (hj : Integrable Y μ)
    (hk : Integrable (fun ω => ⟪X ω,Y ω⟫) μ)
    (hx : ∫ ω, ‖X ω‖^2 ∂μ ≤ C * t^2 * μ.real univ)
    (hy : ∀ ω, ‖Y ω‖ ≤ B*t) (hz : ∫ ω, Y ω ∂μ = 0)
    (hs : μ.real S ≤ η * μ.real univ)
    (hd : ∀ i ∉ S, ∀ j ∉ S, dist (X i) (X j) ≤ ε*t) :
    ∫ ω, ⟪X ω,Y ω⟫ ∂μ ≤ (B*ε + δ*C + (B*R+B^2/δ)*η)*t^2*μ.real univ := by
  have hl := hs.trans (mul_le_mul_of_nonneg_right hη hm.le)
  obtain ⟨i,hi',ha⟩ := anchor_exists hm hS ht hR hC hi hx (by linarith only [hl])
  have hu := integral_mono (hk.sub (hj.const_inner (X i))) (((integrable_const _).add
    (hi.const_mul δ)).add ((integrable_const _).indicator hS)) (test_error ht hB hδ hε hy hd hi' ha)
  simp only [Pi.sub_apply,Pi.add_apply] at hu
  have hi' : Integrable (fun ω => B*ε*t^2 + δ*‖X ω‖^2) μ :=
    (integrable_const _).add (hi.const_mul δ)
  rw [integral_sub hk (hj.const_inner _),integral_inner hj,hz,inner_zero_right,sub_zero,
    integral_add hi' ((integrable_const _).indicator hS),
    integral_add (integrable_const _) (hi.const_mul δ),integral_const,integral_const_mul,
    integral_indicator_const _ hS,smul_eq_mul,smul_eq_mul] at hu
  linarith only [hu,mul_le_mul_of_nonneg_left hx hδ.le,
    mul_le_mul_of_nonneg_right hs (show 0 ≤ (B*R+B^2/δ)*t^2 by positivity)]

end CQL.Avoidance
