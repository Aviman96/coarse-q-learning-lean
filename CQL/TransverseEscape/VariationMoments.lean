module

public import CQL.ExpandingVariation.Application
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Tactic.Linarith

/-!
# Conditional moment estimates for a predictable linear image

December 24, Appendix A, lines 2602–2616. The domain may carry the
product sup norm. We use conditional Jensen and the triangle inequality,
without assuming an inner product on that domain.
-/

@[expose] public section
noncomputable section
namespace CQL.TransverseEscape
open Probability Avoidance ExpandingVariation GenericSelection MeasureTheory Filter Set
open scoped Topology

variable {Ω : Type*} {m m' : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {C K : ℝ}

/-- The two histories are those before and after the current observation. -/
structure MomentBounds (P : Measure Ω) (m m' : MeasurableSpace Ω)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    (U : Ω → E) (C : ℝ) : Prop where
  known : Measurable[m'] U
  moment : MemLp U 2 P
  centered : P[U | m] =ᵐ[P] 0
  upper : P[fun x => ‖U x‖^2 | m] ≤ᵐ[P] fun _ => C

theorem MomentBounds.mono {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] {U : Ω → E} {C' : ℝ} (h : MomentBounds P m m' U C) (hc : C ≤ C') :
    MomentBounds P m m' U C' :=
  ⟨h.known,h.moment,h.centered,h.upper.trans (.of_forall fun _ => hc)⟩

namespace Variation

theorem jensen_sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {U : Ω → E} (h : MemLp U 2 P) (m : MeasurableSpace Ω) :
    (fun x => ‖P[U | m] x‖^2) ≤ᵐ[P] P[fun x => ‖U x‖^2 | m] := by
  have hi : Integrable (fun x => ‖U x‖^(2:ℝ)) P := by
    simpa only [Real.rpow_two] using h.norm.integrable_sq
  simpa only [Real.rpow_two] using
    Integrable.norm_condExp_rpow_le (m := m) (p := 2) one_le_two hi

theorem scale_le {f g : Ω → ℝ} (hf : Integrable f P) (hg : Integrable g P)
    (h : ∀ x, f x ≤ K * g x) (m : MeasurableSpace Ω) :
    ∀ᵐ x ∂P, P[f | m] x ≤ K * P[g | m] x := by
  exact (condExp_mono hf (hg.const_mul K) (.of_forall h)).trans
    (condExp_smul (μ := P) K g m).le

theorem triangle_sq {E : Type*} [NormedAddCommGroup E] {U V Y : Ω → E}
    (hu : MemLp U 2 P) (hv : MemLp V 2 P) (hy : MemLp Y 2 P)
    (h : ∀ x, ‖Y x‖ ≤ ‖U x‖ + ‖V x‖) (m : MeasurableSpace Ω) :
    ∀ᵐ x ∂P, P[fun a => ‖Y a‖^2 | m] x ≤
      2 * (P[fun a => ‖U a‖^2 | m] x + P[fun a => ‖V a‖^2 | m] x) := by
  have iu := hu.norm.integrable_sq
  have iv := hv.norm.integrable_sq
  have hb := scale_le (mΩ := mΩ) (K := 2) hy.norm.integrable_sq (iu.add iv) (fun x => by
    refine (pow_le_pow_left₀ (norm_nonneg _) (h x) 2).trans ?_
    rw [Pi.add_apply]
    nlinarith only [sq_nonneg (‖U x‖ - ‖V x‖)]) m
  filter_upwards [hb,condExp_add iu iv m] with x hx he
  rw [← Pi.add_apply,← he]
  exact hx

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : Ω → E →L[ℝ] F} {U : Ω → E}

theorem image_moment (hm : m ≤ mΩ) (ha : StronglyMeasurable[m] A)
    (hk : ∀ x, ‖A x‖ ≤ K) (hu : MemLp U 2 P) :
    MemLp (fun x => A x (U x)) 2 P := by
  have hc : Continuous (fun z : (E →L[ℝ] F) × E => z.1 z.2) :=
    continuous_fst.clm_apply continuous_snd
  exact hu.of_le_mul (c := K) (hc.comp_aestronglyMeasurable
    ((ha.mono hm).aestronglyMeasurable.prodMk hu.aestronglyMeasurable))
    (.of_forall fun x => ((A x).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hk x) (norm_nonneg _)))

theorem image_upper (hm : m ≤ mΩ) (ha : StronglyMeasurable[m] A)
    (hk : ∀ x, ‖A x‖ ≤ K) (hu : MemLp U 2 P) :
    ∀ᵐ x ∂P, P[fun a => ‖A a (U a)‖^2 | m] x ≤ K^2 * P[fun a => ‖U a‖^2 | m] x := by
  have hv := image_moment hm ha hk hu
  refine scale_le hv.norm.integrable_sq hu.norm.integrable_sq (fun x => ?_) m
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (((A x).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (hk x) (norm_nonneg _))) 2

theorem image_condExp [CompleteSpace E] [CompleteSpace F] [IsFiniteMeasure P] (hm : m ≤ mΩ) (ha : StronglyMeasurable[m] A)
    (hk : ∀ x, ‖A x‖ ≤ K) (hu : MemLp U 2 P) :
    P[fun x => A x (U x) | m] =ᵐ[P] fun x => A x (P[U | m] x) :=
  condExp_bilin_of_stronglyMeasurable_left
    (ContinuousLinearMap.id ℝ (E →L[ℝ] F)) ha
    ((image_moment hm ha hk hu).integrable one_le_two) (hu.integrable one_le_two)

end Variation

theorem MomentBounds.image {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    [IsFiniteMeasure P] {A : Ω → E →L[ℝ] F} {U : Ω → E}
    (h : MomentBounds P m m' U C) (hm : m ≤ mΩ) (hm' : m ≤ m')
    (ha : StronglyMeasurable[m] A) (hk : ∀ x, ‖A x‖ ≤ K) :
    MomentBounds P m m' (fun x => A x (U x)) (K^2 * C) := by
  refine ⟨?_,Variation.image_moment hm ha hk h.moment,?_,?_⟩
  · have hc : Continuous (fun z : (E →L[ℝ] F) × E => z.1 z.2) :=
      continuous_fst.clm_apply continuous_snd
    exact (hc.comp_stronglyMeasurable
      ((ha.mono hm').prodMk h.known.stronglyMeasurable)).measurable
  · refine (Variation.image_condExp hm ha hk h.moment).trans ?_
    filter_upwards [h.centered] with x hx
    rw [hx,Pi.zero_apply,map_zero,Pi.zero_apply]
  · filter_upwards [Variation.image_upper hm ha hk h.moment,h.upper] with x hx hu
    exact hx.trans (mul_le_mul_of_nonneg_left hu (sq_nonneg _))

end CQL.TransverseEscape
