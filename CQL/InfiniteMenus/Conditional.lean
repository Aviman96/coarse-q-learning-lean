module

public import CQL.Probability.StepLaw
public import Mathlib.Probability.Kernel.Composition.MeasureComp

/-!
# Integrating out a measurable intermediate observation

A set-integral characterization suffices on arbitrary measurable spaces.
The conditioning sigma algebra need not admit regular conditional laws
for other random variables.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace CQL.InfiniteMenus
open Probability

variable {Ω T E : Type*} {F : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
  [MeasurableSpace T] [MeasurableSpace E] {P : Measure Ω}
  {J : Ω → T} {W : Ω → Measure T}

/-- Past-measurable weights and nonnegative tests of a fresh draw. -/
theorem weighted (hF : F ≤ mΩ) (hJ : Measurable J) (hW : HasStepLaw P F J W)
    {H : Set Ω} (hH : MeasurableSet[F] H) {f : Ω → ℝ≥0∞} (hf : Measurable[F] f)
    {g : T → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x in H, f x * g (J x) ∂P = ∫⁻ x in H, f x * ∫⁻ t, g t ∂W x ∂P := by
  let Q := (P.restrict H).withDensity f
  have hw : Measurable W :=
    Measure.measurable_of_measurable_coe _ fun B hB => (hW B hB).1.mono hF le_rfl
  have hm := hf.mono hF le_rfl
  have he : Q.map J = Q.bind W := by
    ext B hB
    rw [Measure.map_apply hJ hB,Measure.bind_apply hB hw.aemeasurable]
    unfold Q
    rw [withDensity_apply _ (hJ hB),Measure.restrict_restrict (hJ hB),inter_comm,
      hW.setLIntegral_event hF hB hf hH,
      lintegral_withDensity_eq_lintegral_mul _ hm ((hW B hB).1.mono hF le_rfl)]
    exact lintegral_congr fun _ => mul_comm _ _
  calc
    _ = ∫⁻ t, g t ∂Q.map J := by
      rw [lintegral_map hg hJ]
      unfold Q
      exact (lintegral_withDensity_eq_lintegral_mul _ hm (hg.comp hJ)).symm
    _ = _ := by
      rw [he,Measure.lintegral_bind hw.aemeasurable hg.aemeasurable]
      unfold Q
      exact lintegral_withDensity_eq_lintegral_mul _ hm ((Measure.measurable_lintegral hg).comp hw)

/-- Compose two actual stages, allowing the intermediate observation to
range over a type with no countability or standard Borel hypothesis. -/
theorem compose_step (hF : F ≤ mΩ) (hJ : Measurable J) (hW : HasStepLaw P F J W)
    {Y : Ω → E} {K : Kernel T E}
    (hY : HasStepLaw P (F ⊔ information J) Y (fun x => K (J x))) :
    HasStepLaw P F Y (fun x => K ∘ₘ W x) := by
  intro B hB
  have hw : Measurable[F] W :=
    Measure.measurable_of_measurable_coe _ fun U hU => (hW U hU).1
  refine ⟨(Measure.measurable_coe hB).comp ((Measure.measurable_bind' K.measurable).comp hw),?_⟩
  intro H hH
  rw [(hY B hB).2 H (le_sup_left (α := MeasurableSpace Ω) H hH)]
  simp_rw [Measure.bind_apply hB K.aemeasurable]
  simpa only [one_mul] using
    weighted hF hJ hW hH (measurable_const (a := (1 : ℝ≥0∞))) (K.measurable_coe hB)

end CQL.InfiniteMenus
