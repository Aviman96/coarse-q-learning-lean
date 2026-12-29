module

public import CQL.Critical.Removal

/-!
# Local nullity at a regular scalar zero

Use an extra dummy coordinate and project its entire fiber back to
the original parameter. The paired differential has the dummy axis
in its kernel at every point.
-/

@[expose] public section
noncomputable section
namespace CQL.Critical
open CQL.Folds Set Filter MeasureTheory Module
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {f : E → ℝ} {a : E}

theorem regular_local_null (μ : Measure E) [μ.IsAddHaarMeasure]
    (ha : AnalyticAt ℝ f a) (hn : fderiv ℝ f a ≠ 0) :
    ∃ V ∈ 𝓝 a, μ {x | x ∈ V ∧ f x = 0} = 0 := by
  let L : Rows E Unit → E := Prod.fst
  let q : Rows E Unit → ℝ := f ∘ L
  have hd : finrank ℝ (Rows E Unit) = finrank ℝ E + 1 := by
    simp [Rows,finrank_prod]
  obtain ⟨V,hV,ho,hv⟩ := mem_nhds_iff.mp
    (ha.eventually_analyticAt.and (ha.fderiv.continuousAt.eventually_ne hn))
  have hu : IsOpen (L ⁻¹' V) := ho.preimage continuous_fst
  have hq : ContDiffOn ℝ 1 q (L ⁻¹' V) := fun x hx =>
    (((hV hx).1.comp analyticAt_fst).contDiffAt).contDiffWithinAt
  have hz := measure_image_critical_hypersurface μ hd hu
    (show ContDiffOn ℝ 1 L (L ⁻¹' V) from contDiff_fst.contDiffOn) hq
  refine ⟨V,ho.mem_nhds hv,measure_mono_null ?_ hz⟩
  rintro x ⟨hx,h₀⟩
  let z : Rows E Unit := (x,0)
  have hc : DifferentiableAt ℝ q z :=
    ((hq.contDiffAt (hu.mem_nhds (show z ∈ L ⁻¹' V from hx))).differentiableAt one_ne_zero)
  refine ⟨z,⟨hx,h₀,?_,?_⟩,rfl⟩
  · intro hm
    have hh := hc.hasFDerivAt.comp (f := fun y : E => (y,(0 : Unit → ℝ))) x
      (hasFDerivAt_prodMk_left x (0 : Unit → ℝ))
    apply (hV hx).2
    exact hh.fderiv.trans (by rw [hm]; rfl)
  · exact erased_kernel (differentiableAt_fst.prodMk hc) () (fun _ => rfl)

end CQL.Critical
