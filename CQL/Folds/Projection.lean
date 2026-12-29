module

public import CQL.Folds.SingularLocus

/-!
# Simultaneous regularity at every projected critical point

The hypersurface argument handles both the regular stratum and the
exceptional faces. Only the single equal-dimensional Sard theorem is
needed.
-/

@[expose] public section
noncomputable section
namespace CQL.Folds
open Function Set Filter MeasureTheory Module
variable {W ι F : Type*} [DecidableEq ι] [Fintype ι]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ W] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    {D : Rows W ι → ℝ} {L : Rows W ι → F}

theorem projection_regular (μ : Measure F) [μ.IsAddHaarMeasure]
    (hf : finrank ℝ (Rows W ι) = finrank ℝ F + 1)
    (ha : Separate D) (h0 : ∀ w, D (w,0) ≠ 0)
    (hd : ContDiff ℝ 1 D) (hl : ContDiff ℝ 1 L) :
    ∀ᵐ y ∂μ, ∀ x, L x = y → D x = 0 →
      Injective (fderiv ℝ (fun z => (L z,D z)) x) := by
  have hs := singular_image_null μ hf ha h0 hd hl
  have hr := measure_image_critical_hypersurface μ hf isOpen_univ hl.contDiffOn hd.contDiffOn
  rw [ae_iff]
  refine measure_mono_null ?_ (measure_union_null hs hr)
  intro y hy
  by_contra hn
  apply hy
  intro x hx hz
  by_contra hi
  by_cases he : fderiv ℝ D x = 0
  · exact hn (Or.inl ⟨x,⟨hz,he⟩,hx⟩)
  exact hn (Or.inr ⟨x,⟨mem_univ _,hz,he,hi⟩,hx⟩)

end CQL.Folds
