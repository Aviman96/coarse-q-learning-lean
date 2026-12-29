module

public import CQL.Folds.Directions

/-!
# The projected singular locus is null

The cover uses finitely many faces and two distinct entries of each
minimal face. It does not impose transversality at any particular zero.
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

def criticalImage {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (U : Set E) (L : E → F) (h : E → ℝ) : Set F :=
  L '' {x | x ∈ U ∧ h x = 0 ∧ fderiv ℝ h x ≠ 0 ∧
    ¬ Injective (fderiv ℝ (fun y => (L y,h y)) x)}

omit [FiniteDimensional ℝ W] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem Face.criticalImage_mem {s : Finset ι} {x : Rows W ι} (h : Face D s x)
    (ha : Separate D) (hd : ContDiff ℝ 1 D) (hl : ContDiff ℝ 1 L)
    {i j : ι} (hi : i ∈ s) (hj : j ∈ s) (hne : j ≠ i) :
    L x ∈ criticalImage (patch D s i j) (L ∘ CQL.Folds.restore D s i j) (coord i) := by
  obtain ⟨hp,he⟩ := h.restore ha hi hj
  have hp' := (patch_write hi 0).mpr hp
  refine ⟨write x i 0,⟨hp',?_,coord_submersion _ _,restored_singular hp' hd hl hj hne⟩,?_⟩
  · simp [coord,write]
  · rw [comp_apply,restore_write_left hi,he]

theorem singular_image_null (μ : Measure F) [μ.IsAddHaarMeasure]
    (hf : finrank ℝ (Rows W ι) = finrank ℝ F + 1)
    (ha : Separate D) (h0 : ∀ w, D (w,0) ≠ 0)
    (hd : ContDiff ℝ 1 D) (hl : ContDiff ℝ 1 L) :
    μ (L '' {x | D x = 0 ∧ fderiv ℝ D x = 0}) = 0 := by
  let V (s : Finset ι) (i j : ι) :=
    criticalImage (patch D s i j) (L ∘ restore D s i j) (coord i)
  have he (s : Finset ι) (i j : ι) : μ (V s i j) = 0 := by
    have hc : ContDiffOn ℝ 1 (L ∘ restore D s i j) (patch D s i j) :=
      hl.comp_contDiffOn (restore_smooth hd s i j)
    exact measure_image_critical_hypersurface μ hf (patch_open hd s i j) hc
      (coord_smooth i).contDiffOn
  have hz : μ (⋃ s, ⋃ i, ⋃ j, V s i j) = 0 := measure_iUnion_null fun s =>
    measure_iUnion_null fun i => measure_iUnion_null (he s i)
  refine measure_mono_null ?_ hz
  rintro y ⟨x,⟨hx,hx'⟩,rfl⟩
  obtain ⟨s,hs,i,hi,j,hj,hne⟩ := ha.minimal (hd.differentiable one_ne_zero x) (h0 _) hx hx'
  exact mem_iUnion.mpr ⟨s,mem_iUnion.mpr ⟨i,mem_iUnion.mpr
    ⟨j,hs.criticalImage_mem ha hd hl hi hj hne⟩⟩⟩

end CQL.Folds
