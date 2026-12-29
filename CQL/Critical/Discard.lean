module

public import CQL.Critical.Reinsert

/-!
# Some principal cofactor survives generically

If every one-row reset is still singular, a minimal nonsingular reset
requires two distinct entries. The previously proved two-entry
reconstruction then places the projection inside a finite union of
null sets of critical values.
-/

@[expose] public section
noncomputable section
namespace CQL.Critical
open CQL.Folds Function Set Filter MeasureTheory Module
open scoped Topology
variable {W ι F : Type*} [DecidableEq ι] [Fintype ι]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ W] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    {D q : Rows W ι → ℝ} {L : Rows W ι → F} {i j : ι}

omit [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] in
theorem two_face {x : Rows W ι}
    (h0 : D (x.1,0) ≠ 0)
    (hz : D x = 0) (hc : ∀ i, D (write x i 0) = 0) :
    ∃ s : Finset ι, Face D s x ∧ ∃ i ∈ s, ∃ j ∈ s, j ≠ i := by
  let S := Finset.univ.filter (fun s : Finset ι => D (wipe s x) ≠ 0)
  have he : S.Nonempty := ⟨Finset.univ,by simp [S,wipe_all,h0]⟩
  obtain ⟨s,hs,hm⟩ := Finset.exists_min_image S Finset.card he
  have ha := (Finset.mem_filter.mp hs).2
  refine ⟨s,⟨ha,?_⟩,?_⟩
  · intro i hi
    by_contra hn
    exact (Finset.card_erase_lt_of_mem hi).not_ge
      (hm _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩))
  · have hn : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by
      rintro rfl
      exact ha ((congrArg D (wipe_empty x)).trans hz))
    obtain ⟨i,hi⟩ := hn
    refine ⟨i,hi,?_⟩
    by_contra! hh
    have hu : s = {i} := by
      ext j
      rw [Finset.mem_singleton]
      exact ⟨hh j,fun hji => hji.symm ▸ hi⟩
    exact ha (by rw [hu,wipe_singleton,hc])

theorem vanishing_resets (μ : Measure F) [μ.IsAddHaarMeasure]
    (hf : finrank ℝ (Rows W ι) = finrank ℝ F + 1)
    (ha : Separate D) (h0 : ∀ w, D (w,0) ≠ 0)
    (hd : ContDiff ℝ 1 D) (hl : ContDiff ℝ 1 L) :
    μ (L '' {x | D x = 0 ∧ ∀ i, D (write x i 0) = 0}) = 0 := by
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
  obtain ⟨s,hs,i,hi,j,hj,hne⟩ := two_face (h0 _) hx hx'
  exact mem_iUnion.mpr ⟨s,mem_iUnion.mpr ⟨i,mem_iUnion.mpr
    ⟨j,hs.criticalImage_mem ha hd hl hi hj hne⟩⟩⟩

end CQL.Critical
