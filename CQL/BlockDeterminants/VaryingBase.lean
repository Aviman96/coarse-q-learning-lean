module

public import CQL.BlockDeterminants.Projection
public import CQL.Folds.Reconstruction
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Varying the base in the dimension argument

The base and all free coordinates except one have the dimension of
parameter space. On the first nonzero face obtained by clearing
coordinates, the separate affinity of the determinant gives a smooth
formula restoring a deleted coordinate. The point need not be regular.
Sigma compactness ensures measurable projections, so no measurable
selection of polynomial identities over the base is needed.
-/

@[expose] public section
noncomputable section
namespace CQL.BlockDeterminants
open Folds Set MeasureTheory Module Function

theorem sigma_compl {X : Type*} [TopologicalSpace X] [T2Space X] {s : Set X}
    (hs : IsSigmaCompact s) : IsGδ sᶜ := by
  obtain ⟨K,hK,rfl⟩ := hs
  rw [compl_iUnion]
  exact IsGδ.iInter_of_isOpen fun n => (hK n).isClosed.isOpen_compl

section Transport
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]

theorem smooth_image_null (μ : Measure E) [μ.IsAddHaarMeasure] (ν : Measure F)
    [ν.IsAddHaarMeasure] {s : Set E} {f : E → F} (hd : finrank ℝ E = finrank ℝ F)
    (hf : DifferentiableOn ℝ f s) (hs : μ s = 0) : ν (f '' s) = 0 := by
  let e : E ≃L[ℝ] F := ContinuousLinearEquiv.ofFinrankEq hd
  have := e.symm.isAddHaarMeasure_map ν
  have hm := Measure.absolutelyContinuous_isAddHaarMeasure (ν.map e.symm) μ
  have h := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero μ
    (e.symm.differentiable.comp_differentiableOn hf) hs
  apply measure_mono_null _ (Measure.preimage_null_of_map_null
    e.symm.continuous.measurable.aemeasurable (hm h))
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨x,hx,rfl⟩

end Transport

section Eliminate
variable {W I : Type*} [Fintype I] [DecidableEq I]

abbrev Shadow (W : Type*) (i : I) := W × ({j // j ≠ i} → ℝ)

def project (i : I) (x : Rows W I) : Shadow W i := (x.1,forget i x.2)
def insertZero (i : I) (y : Shadow W i) : Rows W I :=
  (y.1,fun j => if h : j = i then 0 else y.2 ⟨j,h⟩)

omit [Fintype I] in
theorem insert_project (i : I) (x : Rows W I) :
    insertZero i (project i x) = write x i 0 := by
  refine Prod.ext rfl (funext fun j => ?_)
  by_cases h : j = i <;> simp [insertZero,project,write,forget,h]

theorem exists_face {D : Rows W I → ℝ} {x : Rows W I} (h₀ : D (x.1,0) ≠ 0)
    (hz : D x = 0) : ∃ s : Finset I, Face D s x ∧ s.Nonempty := by
  let B := Finset.univ.filter (fun s : Finset I => D (wipe s x) ≠ 0)
  have he : B.Nonempty := ⟨Finset.univ,by simp [B,wipe_all,h₀]⟩
  obtain ⟨s,hs,hm⟩ := Finset.exists_min_image B Finset.card he
  have ha := (Finset.mem_filter.mp hs).2
  refine ⟨s,⟨ha,?_⟩,Finset.nonempty_iff_ne_empty.mpr ?_⟩
  · intro i hi
    by_contra hn
    exact (Finset.card_erase_lt_of_mem hi).not_ge
      (hm _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩))
  · rintro rfl
    exact ha ((congrArg D (wipe_empty x)).trans hz)

variable [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

omit [FiniteDimensional ℝ W] in
theorem insert_smooth (i : I) : ContDiff ℝ 1 (insertZero (W := W) i) := by
  refine contDiff_fst.prodMk (contDiff_pi.mpr fun j => ?_)
  change ContDiff ℝ 1 (fun y : Shadow W i => if h : j = i then 0 else y.2 ⟨j,h⟩)
  by_cases h : j = i
  · simp only [dite_eq_left h]
    exact contDiff_const
  simp only [dite_eq_right h]
  exact (contDiff_apply ℝ (fun _ : {k // k ≠ i} => ℝ) ⟨j,h⟩).comp contDiff_snd

variable [MeasureSpace W] [BorelSpace W] [hv : (volume : Measure W).IsAddHaarMeasure]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] {D : Rows W I → ℝ} {L : Rows W I → F}

include hv in
theorem varying_base_null (ν : Measure F) [ν.IsAddHaarMeasure]
    (hd : finrank ℝ (Rows W I) = finrank ℝ F + 1)
    (ha : Separate D) (hc : ContDiff ℝ 1 D) (h₀ : ∀ w, D (w,0) ≠ 0)
    (hl : Differentiable ℝ L) {B : Set (Rows W I)} (hb : IsSigmaCompact B)
    (hz : ∀ x ∈ B, D x = 0)
    (hn : ∀ᵐ w : W, ∀ i, volume (forget i '' (Prod.mk w ⁻¹' B)) = 0) :
    ν (L '' B) = 0 := by
  have hproj (i : I) : volume (project i '' B) = 0 := by
    have hc' : Continuous (project (W := W) i) :=
      continuous_fst.prodMk (continuous_pi fun j => (continuous_apply j.val).comp continuous_snd)
    change (volume.prod volume) (project i '' B) = 0
    refine Measure.measure_prod_null_of_ae_null
      (by simpa only [compl_compl] using (sigma_compl (hb.image hc')).measurableSet.compl) ?_
    filter_upwards [hn] with w hw
    refine measure_mono_null ?_ (hw i)
    rintro y ⟨⟨z,x⟩,hx,he⟩
    have e : z = w := congrArg Prod.fst he
    subst z
    exact ⟨x,hx,congrArg Prod.snd he⟩
  let U (s : Finset I) (i : I) :=
    (project i '' B) ∩ (insertZero i ⁻¹' patch D s i i)
  let G (s : Finset I) (i : I) := L ∘ restore D s i i ∘ insertZero i
  have hnull (s : Finset I) (i : I) : ν (G s i '' U s i) = 0 := by
    have : (volume : Measure (Shadow W i)).IsAddHaarMeasure := by
      rw [Measure.volume_eq_prod]
      infer_instance
    have hf : finrank ℝ (Shadow W i) = finrank ℝ F := by
      have hi : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨i⟩
      simp only [Rows,Shadow,finrank_prod,finrank_fintype_fun_eq_card,
        Fintype.card_subtype_compl (· = i),Fintype.card_subtype_eq] at hd ⊢
      omega
    refine smooth_image_null volume ν hf ?_ (measure_mono_null inter_subset_left (hproj i))
    exact hl.comp_differentiableOn
      (((restore_smooth hc s i i).differentiableOn one_ne_zero).comp
        ((insert_smooth i).differentiable one_ne_zero).differentiableOn (fun _ hx => hx.2))
  refine measure_mono_null ?_
    (measure_iUnion_null fun s => measure_iUnion_null (hnull s))
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨s,hs,i,hi⟩ := exists_face (h₀ x.1) (hz x hx)
  obtain ⟨hp,he⟩ := hs.restore ha hi hi
  refine mem_iUnion.mpr ⟨s,mem_iUnion.mpr ⟨i,project i x,⟨⟨x,hx,rfl⟩,?_⟩,?_⟩⟩
  · rw [mem_preimage,insert_project,patch_write hi]
    exact hp
  · rw [show G s i (project i x) = L (restore D s i i (insertZero i (project i x))) from rfl,
      insert_project,restore_write_left hi,he]

end Eliminate
end CQL.BlockDeterminants
