module

public import CQL.Critical.Compare
public import CQL.Critical.Separation
public import CQL.Critical.Coincidence

/-!
# Projection of critical coincidences

Localize in parameter and both state variables. The two inverse
charts account for every nearby pair. Their heights have nonzero
difference differential at the center, so the projection of all
nearby coincidences is null. Second countability gives one null set
valid simultaneously for all pairs.
-/

@[expose] public section
noncomputable section
namespace CQL.Critical
open CQL.Folds Set Filter MeasureTheory
open scoped Topology
variable {S : Type*} [Fintype S] [DecidableEq S] {H : MenuSupport S} {i j : S}

def Collision (T : ReducedTree S) (z : Action S × Plane S × Plane S) : Prop :=
  Good (residual (evaluate T) z.1.1 z.1.2) ∧ Pivots T z.1 ∧
  CriticalPoint (evaluate T) z.1 z.2.1 ∧ CriticalPoint (evaluate T) z.1 z.2.2 ∧
  z.2.1.2 = z.2.2.2 ∧ z.2.1 ≠ z.2.2

theorem collision_null (T : ReducedTree S) (μ : Measure (Action S))
    [μ.IsAddHaarMeasure] : μ (Prod.fst '' {z | Collision T z}) = 0 := by
  let Z := {z | Collision T z}
  let L : Action S × Plane S × Plane S → Action S := Prod.fst
  refine measure_null_of_locally_null (μ := OuterMeasure.comap L μ.toOuterMeasure) Z ?_
  rintro ⟨p,x,y⟩ ⟨hj,hp,hx,hy,hb,hn⟩
  obtain ⟨f,hf⟩ := hx.section_exists (analytic_evaluate T) (hj x hx.root hx.singular)
  obtain ⟨k,hk⟩ := hy.section_exists (analytic_evaluate T) (hj y hy.root hy.singular)
  have he := hf.transverse hk hj hp hb hn
  obtain ⟨V,hV,h₀⟩ := regular_local_null μ
    (show AnalyticAt ℝ (level f - level k) p from hf.level.sub hk.level) he
  let C := {q | q ∈ V ∧ (level f - level k) q = 0}
  let a : Action S × Plane S × Plane S → Action S × Plane S := fun z => (z.1,z.2.1)
  let b : Action S × Plane S × Plane S → Action S × Plane S := fun z => (z.1,z.2.2)
  have ha : Continuous a := continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have hb' : Continuous b := continuous_fst.prodMk (continuous_snd.comp continuous_snd)
  have hL : Continuous L := continuous_fst
  have ha' := (ha.continuousAt (x := (p,x,y))).eventually hf.covers
  have hb'' := (hb'.continuousAt (x := (p,x,y))).eventually hk.covers
  have hV' : L ⁻¹' V ∈ 𝓝 (p,x,y) := hL.continuousAt.preimage_mem_nhds hV
  refine ⟨L ⁻¹' C,?_,?_⟩
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hV',
      mem_nhdsWithin_of_mem_nhds ha',mem_nhdsWithin_of_mem_nhds hb''] with z hz hv h₁ h₂
    obtain ⟨_,_,hu,hw,hh,_⟩ := hz
    refine ⟨hv,?_⟩
    exact sub_eq_zero.mpr ((congrArg Prod.snd (h₁ hu)).trans
      (hh.trans (congrArg Prod.snd (h₂ hw)).symm))
  · change μ (L '' (L ⁻¹' C)) = 0
    exact measure_mono_null (image_preimage_subset L C) h₀

theorem separated_action {T : ReducedTree S} (hc : HighSingleton.Connected T)
    (hg : Depends T) (μ : Measure (Action S)) [μ.IsAddHaarMeasure] :
    ∀ᵐ p ∂μ, (∀ i, 0 < p.2 i) → Separated (equation (changePayoff T p.1 p.2)) := by
  have hz : ∀ᵐ p ∂μ, p ∉ Prod.fst '' {z | Collision T z} := by
    simpa only [ae_iff,not_not,Set.ofPred_mem_eq] using collision_null T μ
  filter_upwards [good_scale (analytic_evaluate T) μ,pivots_ae hc hg μ,hz] with p hj hp hn
  intro hl
  rw [equation_act]
  intro x y hu hdu hw hdw he
  by_contra hne
  exact hn ⟨(p,x,y),⟨hj,hp hl,⟨hu,hdu⟩,⟨hw,hdw⟩,he,hne⟩,rfl⟩

end CQL.Critical
