module

public import CQL.DistinctFolds.Recovery
public import CQL.DistinctFolds.Generic

/-!
# Transverse coincidences in the two parameter charts

December 24, lines 3105–3108. Near each pair of distinct simple folds
passing the cofactor test, all coincidences project into a regular
analytic zero set. Second countability gives a single null exceptional
set. The final two corollaries cover every singular coincidence on a
connected support, including points failing an auxiliary test.
-/

@[expose] public section
noncomputable section
namespace CQL.DistinctFolds
open Folds Critical Regularity Set Filter MeasureTheory
open scoped Topology
variable {S : Type*} [Fintype S] [DecidableEq S] {H : MenuSupport S}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Q : Coordinates H E}

def Clash (Q : Coordinates H E) (z : E × Plane S × Plane S) : Prop :=
  ∃ (p : Parameters H) (β : Sensitivity) (v w : Valuation S),
    Q.read z.1 = data p ∧ z.2.1 = (v,(β:ℝ)) ∧ z.2.2 = (w,(β:ℝ)) ∧
    IsSVE ⟨H,p⟩ β v ∧ ¬ RegularAt ⟨H,p⟩ β v ∧ simple ⟨H,p⟩ β v ∧ Cofactors ⟨H,p⟩ β v ∧
    IsSVE ⟨H,p⟩ β w ∧ ¬ RegularAt ⟨H,p⟩ β w ∧ simple ⟨H,p⟩ β w ∧ Cofactors ⟨H,p⟩ β w ∧
    v ≠ w

theorem Clash.equations {z : E × Plane S × Plane S} (hz : Clash Q z) :
    foldMap (atChart Q z.1) z.2.1 = 0 ∧ foldMap (atChart Q z.1) z.2.2 = 0 ∧
    z.2.1.2 = z.2.2.2 := by
  obtain ⟨p,β,v,w,hq,hx,hy,hv,hs,_,_,hw,ht,_⟩ := hz
  rw [atChart_eq Q hq,hx,hy]
  exact ⟨Prod.ext ((equation_iff _ _ _).mpr hv) (not_ne_iff.mp (mt (state_regular _ _ _).mp hs)),
    Prod.ext ((equation_iff _ _ _).mpr hw) (not_ne_iff.mp (mt (state_regular _ _ _).mp ht)),rfl⟩

theorem clash_null [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (Q : Coordinates H E) (μ : Measure E) [μ.IsAddHaarMeasure] :
    μ (Prod.fst '' {z | Clash Q z}) = 0 := by
  let Z := {z | Clash Q z}
  let L : E × Plane S × Plane S → E := Prod.fst
  refine measure_null_of_locally_null (μ := OuterMeasure.comap L μ.toOuterMeasure) Z ?_
  rintro ⟨q,x,y⟩ ⟨p,β,v,w,hq,hx,hy,hv,hs,hj,hc,hw,ht,hl,hd,hne⟩
  change x = (v,(β:ℝ)) at hx
  change y = (w,(β:ℝ)) at hy
  subst x y
  let x : Plane S := (v,(β:ℝ))
  let y : Plane S := (w,(β:ℝ))
  obtain ⟨f,hf⟩ := branch_exists hq hv hs hj
  obtain ⟨g,hg⟩ := branch_exists hq hw ht hl
  have he := hf.transverse hg hq hv hs hc hw ht hd hne
  have hfa : AnalyticAt ℝ (height f) q := analyticAt_snd.comp hf.analytic
  have hga : AnalyticAt ℝ (height g) q := analyticAt_snd.comp hg.analytic
  obtain ⟨V,hV,h₀⟩ := regular_local_null μ (hfa.sub hga) he
  let C := {u | u ∈ V ∧ (height f - height g) u = 0}
  let a : E × Plane S × Plane S → E × Plane S := fun z => (z.1,z.2.1)
  let b : E × Plane S × Plane S → E × Plane S := fun z => (z.1,z.2.2)
  have ha : Continuous a := continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have hb : Continuous b := continuous_fst.prodMk (continuous_snd.comp continuous_snd)
  have hL : Continuous L := continuous_fst
  have ha' := (ha.continuousAt (x := (q,x,y))).eventually hf.graph
  have hb' := (hb.continuousAt (x := (q,x,y))).eventually hg.graph
  have hV' : L ⁻¹' V ∈ 𝓝 (q,x,y) := hL.continuousAt.preimage_mem_nhds hV
  refine ⟨L ⁻¹' C,?_,?_⟩
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hV',
      mem_nhdsWithin_of_mem_nhds ha',mem_nhdsWithin_of_mem_nhds hb'] with z hz hu h₁ h₂
    obtain ⟨hu₁,hu₂,hh⟩ := Clash.equations hz
    refine ⟨hu,?_⟩
    exact sub_eq_zero.mpr ((congrArg Prod.snd (h₁.mp hu₁)).trans
      (hh.trans (congrArg Prod.snd (h₂.mp hu₂)).symm))
  · change μ (L '' (L ⁻¹' C)) = 0
    exact measure_mono_null (image_preimage_subset L C) h₀

theorem fixed_collision_null (hc : GraphConnected H) (m : PositiveSimplex (Menu H)) :
    volume {π | ¬ DistinctLevels ⟨H,table m π⟩} = 0 := by
  refine measure_mono_null ?_ (ae_iff.mp (simultaneous_ae m))
  exact fun _ h hπ => h ((allTests_of_mem hπ).levels hc)

theorem joint_collision_null (hc : GraphConnected H) (base : Menu H) :
    volume (parameterCoordinates base '' {p | ¬ DistinctLevels ⟨H,p⟩}) = 0 := by
  refine measure_mono_null (image_mono ?_) (simultaneous_null base)
  exact fun _ h hp => h ((allTests_of_mem hp).levels hc)

end CQL.DistinctFolds
