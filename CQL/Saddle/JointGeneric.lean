module

public import CQL.Saddle.Residual
public import CQL.Critical.GenericCritical

/-!
# The spectral test on joint parameter space

Full measure holds in affine coordinates for every omitted menu. The
dense Gδ is simultaneous on the whole real parameter line.
-/

@[expose] public section
noncomputable section
namespace CQL.Saddle
open CQL.Folds CQL.Critical Set Filter MeasureTheory
open scoped Topology
variable {S : Type*} [Fintype S] [DecidableEq S] {H : MenuSupport S} {T : ReducedTree S}

theorem safe_residual (H : MenuSupport S) : safeSet H ∈ _root_.residual (Parameters H) := by
  apply residual_of_dense_Gδ (safe_isGδ H)
  intro p
  let m := (parametersHomeomorphProd H p).1
  have hd : Dense (safeSection m) := Measure.dense_of_ae (safeSection_ae m volume)
  exact (table_continuous m).continuousWithinAt.mem_closure (hd p.payoff) (fun _ h => h)

theorem safe_null (H : MenuSupport S) (base : Menu H) :
    volume (parameterCoordinates base '' (safeSet H)ᶜ) = 0 := by
  let : MeasurableSpace (Parameters H) := borel (Parameters H)
  let : BorelSpace (Parameters H) := ⟨rfl⟩
  have em : Topology.IsOpenEmbedding (parameterCoordinates base) :=
    (isOpen_parameterChartDomain H).isOpenEmbedding_subtypeVal.comp
      (parameterChart base).isOpenEmbedding
  change (volume.prod volume) (parameterCoordinates base '' (safeSet H)ᶜ) = 0
  refine Measure.measure_prod_null_of_ae_null
    (em.measurableEmbedding.measurableSet_image' (safe_isGδ H).measurableSet.compl)
    (.of_forall ?_)
  intro z
  by_cases hz : z ∈ simplexChartDomain (Menu H)
  · let m := (simplexChart base).symm ⟨z,hz⟩
    have e (π : Incidence H → ℝ) : parameterCoordinates base (table m π) = (z,π) := by
      change ((simplexChart base m).val,π) = _
      simp [m]
    refine measure_mono_null (t := (safeSection m)ᶜ) ?_ (ae_iff.mp (safeSection_ae m volume))
    rintro π ⟨p,hp,he⟩
    have ex : p = table m π := em.injective (he.trans (e π).symm)
    subst p
    exact hp
  · have he : Prod.mk z ⁻¹' (parameterCoordinates base '' (safeSet H)ᶜ) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro π ⟨p,_,e⟩
      have hh : (simplexChart base (parametersHomeomorphProd H p).1).val = z :=
        congrArg Prod.fst e
      exact hz (hh ▸ (simplexChart base (parametersHomeomorphProd H p).1).property)
    change volume (Prod.mk z ⁻¹' (parameterCoordinates base '' (safeSet H)ᶜ)) = 0
    rw [he,measure_empty]

theorem generic_passes (H : MenuSupport S) :
    Generically (fun p : Parameters H => Passes (equation ⟨H,p⟩)) := by
  obtain ⟨ω,hω⟩ := H.support_ne
  exact ⟨safeSet H,safe_residual H,
    ⟨⟨ω,hω⟩,safe_null H _⟩,fun _ hp => hp⟩

end CQL.Saddle
