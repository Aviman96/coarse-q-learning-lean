module

public import CQL.Critical.Conull

/-!
# Joint transfer of separation

The mass chart omits an arbitrary supported menu. Every fiber is
conull for the given positive menu vector, including a zero-dimensional
simplex, and the full test is a countable intersection of open sets.
-/

@[expose] public section
noncomputable section
namespace CQL.Critical
open CQL.Folds Set Filter MeasureTheory
open scoped Topology
variable {S : Type*} [Fintype S] [DecidableEq S] {H : MenuSupport S} {i j : S}

theorem separated_residual (hc : GraphConnected H) : separatedSet H ∈ _root_.residual (Parameters H) := by
  apply residual_of_dense_Gδ (separated_isGδ H)
  intro p
  let m := (parametersHomeomorphProd H p).1
  have hd : Dense (sectionSet m) := Measure.dense_of_ae (section_ae hc m volume)
  exact (table_continuous m).continuousWithinAt.mem_closure (hd p.payoff) (fun _ h => h)

theorem separated_null (hc : GraphConnected H) (base : Menu H) :
    volume (parameterCoordinates base '' (separatedSet H)ᶜ) = 0 := by
  let : MeasurableSpace (Parameters H) := borel (Parameters H)
  let : BorelSpace (Parameters H) := ⟨rfl⟩
  have em : Topology.IsOpenEmbedding (parameterCoordinates base) :=
    (isOpen_parameterChartDomain H).isOpenEmbedding_subtypeVal.comp
      (parameterChart base).isOpenEmbedding
  change (volume.prod volume) (parameterCoordinates base '' (separatedSet H)ᶜ) = 0
  refine Measure.measure_prod_null_of_ae_null
    (em.measurableEmbedding.measurableSet_image' (separated_isGδ H).measurableSet.compl)
    (.of_forall ?_)
  intro z
  by_cases hz : z ∈ simplexChartDomain (Menu H)
  · let m := (simplexChart base).symm ⟨z,hz⟩
    have e (π : Incidence H → ℝ) : parameterCoordinates base (table m π) = (z,π) := by
      change ((simplexChart base m).val,π) = _
      simp [m]
    refine measure_mono_null (t := (sectionSet m)ᶜ) ?_ (ae_iff.mp (section_ae hc m volume))
    rintro π ⟨p,hp,he⟩
    have ex : p = table m π := em.injective (he.trans (e π).symm)
    subst p
    exact hp
  · have he : Prod.mk z ⁻¹' (parameterCoordinates base '' (separatedSet H)ᶜ) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro π ⟨p,_,e⟩
      have hh : (simplexChart base (parametersHomeomorphProd H p).1).val = z :=
        congrArg Prod.fst e
      exact hz (hh ▸ (simplexChart base (parametersHomeomorphProd H p).1).property)
    change volume (Prod.mk z ⁻¹' (parameterCoordinates base '' (separatedSet H)ᶜ)) = 0
    rw [he,measure_empty]

theorem generic_separated (hc : GraphConnected H) :
    Generically (fun p : Parameters H => Separated (equation ⟨H,p⟩)) := by
  obtain ⟨ω,hω⟩ := H.support_ne
  exact ⟨separatedSet H,separated_residual hc,
    ⟨⟨ω,hω⟩,separated_null hc _⟩,fun _ hp => hp⟩

end CQL.Critical
