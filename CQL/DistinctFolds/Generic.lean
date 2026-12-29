module

public import CQL.DistinctFolds.Restriction

/-!
# Simultaneous genericity on the full tree and its normalized components

The good set is the same at every singular point and level. Its
section is comeager and conull for *each* fixed positive mass vector.
For the joint conclusion, integrate in any omitted-menu chart. The
argument also applies to the zero-dimensional probability simplex.
-/

@[expose] public section
noncomputable section
namespace CQL.DistinctFolds
open Folds Set MeasureTheory
variable {S : Type*} [Fintype S] [DecidableEq S] {H : MenuSupport S}

theorem simultaneous_null (base : Menu H) :
    volume (parameterCoordinates base '' (simultaneousSet H)ᶜ) = 0 := by
  let : MeasurableSpace (Parameters H) := borel (Parameters H)
  let : BorelSpace (Parameters H) := ⟨rfl⟩
  have em : Topology.IsOpenEmbedding (parameterCoordinates base) :=
    (isOpen_parameterChartDomain H).isOpenEmbedding_subtypeVal.comp
      (parameterChart base).isOpenEmbedding
  change (volume.prod volume) (parameterCoordinates base '' (simultaneousSet H)ᶜ) = 0
  refine Measure.measure_prod_null_of_ae_null
    (em.measurableEmbedding.measurableSet_image' (simultaneous_isGδ H).measurableSet.compl)
    (.of_forall ?_)
  intro z
  by_cases hz : z ∈ simplexChartDomain (Menu H)
  · let m := (simplexChart base).symm ⟨z,hz⟩
    have e (π : Incidence H → ℝ) : parameterCoordinates base (table m π) = (z,π) := by
      change ((simplexChart base m).val,π) = _
      simp [m]
    refine measure_mono_null ?_ (ae_iff.mp (simultaneous_ae m))
    rintro π ⟨p,hp,he⟩
    have ex : p = table m π := em.injective (he.trans (e π).symm)
    subst p
    exact hp
  have he : Prod.mk z ⁻¹' (parameterCoordinates base '' (simultaneousSet H)ᶜ) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro π ⟨p,_,e⟩
    have hh : (simplexChart base (parametersHomeomorphProd H p).1).val = z :=
      congrArg Prod.fst e
    exact hz (hh ▸ (simplexChart base (parametersHomeomorphProd H p).1).property)
  change volume (Prod.mk z ⁻¹' (parameterCoordinates base '' (simultaneousSet H)ᶜ)) = 0
  rw [he,measure_empty]

theorem fixed_tests (m : PositiveSimplex (Menu H)) :
    ∃ U ∈ _root_.residual (Incidence H → ℝ), volume Uᶜ = 0 ∧
      ∀ π ∈ U, AllTests ⟨H,table m π⟩ :=
  ⟨table m ⁻¹' simultaneousSet H,residual_of_dense_Gδ
    ((simultaneous_isGδ H).preimage (table_continuous m))
    (Measure.dense_of_ae (simultaneous_ae m)),ae_iff.mp (simultaneous_ae m),
    fun _ h => allTests_of_mem h⟩

theorem joint_tests (H : MenuSupport S) :
    Generically (fun p : Parameters H => AllTests ⟨H,p⟩) := by
  obtain ⟨base⟩ := H.nonempty_menu
  refine ⟨simultaneousSet H,residual_of_dense_Gδ (simultaneous_isGδ H) ?_,
    ⟨base,simultaneous_null base⟩,fun _ h => allTests_of_mem h⟩
  intro p
  let m := (parametersHomeomorphProd H p).1
  have hd : Dense (table m ⁻¹' simultaneousSet H) := Measure.dense_of_ae (simultaneous_ae m)
  exact (table_continuous m).continuousWithinAt.mem_closure (hd p.payoff) fun _ hx => hx

end CQL.DistinctFolds
