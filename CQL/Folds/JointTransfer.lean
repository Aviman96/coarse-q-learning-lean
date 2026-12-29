module

public import CQL.Folds.PayoffTransfer

/-!
# Genericity for the full relative parameter space

A single comeager set of full affine measure on each support works
for the whole real sensitivity family. The omitted menu mass may be
chosen arbitrarily, also when the simplex is zero dimensional.
-/

@[expose] public section
noncomputable section
namespace CQL.Folds
open Set MeasureTheory
variable {S : Type*} [Fintype S] [DecidableEq S] (H : MenuSupport S)

theorem good_residual : goodSet H ∈ _root_.residual (Parameters H) := by
  apply residual_of_dense_Gδ (good_isGδ H)
  intro p
  let m := (parametersHomeomorphProd H p).1
  have hd : Dense (fixed m) := Measure.dense_of_ae (fixed_ae m volume)
  exact (table_continuous m).continuousWithinAt.mem_closure (hd p.payoff) (fun _ h => h)

theorem good_null (base : Menu H) :
    volume (parameterCoordinates base '' (goodSet H)ᶜ) = 0 := by
  let : MeasurableSpace (Parameters H) := borel (Parameters H)
  let : BorelSpace (Parameters H) := ⟨rfl⟩
  have em : Topology.IsOpenEmbedding (parameterCoordinates base) :=
    (isOpen_parameterChartDomain H).isOpenEmbedding_subtypeVal.comp
      (parameterChart base).isOpenEmbedding
  change (volume.prod volume) (parameterCoordinates base '' (goodSet H)ᶜ) = 0
  refine Measure.measure_prod_null_of_ae_null
    (em.measurableEmbedding.measurableSet_image' (good_isGδ H).measurableSet.compl)
    (.of_forall ?_)
  intro z
  by_cases hz : z ∈ simplexChartDomain (Menu H)
  · let m := (simplexChart base).symm ⟨z,hz⟩
    have e (π : Incidence H → ℝ) : parameterCoordinates base (table m π) = (z,π) := by
      change ((simplexChart base m).val,π) = _
      simp [m]
    refine measure_mono_null (t := (fixed m)ᶜ) ?_ (ae_iff.mp (fixed_ae m volume))
    rintro π ⟨p,hp,he⟩
    have ex : p = table m π := em.injective (he.trans (e π).symm)
    subst p
    exact hp
  · have he : Prod.mk z ⁻¹' (parameterCoordinates base '' (goodSet H)ᶜ) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro π ⟨p,_,e⟩
      have hh : (simplexChart base (parametersHomeomorphProd H p).1).val = z :=
        congrArg Prod.fst e
      exact hz (hh ▸ (simplexChart base (parametersHomeomorphProd H p).1).property)
    change volume (Prod.mk z ⁻¹' (parameterCoordinates base '' (goodSet H)ᶜ)) = 0
    rw [he,measure_empty]

theorem generic_equation : Generically (fun p : Parameters H => Good (equation ⟨H,p⟩)) := by
  obtain ⟨ω,hω⟩ := H.support_ne
  exact ⟨goodSet H,good_residual H,⟨⟨ω,hω⟩,good_null H _⟩,fun _ hp => hp⟩

end CQL.Folds
