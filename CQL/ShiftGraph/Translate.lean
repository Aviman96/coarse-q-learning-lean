module

public import CQL.Critical.GenericCritical
public import Mathlib.Topology.Baire.BaireMeasurable

/-!
# Rational translates of a common generic set

For a fixed direction and fixed menu probabilities, the exceptional
baselines at each rational translation remain meager and null. Work
in the actual incidence space with its Euclidean Lebesgue measure.
-/

@[expose] public section
noncomputable section
namespace CQL.ShiftGraph
open CQL.Folds CQL.Critical Set Filter MeasureTheory
open scoped NNReal Topology
variable {S : Type*} [Fintype S] [DecidableEq S] {H : MenuSupport S}
    (m : PositiveSimplex (Menu H)) (π d : Incidence H → ℝ)

def baselineSet : Set (Incidence H → ℝ) :=
  ⋂ q : ℚ, (fun u => u + (q:ℝ) • d) ⁻¹' (fixed m ∩ sectionSet m)

theorem baseline_mem {u : Incidence H → ℝ} (hu : u ∈ baselineSet m d) (q : ℚ) :
    Good (equation ⟨H,table m (u + (q:ℝ) • d)⟩) ∧
    Separated (equation ⟨H,table m (u + (q:ℝ) • d)⟩) :=
  mem_iInter.mp hu q

theorem baseline_residual (hc : GraphConnected H) :
    baselineSet m d ∈ _root_.residual (Incidence H → ℝ) := by
  apply countable_iInter_mem.mpr
  intro q
  let e := Homeomorph.addRight ((q:ℝ) • d)
  have he : Tendsto e (_root_.residual _) (_root_.residual _) :=
    tendsto_residual_of_isOpenMap e.continuous e.isOpenMap
  exact he (inter_mem (fixed_residual m) (section_residual hc m))

theorem baseline_null (hc : GraphConnected H) :
    volume (baselineSet m d)ᶜ = 0 := by
  have he : volume (fixed m ∩ sectionSet m)ᶜ = 0 := by
    rw [compl_inter]
    exact measure_union_null (ae_iff.mp (fixed_ae m volume))
      (ae_iff.mp (section_ae hc m volume))
  rw [baselineSet,compl_iInter]
  refine measure_iUnion_null fun q => ?_
  rw [← preimage_compl,measure_preimage_add_right]
  exact he

end CQL.ShiftGraph
