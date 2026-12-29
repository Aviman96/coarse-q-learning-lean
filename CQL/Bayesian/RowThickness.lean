module

public import CQL.Bayesian.StickVolume

/-!
# A uniform small-ball estimate on the closed simplex

The constant depends on the fixed positive shapes and the law alone.
It is uniform over all centers and all radii between zero and one.
-/

@[expose] public section
noncomputable section
namespace CQL.Bayesian.Thickness
open MeasureTheory Set
variable {Y : Type*} [DecidableEq Y] [Fintype Y] {s : Finset Y}
    {a : Y → ℝ} {μ : Measure (Y → ℝ)}

theorem row_thickness (ha : ∀ j, 0 < a j) (h : Dirichlet a s μ) :
    Thick a s μ := by
  induction h with
  | point i =>
    refine ⟨1,one_pos,?_⟩
    intro q hq r hr hr'
    have hqi : q i = 1 := by simpa [massOn] using hq.2
    have hm : Pi.single i (1:ℝ) ∈ region {i} q r := by
      intro j hj
      obtain rfl := Finset.mem_singleton.mp hj
      simpa [hqi] using hr
    rw [measureReal_def,Measure.dirac_apply' _ (measurable_region _ _ _),
      indicator_of_mem hm, Pi.one_apply, ENNReal.toReal_one, one_mul]
    exact Real.rpow_le_one hr.le hr' (degree_nonneg _ (Finset.singleton_nonempty _))
  | insert i hi hs h ih => exact ih.insert hi hs ha h

end CQL.Bayesian.Thickness
