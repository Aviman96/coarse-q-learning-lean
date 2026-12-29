module

public import CQL.Saddle.GenericSpectrum
public import CQL.Saddle.Enlargement

/-!
# Saddle-node conditions in the normalized valuation dynamics

The real extension of the field agrees with the actual field at
every nonnegative sensitivity. The functional from the inverse
chart is divided by its action on the parameter column, so the
scalar second derivative is exactly minus the height acceleration.
-/

@[expose] public section
noncomputable section
namespace CQL.Saddle
open CQL.Folds CQL.Critical Set Filter MeasureTheory
open scoped Topology
variable {S : Type*} [Fintype S] [DecidableEq S] {H : MenuSupport S} {T : ReducedTree S}
open Regularity
open scoped ContDiff
variable {β : Sensitivity} {v : Valuation S}

def normalized (T : ReducedTree S) : Plane S → Valuation S := -equation T

theorem normalized_eq (T : ReducedTree S) (β : Sensitivity) :
    (fun w => normalized T (w,(β:ℝ))) = normalizedDrift T β := by
  funext w
  simp [normalized,equation,evaluate_at,normalizedDrift]

theorem normalized_smooth (T : ReducedTree S) (p : Plane S) :
    ContDiffAt ℝ ∞ (normalized T) p :=
  (analytic_equation T p).contDiffAt.neg

theorem normalized_horizontal (T : ReducedTree S) (β : Sensitivity) (v : Valuation S) :
    horizontal (normalized T) (v,(β:ℝ)) = normalizedJacobian T β v := by
  rw [horizontal_eq ((normalized_smooth T _).differentiableAt (by simp))]
  change (fderiv ℝ (fun w => normalized T (w,(β:ℝ))) v).toLinearMap = _
  rw [normalized_eq,fderiv_normalizedDrift_eq_normalizedJacobian]

theorem chart_velocity {g x} (c : IsCramerChart (equation T) (v,(β:ℝ)) g x) :
    deriv x 0 = ((deriv x 0).1,0) ∧ (deriv x 0).1 ≠ 0 := by
  have e : (deriv x 0).2 = 0 :=
    (height_slope c.analytic.differentiableAt).symm.trans c.deriv_zero
  exact ⟨Prod.ext rfl e,fun h => c.tangent_ne.self_of_nhds (Prod.ext h e)⟩

theorem normalized_tests {g x} (c : IsCramerChart (equation T) (v,(β:ℝ)) g x) :
    Tests (normalized T) (v,(β:ℝ)) (deriv x 0).1 (-inverseRow g) ∧
    (-inverseRow g) (quadratic (normalized T) (v,(β:ℝ)) (deriv x 0).1) =
      -(1 / foldJacobian (equation T) (v,(β:ℝ))) := by
  have he : ∀ᶠ t in 𝓝 0, normalized T (x t) = 0 := by
    filter_upwards [c.equations] with t ht
    simp [normalized,ht.1]
  rw [← c.second.deriv,height_accel c.analytic.contDiffAt]
  exact curve_tests (normalized_smooth T _) c.analytic.contDiffAt c.at_zero he
    (chart_velocity c).1 (chart_velocity c).2 (chart_accel c)
    (negative_row c (analytic_equation T _))

theorem SpectralGraph.normalized_node (h : SpectralGraph T)
    (hv : IsSVE T β v) (hs : ¬ RegularAt T β v) :
    SaddleNode (CQL.Saddle.normalized T) (v,(β:ℝ)) := by
  obtain ⟨⟨g,x,c⟩,_⟩ := h.graph.1.fold _ _ hv hs
  refine ⟨normalized_smooth T _,?_,?_,(deriv x 0).1,-inverseRow g,(normalized_tests c).1⟩
  · simp [CQL.Saddle.normalized,(equation_iff T β v).mpr hv]
  rw [normalized_horizontal]
  exact h.normalized hv hs

end CQL.Saddle
