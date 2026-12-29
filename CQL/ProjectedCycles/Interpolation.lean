module

public import CQL.StochasticCycle.Physical
public import CQL.Probability.SufficientApproximation
import Mathlib.Tactic.Ring

/-! # The real-time filter is the same in both observed interpolations -/

@[expose] public section
noncomputable section
namespace CQL.Cycling.Robust
open Set Filter Metric
open scoped Topology
variable {θ : Θ} {β : Sensitivity} {K : Set Joint} {Z : ℝ → Joint}
  {q : ℝ × ℝ} {w : Joint} {b : ℝ}
open TableRelabel Probability
variable {S : Type*} [Fintype S] [DecidableEq S] {e : S ≃ Classes}
  {U : ReducedTree S} {y : ℝ → Valuation S × Valuation S}

omit [DecidableEq S] in
theorem state_metric (e : S ≃ Classes) : Isometry (state e) := by
  have hi : Isometry (fun v : Valuation S => v ∘ e.symm) :=
    (IsometryEquiv.piCongrLeft' (Y := fun _ : S => ℝ) e).isometry
  exact hi.prodMap hi

theorem transport_tracking (rel : TableRelabel U θ.tree e)
    (hy : MapsTo y (Ici 0) (jointStateDomain S))
    (h : TracksAllWindows (jointFlow U β) y) :
    TracksAllWindows (jointFlow θ.tree β) (state e ∘ y) := by
  intro b hb ε hε
  filter_upwards [h b hb ε hε,eventually_ge_atTop (0:ℝ)] with t ht ht'
  intro u hu
  simp only [Function.comp_apply,rel.flow _ (hy ht') u hu.1,(state_metric e).dist_eq]
  exact ht u hu

omit [DecidableEq S] in
theorem projected_affine (θ : Θ) (e : S ≃ Classes) (M : TimeMesh)
    (z : ℕ → Valuation S × Valuation S) :
    θ.readPlane ∘ state e ∘ M.affine (jointToSufficient ∘ z) =
      θ.project ∘ state e ∘ M.affine z := rfl

omit [DecidableEq S] in
theorem projection_mesh (θ : Θ) (e : S ≃ Classes) (M : TimeMesh)
    (z : ℕ → Valuation S × Valuation S) :
    θ.project ∘ state e ∘ M.affine z = M.affine (θ.project ∘ state e ∘ z) := by
  funext t
  apply Prod.ext <;> simp [Function.comp_def, TimeMesh.affine, Θ.project,state] <;> ring

end CQL.Cycling.Robust
