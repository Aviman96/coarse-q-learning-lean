module

public import CQL.PlaneCycle.Field
public import CQL.PlaneCycle.Upper
public import CQL.PlaneCycle.Projection
public import CQL.Examples.RobustFocusReverse

/-!
# A single periodic omega-limit for every reduced trajectory

The only assumption on the initial reduced coordinates is strict
positivity of the three induced frequencies. It includes every point
of the open square, and also the feasible part of its exterior.
-/

@[expose] public section
noncomputable section
namespace CQL.Cycling.Robust
open Set Filter
open scoped Topology
variable {θ : Θ} {β : Sensitivity} {V : Valuation Classes}
  {p : ℝ → ℝ × ℝ} {w γ : ℝ → Joint}

theorem SourceData.reduced (h : SourceData θ β V)
    (hp : IsIntegralCurveOn p (fun _ => θ.field β) (Ici 0))
    (h₀ : ∀ s, 0 < θ.freq (p 0) s) (hne : p 0 ≠ shares β V) :
    PlanarOrbit θ β p := by
  have hw := θ.lift_plane (θ.stays_feasible hp h₀) hp
  obtain ⟨K,hK,hs,hm⟩ := θ.project_trapped hw.toJoint
  refine h.plane_limit (θ.analyticOnNhd_field β) hp hne ⟨K,hK,hs,?_⟩
  filter_upwards [hm] with t ht
  change θ.readPlane (θ.plane (p t)) ∈ K at ht
  rwa [θ.read_plane] at ht

theorem SourceData.square (h : SourceData θ β V)
    (hp : IsIntegralCurveOn p (fun _ => θ.field β) (Ici 0))
    (h₀ : p 0 ∈ Square) (hne : p 0 ≠ shares β V) :
    PlanarOrbit θ β p :=
  h.reduced hp (θ.freq_pos h₀) hne

theorem SourceData.within_plane (h : SourceData θ β V)
    (hw : IsSufficientTrajectoryOn θ.tree β w (Ici 0))
    (h₀ : w 0 ∈ range θ.plane) (hne : w 0 ≠ θ.plane (shares β V)) :
    PlanarOrbit θ β (θ.readPlane ∘ w) := by
  have he := Θ.plane_exact hw h₀ le_rfl
  apply h.reduced (Θ.read_solution hw h₀)
  · apply (θ.plane_admissible _).mp
    rw [Function.comp_apply,he]
    exact hw.1 (mem_Ici.mpr le_rfl)
  · intro hn
    exact hne (he.symm.trans (congrArg θ.plane hn))

end CQL.Cycling.Robust
