module

public import CQL.PlaneCycle.Cycle

/-!
# Equality of the lifted omega-limit with the full periodic orbit

The entire periodic solution lies in the feasible part of the affine
plane. Its period need not be minimal. No attracting property of a
particular cycle is assumed.
-/

@[expose] public section
noncomputable section
namespace CQL.Cycling.Robust
open Set Filter
open scoped Topology
variable {θ : Θ} {β : Sensitivity} {V : Valuation Classes}
  {p : ℝ → ℝ × ℝ} {w γ : ℝ → Joint}

def SufficientOrbit (θ : Θ) (β : Sensitivity) (w : ℝ → Joint) : Prop :=
  ∃ η : ℝ → Joint, ∃ T > (0:ℝ), IsSufficientTrajectoryOn θ.tree β η univ ∧
    Function.Periodic η T ∧ (∃ t s, η t ≠ η s) ∧ range η ⊆ range θ.plane ∧
    realTimeLimits w = range η

theorem SourceData.affine (h : SourceData θ β V)
    (hw : IsSufficientTrajectoryOn θ.tree β w (Ici 0))
    (h₀ : w 0 ∈ range θ.plane) (hne : w 0 ≠ θ.plane (shares β V)) :
    SufficientOrbit θ β w := by
  obtain ⟨η,T,hT,hd,hper,⟨t,s,hn⟩,hs,he⟩ := h.within_plane hw h₀ hne
  refine ⟨θ.plane ∘ η,T,hT,θ.lift_plane (fun t _ => θ.freq_pos (hs (mem_range_self t))) hd,
    fun x => congrArg θ.plane (hper x),⟨t,s,fun eq => hn (θ.plane_injective eq)⟩,?_,?_⟩
  · rintro _ ⟨x,rfl⟩
    exact mem_range_self _
  rw [Θ.plane_limits hw h₀,he,range_comp]

end CQL.Cycling.Robust
