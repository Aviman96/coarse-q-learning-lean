module

public import CQL.JointCycle.Chain

/-!
# Lifting a projected periodic image

The same reduced orbit supplies solutions in both charts. Its
nonconstancy can be read from frequencies alone. Projection and
reconstruction identify the entire original compact set.
-/

@[expose] public section
noncomputable section
namespace CQL.Cycling.Robust
open Set Filter
open scoped Topology
variable {θ : Θ} {β : Sensitivity} {V : Valuation Classes}
  {K : Set Joint} {w γ : ℝ → Joint} {z : Joint} {p : ℝ → ℝ × ℝ}

def JointImage (θ : Θ) (β : Sensitivity) (K : Set Joint) : Prop :=
  ∃ η : ℝ → Joint, ∃ T > (0:ℝ), IsJointTrajectoryOn θ.tree β η univ ∧
    Function.Periodic η T ∧ (∃ t s, η t ≠ η s) ∧ K = range η

def StatisticImage (θ : Θ) (β : Sensitivity) (K : Set Joint) : Prop :=
  ∃ η : ℝ → Joint, ∃ T > (0:ℝ), IsSufficientTrajectoryOn θ.tree β η univ ∧
    Function.Periodic η T ∧ (∃ t s, η t ≠ η s) ∧ range η ⊆ range θ.plane ∧ K = range η

structure LiftedCycle (θ : Θ) (β : Sensitivity) (K : Set Joint) (p : ℝ → ℝ × ℝ)
    (T : ℝ) : Prop where
  positive : 0 < T
  square : range p ⊆ Square
  solves : IsIntegralCurveOn p (fun _ => θ.field β) univ
  periodic : Function.Periodic p T
  nonconstant : ∃ t s, p t ≠ p s
  image : K = range (θ.reconstruct ∘ p)

namespace LiftedCycle
variable {T : ℝ} (h : LiftedCycle θ β K p T)
include h

theorem joint : JointImage θ β K := by
  obtain ⟨s,t,hn⟩ := h.nonconstant
  refine ⟨θ.reconstruct ∘ p,T,h.positive,
    θ.lift_square (fun t _ => h.square (mem_range_self t)) h.solves,h.periodic.comp _,
    ⟨s,t,?_⟩,h.image⟩
  intro he
  exact hn ((θ.project_reconstruct _).symm.trans
    ((congrArg θ.project he).trans (θ.project_reconstruct _)))

theorem statistic : StatisticImage θ β (jointToSufficient '' K) := by
  obtain ⟨s,t,hn⟩ := h.nonconstant
  have hh := θ.lift_plane (fun t _ => θ.freq_pos (h.square (mem_range_self t))) h.solves
  have he (u : ℝ) : jointToSufficient (θ.reconstruct (p u)) = θ.plane (p u) :=
    jointToSufficient_sufficientToJoint
      (mem_positiveFrequencyDomain.mpr (hh.1 (mem_univ u)).1.1)
  refine ⟨θ.plane ∘ p,T,h.positive,hh,h.periodic.comp _,⟨s,t,?_⟩,?_,?_⟩
  · exact fun hz => hn (θ.plane_injective hz)
  · rintro _ ⟨u,rfl⟩
    exact mem_range_self _
  · rw [h.image,← range_comp]
    exact congrArg range (funext he)

end LiftedCycle
end CQL.Cycling.Robust
