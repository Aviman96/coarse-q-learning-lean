module

public import CQL.Equilibrium.ScaledLimits
public import CQL.Equilibrium.ScaledNonsingular
public import CQL.Examples.IntermediateIndifference
public import CQL.Examples.IntermediateCovariance
public import CQL.Dynamics.CorrectiveEquilibrium

/-!
# D.7 on one neighborhood in the original parameter space

No lower bound on sensitivity is used for the finite-sensitivity
assertions. Positive limiting probabilities follow from finite limiting
scores and uniqueness at every finite sensitivity.
-/

@[expose] public section
noncomputable section
namespace CQL.IntermediateSingleton
open Set Filter
open scoped Topology

def Nearby (p : Parameters support) : Prop :=
  (∀ β v s r, s ≠ r → payoffCrowdingCovariance (atTable p) β v s r < 0) ∧
  (∀ v q, IsVE (atTable p) v q → ∀ i j, v i = v j) ∧
  (∀ β, ∃! v, IsSVE (atTable p) β v) ∧ Scaled.FullMix p

theorem on_neighborhood :
    ∃ U : Set (Parameters support), IsOpen U ∧ tree.parameters ∈ U ∧
      ∀ p ∈ U, Nearby p := by
  let y : Valuation (Fin 3) := fun _ => 32 / 61
  have hr : Scaled.Regular (H := support) tree.parameters 0 y :=
    Scaled.regular_of_strict tree.parameters 0 y fun _ _ h => (finite_bounds 1 y h).2.2.2
  have hm := Scaled.full_mixing_near (H := support) tree.parameters 0 y
    (funext fun s => uniform_assessment 1 (32/61) s) hr
  have hp : ∀ᶠ p in 𝓝 (tree.parameters : Parameters support), Nearby p := by
    filter_upwards [strict_near,all_equal_near,hm] with p hc he h
    have hu (β : Sensitivity) : ∃! v, IsSVE (atTable p) β v :=
      CovarianceOnBox.existsUnique_isSVE (fun v _ s r hsr => (hc β v s r hsr).le)
    exact ⟨hc,he,hu,h hu⟩
  obtain ⟨U,hU,ho,hx⟩ := mem_nhds_iff.mp hp
  exact ⟨U,ho,hx,fun _ h => hU h⟩

end CQL.IntermediateSingleton
