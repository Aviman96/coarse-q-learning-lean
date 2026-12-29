module

public import CQL.Probability.StableSelection
public import CQL.Equilibrium.TiedPersistence
public import CQL.Dynamics.ExponentialStability

/-!
# Closest-loss consistency and selection on the same strict branch

December 24, Main Theorem 2, lines 612–636, physical pp. 16–17.
The neighborhood, threshold, approximation constants and large-sensitivity
branch are fixed before the probability space, prior and sampling process.
-/

@[expose] public section
open Set Filter MeasureTheory
open scoped Topology
namespace CQL
open Probability
universe w

variable {A S : Type*} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]

/-- Selection of a fixed joint SVE at every admissible prior and on
every space realizing the prescribed physical law. -/
def ObjectiveModel.PositiveSelection (D : ObjectiveModel A S) (β : Sensitivity)
    (p : Valuation D.ActiveClass) : Prop :=
  ∀ [MeasurableSpace A] [MeasurableSpace S] {Ω : Type w} [MeasurableSpace Ω]
    {R : RewardLaws A} {X : Draws Ω A S} {P : Measure Ω} [IsProbabilityMeasure P]
    {κ : Prior S} {v₀ : Valuation S} {M₂ : ℝ},
    ObjectiveSampling D R X P β κ v₀ → RewardMoments D R M₂ →
    0 < P {x | Tendsto (jointObservationState D X κ v₀ x) atTop
      (𝓝 (p,propensity D.reducedTree β p))}

/-- In particular, the stability assertion refers to the same SVE
selected with positive probability, at each fixed large sensitivity. -/
def ObjectiveModel.HasSelectableSVEBranch (D : ObjectiveModel A S)
    (u : Valuation D.ActiveClass) : Prop :=
  ∃ U : Set (Valuation D.ActiveClass), U ∈ 𝓝 u ∧ ∃ β₀ : Sensitivity,
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∃ z : Sensitivity → Valuation D.ActiveClass,
      Tendsto z atTop (𝓝 u) ∧ ∀ β ≥ β₀,
        z β ∈ U ∧ IsSVE D.reducedTree β (z β) ∧
        (∀ v ∈ U, IsSVE D.reducedTree β v → v = z β) ∧
        ‖z β-u‖ ≤ C * Real.exp (-((β:ℝ)*η)) ∧
        LocallyExponentiallyStable univ (IsNormalizedTrajectoryOn D.reducedTree β) (z β) ∧
        LocallyExponentiallyStable (jointStateDomain D.ActiveClass)
          (IsJointTrajectoryOn D.reducedTree β) (z β,propensity D.reducedTree β (z β)) ∧
        ObjectiveModel.PositiveSelection.{w} D β (z β)

theorem ObjectiveModel.selectable_of_stable (D : ObjectiveModel A S) {u : Valuation D.ActiveClass}
    (h : HasStableSVEBranch D.reducedTree u) : ObjectiveModel.HasSelectableSVEBranch.{w} D u := by
  obtain ⟨U,hU,b,C,η,hC,hη,z,hz,hbranch⟩ := h
  refine ⟨U,hU,b,C,η,hC,hη,z,hz,fun β hβ => ?_⟩
  obtain ⟨hin,he,hu,hr,hn,hj⟩ := hbranch β hβ
  refine ⟨hin,he,hu,hr,hn,hj,?_⟩
  intro _ _ Ω _ R X P _ κ v₀ M₂ hs hm
  exact hs.positive_joint_selection hm he hj.locallyAsymptoticallyStable

/-- Main Theorem 2 for the reduction of an arbitrary physical model.
Different menus may have equal winning values. -/
theorem ObjectiveModel.strictVE_selection (D : ObjectiveModel A S) {u : Valuation D.ActiveClass}
    (hs : MenuWiseStrict D.reducedTree.support u) (he : u ∈ veSet D.reducedTree) :
    (IsLSVE D.reducedTree u ↔ IsClosestConsistent D.reducedTree u) ∧
    (IsClosestConsistent D.reducedTree u → ObjectiveModel.HasSelectableSVEBranch.{w} D u) := by
  obtain ⟨hiff,hb⟩ := hs.closestPersistence he
  exact ⟨hiff,fun hc => D.selectable_of_stable (hb hc)⟩

end CQL
