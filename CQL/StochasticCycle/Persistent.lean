module

public import CQL.StochasticCycle.Robust
public import CQL.Examples.CycleAttainmentTable
import Mathlib.Tactic.NormNum

/-!
# Persistent cycling, Main Theorem 7

The displayed five-arm tree has perturbation one hundredth.
The simultaneous neighborhood varies all five expected payoffs
and the three positive masses subject to their sum.
-/

@[expose] public section
noncomputable section
namespace CQL.Cycling.Robust
open Set Filter MeasureTheory Probability
open scoped Topology
universe a i w
variable {θ : Θ} {β : Sensitivity} {V : Valuation Classes}
  {S : Type i} [Fintype S] [DecidableEq S] {U : ReducedTree S}
  {e : S ≃ Classes} {y : ℕ → Valuation S × Valuation S}

theorem RobustCycling.off_stable (h : RobustCycling.{a,i,w} θ β)
    (hv : IsSVE θ.tree β V) :
    (∀ v, IsNormalizedTrajectoryOn θ.tree β v (Ici 0) →
      (¬ Tendsto v atTop (𝓝 V)) →
      ∃ η : ℝ → Valuation Classes, ∃ T > (0:ℝ),
        IsNormalizedTrajectoryOn θ.tree β η univ ∧ Function.Periodic η T ∧
        (∃ t s, η t ≠ η s) ∧ realTimeLimits v = range η) ∧
    (∀ z, IsJointTrajectoryOn θ.tree β z (Ici 0) →
      (¬ Tendsto z atTop (𝓝 (V,propensity θ.tree β V))) →
      IsNonconstantJointOrbit θ.tree β (realTimeLimits z)) := by
  have hc := h.deterministic V hv
  constructor
  · intro v hw hn
    exact hc.normalized.periodic v hw (mt (hc.normalized.criterion v hw).mpr hn)
  · intro z hz hn
    obtain ⟨η,T,hT,hd,hper,hne,he⟩ := hc.planar.toSourceData.full_joint hz hn
    exact ⟨η,T,hT,hd,hper,hne,he.symm⟩

theorem RobustCycling.five_arm (h : RobustCycling.{0,0,w} θ β)
    {Ω : Type w} [MeasurableSpace Ω] (K : WithinClassKernel Objective.classOf)
    {R : RewardLaws Objective.Alternatives} {X : Draws Ω Objective.Alternatives Classes}
    {P : Measure Ω} [IsProbabilityMeasure P] {κ : Prior Classes} {v₀ : Valuation Classes}
    {M₂ : ℝ} (hs : ObjectiveSampling (Attainment.problem θ K) R X P β κ v₀)
    (hm : RewardMoments (Attainment.problem θ K) R M₂) :
    ∀ᵐ x ∂P, GridSelection θ (Attainment.problem θ K).reducedTree
      (Attainment.labels θ K) β (jointObservationState (Attainment.problem θ K) X κ v₀ x) :=
  h.stochastic (Attainment.reduction θ K) hs hm

theorem persistent_cycling :
    ∃ ε : ℝ, 0 < ε ∧ plus.u = ε ∧
      plus.a = 1/3 ∧ plus.b = 1/3 ∧ plus.c = 1/3 ∧
      plus.v = 1 ∧ plus.w = -1 ∧ plus.z = 3/2 ∧ plus.t = -3/4 ∧
      ∃ U : Set Θ, IsOpen U ∧ plus ∈ U ∧ ∃ b : Sensitivity, 0 < b ∧
        ∀ θ ∈ U, ∀ β ≥ b, RobustCycling.{a,i,w} θ β :=
  ⟨1/100,by norm_num,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,uniform_cycling⟩

end CQL.Cycling.Robust
