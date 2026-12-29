module

public import CQL.Examples.CycleAttainmentJoint
public import CQL.Examples.CycleAttainmentSampling
public import CQL.Probability.EscapeNonconvergence

/-!
# Attainment of the three size bounds for nonconvergence

December 24, Figure 4 and Theorem 7, lines 951–1046. The example of
E.2, lines 5428–5435, realizes all three equalities in lines 4102–4109.
We exhibit failure of convergence for the stochastic process and for a
joint mean-field trajectory. This conclusion leaves periodicity open.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace CQL.Cycling.Robust.Attainment
open Objective Probability

universe w

/-- All five means and the three masses are allowed to vary. The single
neighborhood and positive threshold precede the choice of kernel,
reward laws, prior, starting values and sampling process. -/
theorem uniform_variation :
    ∃ U : Set Θ, IsOpen U ∧ plus ∈ U ∧ ∃ c : Sensitivity, 0 < c ∧
      ∀ θ ∈ U, ∀ β ≥ c, ∀ K : WithinClassKernel Objective.classOf,
      let D := problem θ K
      Fintype.card D.ActiveClass = 3 ∧ D.availableAlternatives.card = 5 ∧
      D.reducedTree.support.menus.card = 3 ∧
      ∀ {Ω : Type w} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {R : RewardLaws Alternatives} {X : Draws Ω Alternatives Classes}
        {κ : Prior Classes} {v₀ : Valuation Classes} {M₂ : ℝ},
        ObjectiveSampling D R X P β κ v₀ → RewardMoments D R M₂ →
        (∃ γ, IsJointTrajectoryOn D.reducedTree β γ (Ici 0) ∧
          ¬ ∃ p, Tendsto (fun t => (γ t).1) atTop (𝓝 p)) ∧
        (∀ᵐ x ∂P, let y := jointObservationState D X κ v₀ x
          (¬ ∃ p, Tendsto y atTop (𝓝 p)) ∧ ObservableVariation D.reducedTree β y) ∧
        P {x | ¬ ∃ p, IsSVE D.reducedTree β p ∧
          Tendsto (jointObservationState D X κ v₀ x) atTop
            (𝓝 (p,propensity D.reducedTree β p))} = 1 := by
  obtain ⟨V,hV,hplus,c,hc,hne⟩ := uniform_equilibrium_nonconvergence.{0,0,w}
  obtain ⟨W,hW,hp,b,_,hsrc⟩ := uniform_source_instability
  refine ⟨V ∩ W ∩ {θ | θ.Good},(hV.inter hW).inter Θ.isOpen_good,
    ⟨⟨hplus,hp⟩,Θ.good_plus⟩,max c b,hc.trans_le (le_max_left _ _),?_⟩
  intro θ hθ β hβ K D
  obtain ⟨n,m,k⟩ := counts θ K
  refine ⟨n,m,k,?_⟩
  intro Ω _ P _ R X κ v₀ M₂ hs hm
  have hβ' := (le_max_left c b).trans hβ
  have hn : EquilibriumNonconvergence.{0,0,w} θ β := hne θ hθ.1.1 β hβ'
  obtain ⟨hu,hr⟩ := hsrc θ hθ.1.2 β ((le_max_right _ _).trans hβ)
  have hg : θ.Good := hθ.2
  have hvar := variation (hc.trans_le hβ') hg.2.2.1 hg.2.2.2.1 hu hn hs hm
  exact ⟨joint_trajectory hu (hn.exclusion hr) hs hm,hvar,
    nonconvergence_probability (β := β) (hvar.mono fun _ hx => hx.1)⟩

/-- One actual five-arm tree at ε = 1/100. The deterministic arm laws and
their uniform second-moment bound are fixed. For every finite sensitivity
in the tail and every prior we realize all the sampling equations, with
probability one of failure in the precise sense of the three size bounds. -/
theorem simultaneous :
    ∃ c : Sensitivity, 0 < c ∧ ∀ β ≥ c, ∀ K : WithinClassKernel Objective.classOf,
      let D := problem plus K
      Fintype.card D.ActiveClass = 3 ∧ D.availableAlternatives.card = 5 ∧
      D.reducedTree.support.menus.card = 3 ∧
      RewardMoments D laws (9/4) ∧ ¬ PointConvergent D.reducedTree β ∧
      ∀ κ : Prior Classes, ∀ v₀ : Valuation Classes,
        ∃ X : Draws (Sampling.Space Alternatives) Alternatives Classes,
          let P := Sampling.law Alternatives
          ObjectiveSampling D laws X P β κ v₀ ∧
          (∀ᵐ x ∂P, let y := jointObservationState D X κ v₀ x
            (¬ ∃ p, Tendsto y atTop (𝓝 p)) ∧ ObservableVariation D.reducedTree β y) ∧
          P {x | ¬ ∃ p, IsSVE D.reducedTree β p ∧
            Tendsto (jointObservationState D X κ v₀ x) atTop
              (𝓝 (p,propensity D.reducedTree β p))} = 1 := by
  obtain ⟨U,_,hp,c,hc,h⟩ := uniform_variation.{0}
  refine ⟨c,hc,?_⟩
  intro β hβ K D
  obtain ⟨n,m,k,hvar⟩ := h plus hp β hβ K
  have hm := moments K
  refine ⟨n,m,k,hm,?_,?_⟩
  · obtain ⟨_,hs⟩ := Sampling.exists_sampling D laws β ⟨fun _ => 1,fun _ => one_pos⟩ 0
    exact not_pointConvergent (hvar hs hm).1
  · intro κ v₀
    obtain ⟨X,hs⟩ := Sampling.exists_sampling D laws β κ v₀
    exact ⟨X,hs,(hvar hs hm).2⟩

end CQL.Cycling.Robust.Attainment
