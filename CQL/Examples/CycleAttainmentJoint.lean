module

public import CQL.Examples.CycleAttainmentVariation

/-!
# A nonconvergent joint orbit on the same physical table

December 24, lines 1029 and 4109. An invariant limit set of the
harmonic process missing the sole equilibrium contains a complete
trajectory. Its valuations cannot converge, since that would return
the equilibrium to this closed set.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace CQL.Cycling.Robust.Attainment
open Objective Probability

universe w

variable {θ : Θ} {β : Sensitivity} {K : WithinClassKernel Objective.classOf}
  {Ω : Type w} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {R : RewardLaws Alternatives} {X : Draws Ω Alternatives Classes}
  {κ : Prior Classes} {v₀ : Valuation Classes} {M₂ : ℝ}

/-- The existence of the sampled process matters here. Select one
sample on which A.5 and exclusion both hold. -/
theorem joint_trajectory (hu : ∃! v, IsSVE θ.tree β v)
    (he : EquilibriumExcluded.{0,0,w} θ β)
    (hs : ObjectiveSampling (problem θ K) R X P β κ v₀)
    (hm : RewardMoments (problem θ K) R M₂) :
    ∃ γ, IsJointTrajectoryOn (problem θ K).reducedTree β γ (Ici 0) ∧
      ¬ ∃ p, Tendsto (fun t => (γ t).1) atTop (𝓝 p) := by
  have rel := reduction θ K
  obtain ⟨v,hv,huniq⟩ := (rel.unique_sve_iff β).mpr hu
  obtain ⟨x,hlim,hex⟩ := ((hs.jointLimitSet hm).and (he rel hs hm v hv)).exists
  obtain ⟨⟨q,hq⟩,hc,_,hd,hi,_⟩ := hlim
  obtain ⟨γ,_,hmem,hγ⟩ := (HasCompactJointOrbits.of_invariant hc hd hi).through q hq
  have hz : IsJointTrajectoryOn (problem θ K).reducedTree β γ (Ici 0) :=
    ⟨fun _ _ => hγ.1 (mem_univ _),hγ.2.mono (subset_univ _)⟩
  refine ⟨γ,hz,?_⟩
  rintro ⟨p,hp⟩
  have ht := hz.tendsto_of_valuation_tendsto hp
  rw [huniq p (hz.isSVE_of_valuation_tendsto hp)] at ht
  exact hex (hc.isClosed.mem_of_tendsto ht (.of_forall hmem))

theorem not_pointConvergent
    (hn : ∃ γ, IsJointTrajectoryOn (problem θ K).reducedTree β γ (Ici 0) ∧
      ¬ ∃ p, Tendsto (fun t => (γ t).1) atTop (𝓝 p)) :
    ¬ PointConvergent (problem θ K).reducedTree β := by
  intro hc
  obtain ⟨γ,hγ,he⟩ := hn
  obtain ⟨_,_,ht⟩ := (hc.2 _ (hγ.1 (mem_Ici.mpr (le_refl 0)))).2 γ rfl hγ
  exact he ⟨_,ht.fst_nhds⟩

end CQL.Cycling.Robust.Attainment
