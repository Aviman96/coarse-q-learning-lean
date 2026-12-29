module

public import CQL.Examples.CycleAttainmentTable
public import CQL.Examples.RobustObservedLimits
public import CQL.Welfare.CompactCrossNonconvergence
public import CQL.Probability.CalendarCalibration

/-!
# From exclusion at the sole SVE to failure of point convergence

December 24, lines 1031, 1046, 4109 and 5433. Calibration is simultaneous
over all candidate valuation limits on a path. Uniqueness selects a single
equilibrium before invoking the probability-one exclusion. Nothing here
classifies the resulting limit set as a periodic orbit.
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

/-- The retained pair cannot converge to any point, including a
random limit. Both observables and the marginal propensities vary. -/
theorem variation (hb : 0 < β) (hv : θ.w < θ.v) (hz : θ.t < θ.z)
    (hu : ∃! v, IsSVE θ.tree β v) (hn : EquilibriumNonconvergence.{0,0,w} θ β)
    (hs : ObjectiveSampling (problem θ K) R X P β κ v₀)
    (hm : RewardMoments (problem θ K) R M₂) :
    ∀ᵐ x ∂P, let y := jointObservationState (problem θ K) X κ v₀ x
      (¬ ∃ p, Tendsto y atTop (𝓝 p)) ∧ ObservableVariation (problem θ K).reducedTree β y := by
  have rel := reduction θ K
  obtain ⟨v,hv',huniq⟩ := (rel.unique_sve_iff β).mpr hu
  filter_upwards [hn rel hs hm v hv',hs.pathCalibration hm,
    variation_of_no_joint_limit rel hv hz hb hs hm] with x hex hcal hvar
  intro y
  have he : ¬ ∃ p, Tendsto y atTop (𝓝 p) := by
    rintro ⟨p,hp⟩
    have hc := hcal.2 p.1 hp.fst_nhds
    have ht : Tendsto y atTop (𝓝 (p.1, propensity (problem θ K).reducedTree β p.1)) :=
      hp.fst_nhds.prodMk_nhds hc.2.2.1
    rw [huniq p.1 hc.1] at ht
    exact hex ht
  exact ⟨he,hvar he⟩

/-- Probability one for the very event in the three necessary bounds. -/
theorem nonconvergence_probability
    (hn : ∀ᵐ x ∂P, ¬ ∃ p, Tendsto (jointObservationState (problem θ K) X κ v₀ x) atTop (𝓝 p)) :
    P {x | ¬ ∃ p, IsSVE (problem θ K).reducedTree β p ∧
      Tendsto (jointObservationState (problem θ K) X κ v₀ x) atTop
        (𝓝 (p,propensity (problem θ K).reducedTree β p))} = 1 := by
  rw [← measure_univ (μ := P)]
  apply measure_congr
  filter_upwards [hn] with x hx
  constructor
  · exact fun _ => mem_univ _
  · rintro _ ⟨_,_,ht⟩
    exact hx ⟨_,ht⟩

end CQL.Cycling.Robust.Attainment
