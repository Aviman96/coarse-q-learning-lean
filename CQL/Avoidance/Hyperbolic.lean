module

public import CQL.Avoidance.FiniteUnion
public import CQL.Dynamics.HyperbolicStability

/-!
# Selection at a hyperbolic equilibrium

The criterion is pointwise. Only the equilibrium being tested must be
hyperbolic. The result covers both joint and valuation-only targets.
-/

@[expose] public section
noncomputable section
namespace CQL.Avoidance
open Set Filter Isolation MeasureTheory ProbabilityTheory Probability Metric
open scoped Topology RealInnerProductSpace
variable {A S Ω : Type*} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
    [MeasurableSpace A] [MeasurableSpace S] [mΩ : MeasurableSpace Ω]
    {D : ObjectiveModel A S} {R : RewardLaws A} {X : Draws Ω A S} {P : Measure Ω}
    [IsProbabilityMeasure P] {β : Sensitivity} {κ : Prior S} {v₀ : Valuation S} {M₂ : ℝ}

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem stable_iff_not_expanding {T : ReducedTree I} {w : Valuation I}
    (hw : IsSVE T β w)
    (hh : HyperbolicSpectrum (complexCharacteristicRoots (normalizedJacobian T β w))) :
    LocallyAsymptoticallyStable (jointStateDomain I) (IsJointTrajectoryOn T β)
      (w,propensity T β w) ↔ ¬ expanding T β w := by
  have hd := fderiv_normalizedDrift_eq_normalizedJacobian T β w
  have hn := hyperbolicLinearization (Valuation I) univ (normalizedDrift T β) w isOpen_univ
    (mem_univ _) ((contDiff_normalizedDrift T β).of_le (by simp)).contDiffOn
    ((normalizedDrift_eq_zero_iff T β w).mpr hw) (by simpa only [hd] using hh)
  have he : (fun (γ : ℝ → Valuation I) (U : Set ℝ) =>
      MapsTo γ U univ ∧ IsIntegralCurveOn γ (fun _ => normalizedDrift T β) U) =
      IsNormalizedTrajectoryOn T β := by
    funext γ U
    simp [IsNormalizedTrajectoryOn]
  simp only [hd,he] at hn
  have hj := localStabilityCorrespondence T β w hw hh
  refine (hj.2.trans hj.1.symm).trans (hn.1.trans ⟨?_,?_⟩)
  · rintro ha ⟨z,hz,hp⟩
    exact (ha z hz).not_ge hp.le
  · intro h z hz
    exact lt_of_le_of_ne (le_of_not_gt fun hp => h ⟨z,hz,hp⟩) (hh z hz)

variable (h : ObjectiveSampling D R X P β κ v₀) (hm : RewardMoments D R M₂)
    {v : Valuation D.ActiveClass}

include h hm
theorem valuation_selection (hv : IsSVE D.reducedTree β v)
    (hh : HyperbolicSpectrum (complexCharacteristicRoots
      (normalizedJacobian D.reducedTree β v))) :
    0 < P {x | Tendsto (fun n => retainedValue D X κ v₀ n x) atTop (𝓝 v)} ↔
      LocallyAsymptoticallyStable (jointStateDomain D.ActiveClass)
        (IsJointTrajectoryOn D.reducedTree β) (v,propensity D.reducedTree β v) := by
  constructor
  · intro hp
    apply (stable_iff_not_expanding hv hh).mpr
    intro he
    exact hp.not_ge ((measure_mono (μ := P) (fun x hx =>
      show x ∈ {y | ∃ u, IsSVE D.reducedTree β u ∧ expanding D.reducedTree β u ∧
        Tendsto (fun n => retainedValue D X κ v₀ n y) atTop (𝓝 u)} from
        ⟨v,hv,he,hx⟩)).trans_eq (unstable_null h hm))
  · intro hs
    exact (h.positive_joint_selection hm hv hs).trans_le (measure_mono fun _ hx =>
      Tendsto.fst_nhds hx)

theorem joint_selection (hv : IsSVE D.reducedTree β v)
    (hh : HyperbolicSpectrum (complexCharacteristicRoots
      (normalizedJacobian D.reducedTree β v))) :
    0 < P {x | Tendsto (jointObservationState D X κ v₀ x) atTop
      (𝓝 (v,propensity D.reducedTree β v))} ↔
      LocallyAsymptoticallyStable (jointStateDomain D.ActiveClass)
        (IsJointTrajectoryOn D.reducedTree β) (v,propensity D.reducedTree β v) := by
  refine ⟨fun hp => (valuation_selection h hm hv hh).mp
    (hp.trans_le (measure_mono fun _ hx => Tendsto.fst_nhds hx)), h.positive_joint_selection hm hv⟩

end CQL.Avoidance
