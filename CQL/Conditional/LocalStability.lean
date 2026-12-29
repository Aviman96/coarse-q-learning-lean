module

public import CQL.Dynamics.LocalSpectrum
public import CQL.Dynamics.RelativeJointStability

/-!
# Proposition A.7's nonlinear conclusion under hyperbolic linearization

The manuscript invokes the general finite-dimensional linearization theorem
at a hyperbolic equilibrium, appendix lines 426–432 (PDF p. 52). The generic
criterion X06 is an explicit argument. The two CQL fields, their charts,
derivatives, spectra and stability transfer are proved inside the project.
-/

@[expose] public section

noncomputable section

open Set
open scoped ContDiff

namespace CQL.Conditional

/-- X06 on an arbitrary open subset of a finite-dimensional normed space. The
criterion includes both stability for stable linearization and the converse. -/
def HyperbolicLinearizationInput (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : Prop :=
  ∀ (U : Set E) (f : E → E) (p : E), IsOpen U → p ∈ U → ContDiffOn ℝ 1 f U → f p = 0 →
    let roots := complexCharacteristicRoots (fderiv ℝ f p).toLinearMap
    let sol := fun (γ : ℝ → E) (I : Set ℝ) => MapsTo γ I U ∧ IsIntegralCurveOn γ (fun _ => f) I
    HyperbolicSpectrum roots →
      (LocallyAsymptoticallyStable U sol p ↔ ∀ z ∈ roots, z.re < 0) ∧
      (LocallyExponentiallyStable U sol p ↔ ∀ z ∈ roots, z.re < 0)

theorem localStabilityCorrespondence {S : Type*} [Fintype S] [DecidableEq S]
    (T : ReducedTree S) (β : Sensitivity) (v : Valuation S)
    (hN : HyperbolicLinearizationInput (Valuation S))
    (hJ : HyperbolicLinearizationInput (Valuation S × frequencyTangent S))
    (hv : IsSVE T β v) (hh : HyperbolicSpectrum (complexCharacteristicRoots (normalizedJacobian T β v))) :
    let n := IsNormalizedTrajectoryOn T β
    let j := IsJointTrajectoryOn T β
    let q := (v, propensity T β v)
    let E := LocallyExponentiallyStable univ n v ∧ LocallyExponentiallyStable (jointStateDomain S) j q
    (LocallyAsymptoticallyStable univ n v ↔ E) ∧
      (LocallyAsymptoticallyStable (jointStateDomain S) j q ↔ E) := by
  let q := (v, propensity T β v)
  have hq : q ∈ jointStateDomain S := ⟨mem_univ _, propensity_mem_positiveSimplex T β v⟩
  have dn := fderiv_normalizedDrift_eq_normalizedJacobian T β v
  have dj : (fderiv ℝ (relativeJointDrift T β q) 0).toLinearMap = jointTangentJacobian T β v :=
    fderiv_relativeJointDrift T β v hv
  have nh := hN univ (normalizedDrift T β) v isOpen_univ (mem_univ _)
    ((contDiff_normalizedDrift T β).of_le (by simp)).contDiffOn
    ((normalizedDrift_eq_zero_iff T β v).mpr hv) (by simpa only [dn] using hh)
  have nsol : (fun (γ : ℝ → Valuation S) (I : Set ℝ) =>
      MapsTo γ I univ ∧ IsIntegralCurveOn γ (fun _ => normalizedDrift T β) I) =
      IsNormalizedTrajectoryOn T β := by
    funext γ I
    simp [IsNormalizedTrajectoryOn]
  simp only [dn, nsol] at nh
  have jhyper := (jointTangentJacobian_hyperbolicity_and_unstable_count T β v).1.mp hh
  have jh := hJ (jointTangentChartDomain q) (relativeJointDrift T β q) 0
    (isOpen_jointTangentChartDomain q) (zero_mem_jointTangentChartDomain hq)
    ((contDiffOn_relativeJointDrift T β q).of_le (by simp)) (relativeJointDrift_eq_zero T β v hv)
    (by simpa only [dj] using jhyper)
  change (LocallyAsymptoticallyStable (jointTangentChartDomain q) (IsRelativeJointTrajectoryOn T β q) 0 ↔
      ∀ z ∈ complexCharacteristicRoots (fderiv ℝ (relativeJointDrift T β q) 0).toLinearMap, z.re < 0) ∧
    (LocallyExponentiallyStable (jointTangentChartDomain q) (IsRelativeJointTrajectoryOn T β q) 0 ↔
      ∀ z ∈ complexCharacteristicRoots (fderiv ℝ (relativeJointDrift T β q) 0).toLinearMap, z.re < 0) at jh
  rw [dj] at jh
  have hchart := stability_iff_jointTangentChart T β hq
  have hneg : (∀ z ∈ complexCharacteristicRoots (jointTangentJacobian T β v), z.re < 0) ↔
      ∀ z ∈ complexCharacteristicRoots (normalizedJacobian T β v), z.re < 0 := by
    rw [jointTangentJacobian_complexRoots]
    constructor
    · exact fun h z hz => h z (Multiset.mem_add.mpr (Or.inl hz))
    · intro h z hz
      obtain hz | hz := Multiset.mem_add.mp hz
      · exact h z hz
      · rw [Multiset.eq_of_mem_replicate hz]
        norm_num
  have ja := hchart.1.symm.trans (jh.1.trans hneg)
  have je := hchart.2.symm.trans (jh.2.trans hneg)
  exact ⟨⟨fun h => ⟨nh.2.mpr (nh.1.mp h), je.mpr (nh.1.mp h)⟩, fun h => nh.1.mpr (nh.2.mp h.1)⟩,
    ⟨fun h => ⟨nh.2.mpr (ja.mp h), je.mpr (ja.mp h)⟩, fun h => ja.mpr (je.mp h.2)⟩⟩

end CQL.Conditional
