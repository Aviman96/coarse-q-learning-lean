module

public import CQL.Math.StabilityCriterion
public import CQL.Dynamics.LocalSpectrum
public import CQL.Dynamics.RelativeJointStability

/-!
# Unconditional stability correspondence in the relative frequency chart

December A.7, physical page 55 and main text pages 12–13. The ordinary
criterion proves the precise general input used in the earlier conditional
calculation. Reapply the same chart argument with its two instances now
discharged. Both historical and current formulations use the same domain.
-/

@[expose] public section
noncomputable section
open Set
open scoped ContDiff
namespace CQL

theorem hyperbolicLinearization (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] :
  ∀ (U : Set E) (f : E → E) (p : E), IsOpen U → p ∈ U → ContDiffOn ℝ 1 f U → f p = 0 →
    let roots := complexCharacteristicRoots (fderiv ℝ f p).toLinearMap
    let sol := fun (γ : ℝ → E) (I : Set ℝ) => MapsTo γ I U ∧ IsIntegralCurveOn γ (fun _ => f) I
    HyperbolicSpectrum roots →
      (LocallyAsymptoticallyStable U sol p ↔ ∀ z ∈ roots, z.re < 0) ∧
      (LocallyExponentiallyStable U sol p ↔ ∀ z ∈ roots, z.re < 0) := by
  intro U F p hu hp hf h0
  exact LinearStability.criterion U F p hu hp hf h0

theorem localStabilityCorrespondence {S : Type*} [Fintype S] [DecidableEq S]
    (T : ReducedTree S) (β : Sensitivity) (v : Valuation S)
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
  have nh := hyperbolicLinearization (Valuation S) univ (normalizedDrift T β) v isOpen_univ (mem_univ _)
    ((contDiff_normalizedDrift T β).of_le (by simp)).contDiffOn
    ((normalizedDrift_eq_zero_iff T β v).mpr hv) (by simpa only [dn] using hh)
  have nsol : (fun (γ : ℝ → Valuation S) (I : Set ℝ) =>
      MapsTo γ I univ ∧ IsIntegralCurveOn γ (fun _ => normalizedDrift T β) I) =
      IsNormalizedTrajectoryOn T β := by
    funext γ I
    simp [IsNormalizedTrajectoryOn]
  simp only [dn, nsol] at nh
  have jhyper := (jointTangentJacobian_hyperbolicity_and_unstable_count T β v).1.mp hh
  have jh := hyperbolicLinearization (Valuation S × frequencyTangent S)
    (jointTangentChartDomain q) (relativeJointDrift T β q) 0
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

end CQL
