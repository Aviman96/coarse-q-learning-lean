module

public import CQL.Math.NegativeIndex
public import CQL.Equilibrium.EquilibriumIndex
public import CQL.Probability.SingletonClassification
public import CQL.Dynamics.HyperbolicStability

/-!
# Stability and the sign of a regular zero

For the common valuation and relative joint spectra, negative
orientation already implies expansion. A stable hyperbolic equilibrium
therefore has positive orientation.
-/

@[expose] public section
noncomputable section
namespace CQL.HighSingleton
open CQL.Regularity Set

variable {S : Type*} [Fintype S] [DecidableEq S]
variable (T : ReducedTree S) (β : Sensitivity) (v : Valuation S)

theorem expands_of_negative (h : orientationDet T β v < 0) : Expanding T β v := by
  have hd : LinearMap.det (-(normalizedJacobian T β v)) < 0 := by
    change LinearMap.det (-((fderiv ℝ (assessment T β) v).toLinearMap - 1)) < 0
    rw [neg_sub]
    exact h
  obtain ⟨r, hr, hm⟩ := CQL.Orientation.positive_real_root _ hd
  refine ⟨r, hm, by simpa using hr, ?_⟩
  rw [jointTangentJacobian_complexRoots]
  exact Multiset.mem_add.mpr (.inl hm)

theorem positive_of_stable (hs : StableAt T β v)
    (hh : HyperbolicSpectrum (complexCharacteristicRoots (normalizedJacobian T β v))) :
    0 < orientationDet T β v := by
  have he := orientation_ne T β (v := v) (ExpTangent.det_ne_of_hyperbolic _ hh)
  rcases he.lt_or_gt with hn | hp
  · obtain ⟨r, hr, hpos, _⟩ := expands_of_negative T β v hn
    have dn := fderiv_normalizedDrift_eq_normalizedJacobian T β v
    have ha := hyperbolicLinearization (Valuation S) univ (normalizedDrift T β) v isOpen_univ
      (mem_univ _) ((contDiff_normalizedDrift T β).of_le (by simp)).contDiffOn
      ((normalizedDrift_eq_zero_iff T β v).mpr hs.1) (by simpa only [dn] using hh)
    have sol : (fun (γ : ℝ → Valuation S) (I : Set ℝ) =>
        MapsTo γ I univ ∧ IsIntegralCurveOn γ (fun _ => normalizedDrift T β) I) =
        IsNormalizedTrajectoryOn T β := by
      funext γ I
      simp [IsNormalizedTrajectoryOn]
    simp only [dn, sol] at ha
    exact (hpos.not_gt (ha.2.mp hs.2.1 r hr)).elim
  · exact hp

end CQL.HighSingleton
