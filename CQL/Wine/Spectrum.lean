module

public import CQL.Wine.Calculus
public import CQL.Dynamics.HyperbolicStability
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The two spectra in footnote 22 and Appendix C.3

December 24, (C.7). The factorization is of the actual normalized
Jacobian. The extra joint root is on the relative simplex tangent.
-/

@[expose] public section
noncomputable section
namespace CQL.Wine
open Set Polynomial

def gain (β : Sensitivity) (q : ℝ) : ℝ := β * q * (1 - q)

def eigen (z : ℝ) (β : Sensitivity) (q : ℝ) : ℝ := -1 + gain β q * slope z q

def responses (z q : ℝ) : Valuation Label := ![(2-z)/(1+q)^2, (z-1)/(2-q)^2]

/-- Every increment is mapped to a multiple of the same column. -/
theorem derivative (z : ℝ) (β : Sensitivity) (v h : Valuation Label) (i : Label) :
    fderiv ℝ (assessment (tree z) β) v h i =
      responses z (share β v) i * gain β (share β v) * (h 0 - h 1) := by
  let e (j : Label) := (ContinuousLinearMap.proj j : Valuation Label →L[ℝ] ℝ)
  let d := (share β v * (1 - share β v)) • ((β : ℝ) • (e 0 - e 1))
  have hs : HasFDerivAt (share β) d v :=
    (Real.hasDerivAt_sigmoid _).comp_hasFDerivAt v
      (((e 0).hasFDerivAt.sub (e 1).hasFDerivAt).const_mul (β : ℝ))
  have ha : HasFDerivAt (assessment (tree z) β)
      (ContinuousLinearMap.pi fun j => responses z (share β v) j • d) v := by
    rw [show assessment (tree z) β = fun w => means z (share β w) from funext (assessment_eq z β)]
    obtain ⟨hb, hc⟩ := means_derivative z (Ioo_subset_Icc_self (share_mem β v))
    apply hasFDerivAt_pi.mpr
    intro j
    fin_cases j
    · exact hb.comp_hasFDerivAt v hs
    · exact hc.comp_hasFDerivAt v hs
  rw [ha.fderiv]
  simp [d, e, gain]
  ring

private theorem characteristic (a b : ℝ) :
    (!![a-1, -a; b, -b-1] : Matrix (Fin 2) (Fin 2) ℝ).charpoly =
      (X - C (-1 : ℝ)) * (X - C (-1 + (a-b))) := by
  rw [Matrix.charpoly_fin_two]
  simp [Matrix.trace, Fin.sum_univ_two, Matrix.det_fin_two]
  ring

theorem charpoly (z : ℝ) (β : Sensitivity) (v : Valuation Label) :
    (normalizedJacobian (tree z) β v).charpoly =
      (X - C (-1 : ℝ)) * (X - C (eigen z β (share β v))) := by
  let a := responses z (share β v) 0 * gain β (share β v)
  let b := responses z (share β v) 1 * gain β (share β v)
  have he : eigen z β (share β v) = -1 + (a - b) := by
    dsimp [eigen, a, b, slope, responses]
    ring
  have hm : LinearMap.toMatrix' (normalizedJacobian (tree z) β v) = !![a-1, -a; b, -b-1] := by
    ext i j
    change fderiv ℝ (assessment (tree z) β) v (Pi.single j 1) i -
      (Pi.single j 1 : Valuation Label) i = _
    rw [derivative]
    fin_cases i <;> fin_cases j <;> norm_num [Pi.single_apply, a, b]
  rw [← LinearMap.charpoly_toMatrix _ (Pi.basisFun ℝ Label), LinearMap.toMatrix_eq_toMatrix',
    hm, characteristic, he]

theorem normalized_roots (z : ℝ) (β : Sensitivity) (v : Valuation Label) :
    complexCharacteristicRoots (normalizedJacobian (tree z) β v) =
      {(-1 : ℂ), (eigen z β (share β v) : ℂ)} := by
  rw [complexCharacteristicRoots, aroots_def, charpoly, Polynomial.map_mul,
    Polynomial.map_sub, Polynomial.map_sub, map_X, map_C, map_C,
    roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)), roots_X_sub_C, roots_X_sub_C]
  rw [map_neg, map_one]
  rfl

theorem tangent_roots (z : ℝ) (β : Sensitivity) (v : Valuation Label) :
    complexCharacteristicRoots (jointTangentJacobian (tree z) β v) =
      {(-1 : ℂ), (eigen z β (share β v) : ℂ), -1} := by
  rw [jointTangentJacobian_complexRoots, normalized_roots, Fintype.card_fin]
  rfl

theorem spectra {z : ℝ} {β : Sensitivity} {v : Valuation Label} (hv : IsSVE (tree z) β v) :
    complexCharacteristicRoots (fderiv ℝ (normalizedDrift (tree z) β) v).toLinearMap =
      {(-1 : ℂ), (eigen z β (share β v) : ℂ)} ∧
    complexCharacteristicRoots (fderiv ℝ
      (relativeJointDrift (tree z) β (v, propensity (tree z) β v)) 0).toLinearMap =
      {(-1 : ℂ), (eigen z β (share β v) : ℂ), -1} := by
  rw [fderiv_normalizedDrift_eq_normalizedJacobian, fderiv_relativeJointDrift _ _ _ hv]
  exact ⟨normalized_roots z β v, tangent_roots z β v⟩

/-- Both notions refer to actual trajectories, with frequencies relative to the simplex. -/
def Stable (z : ℝ) (β : Sensitivity) (v : Valuation Label) : Prop :=
  LocallyExponentiallyStable univ (IsNormalizedTrajectoryOn (tree z) β) v ∧
  LocallyExponentiallyStable (jointStateDomain Label) (IsJointTrajectoryOn (tree z) β)
    (v, propensity (tree z) β v)

theorem stable_of_negative {z : ℝ} {β : Sensitivity} {v : Valuation Label}
    (hv : IsSVE (tree z) β v) (hn : eigen z β (share β v) < 0) : Stable z β v := by
  have h : ∀ w ∈ complexCharacteristicRoots (normalizedJacobian (tree z) β v), w.re < 0 := by
    rw [normalized_roots]
    intro w hw
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · norm_num
    · exact hn
  have hh : HyperbolicSpectrum (complexCharacteristicRoots (normalizedJacobian (tree z) β v)) :=
    fun w hw => (h w hw).ne
  apply (localStabilityCorrespondence (tree z) β v hv hh).1.mp
  have hd := fderiv_normalizedDrift_eq_normalizedJacobian (tree z) β v
  have hs := hyperbolicLinearization (Valuation Label) univ (normalizedDrift (tree z) β) v
    isOpen_univ (mem_univ _) ((contDiff_normalizedDrift (tree z) β).of_le (by simp)).contDiffOn
    ((normalizedDrift_eq_zero_iff _ _ _).mpr hv) (by rwa [hd])
  have sol : (fun (γ : ℝ → Valuation Label) (I : Set ℝ) =>
      MapsTo γ I univ ∧ IsIntegralCurveOn γ (fun _ => normalizedDrift (tree z) β) I) =
      IsNormalizedTrajectoryOn (tree z) β := by
    funext γ I
    simp [IsNormalizedTrajectoryOn]
  simp only [hd, sol] at hs
  exact hs.1.mpr h

/-- With one positive root, the other normalized root and both remaining joint
roots are negative. Multiplicities are on the relative frequency tangent. -/
def Saddle (z : ℝ) (β : Sensitivity) (v : Valuation Label) : Prop :=
  0 < eigen z β (share β v) ∧
  HyperbolicSpectrum (complexCharacteristicRoots (normalizedJacobian (tree z) β v)) ∧
  HyperbolicSpectrum (complexCharacteristicRoots (jointTangentJacobian (tree z) β v)) ∧
  unstableRootCount (complexCharacteristicRoots (normalizedJacobian (tree z) β v)) = 1 ∧
  unstableRootCount (complexCharacteristicRoots (jointTangentJacobian (tree z) β v)) = 1

theorem saddle_of_positive {z : ℝ} {β : Sensitivity} {v : Valuation Label}
    (hp : 0 < eigen z β (share β v)) : Saddle z β v := by
  obtain ⟨hh, hu⟩ := jointTangentJacobian_hyperbolicity_and_unstable_count (tree z) β v
  have hn : HyperbolicSpectrum (complexCharacteristicRoots (normalizedJacobian (tree z) β v)) := by
    rw [normalized_roots]
    intro w hw
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · norm_num
    · exact hp.ne'
  have hc : unstableRootCount (complexCharacteristicRoots (normalizedJacobian (tree z) β v)) = 1 := by
    rw [normalized_roots]
    norm_num [unstableRootCount, Multiset.filter_singleton, hp]
  exact ⟨hp, hn, hh.mp hn, hc, hu.symm.trans hc⟩

end CQL.Wine
