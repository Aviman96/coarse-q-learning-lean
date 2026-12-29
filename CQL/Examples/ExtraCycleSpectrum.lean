module

public import CQL.Examples.ExtraCycleDerivative
public import CQL.Dynamics.LocalSpectrum
public import CQL.Dynamics.RelativeJointDynamics
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Spectra and sharp linear instability thresholds in E.7 and E.8

December 24, lines 5895–5985, physical PDF pp. 104–105. The roots are
multisets so the formulas still apply at sensitivity zero. Frequencies
are perturbed within their simplex.
-/

@[expose] public section
noncomputable section

open Polynomial
namespace CQL.ExtraCycle

/-- A real root and a conjugate pair, with algebraic multiplicity. -/
def triple (u x y : ℝ) : Multiset ℂ := {↑u, ⟨x,y⟩, ⟨x,-y⟩}

private theorem quadratic (x l : ℝ) :
    (X^2 - C (2*x)*X + C (x^2 + 3*l^2)).aroots ℂ =
      {⟨x,Real.sqrt 3*l⟩, ⟨x,-(Real.sqrt 3*l)⟩} := by
  let a : ℂ := ⟨x,Real.sqrt 3*l⟩
  let b : ℂ := ⟨x,-(Real.sqrt 3*l)⟩
  have hs : a + b = ((2*x : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [a,b]
    ring
  have hp : a * b = ((x^2 + 3*l^2 : ℝ) : ℂ) := by
    apply Complex.ext
    · simp only [Complex.mul_re, a, b, Complex.ofReal_re]
      linear_combination l^2 * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    · simp only [Complex.mul_im, a, b, Complex.ofReal_im]
      ring
  have he : (X^2 - C (2*x)*X + C (x^2 + 3*l^2)).map (algebraMap ℝ ℂ) =
      (X - C a) * (X - C b) := by
    rw [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul,
      map_X, map_C, map_C]
    change X^2 - C ((2*x : ℝ) : ℂ)*X + C ((x^2 + 3*l^2 : ℝ) : ℂ) = _
    rw [← hs, ← hp, map_add, map_mul]
    ring
  rw [aroots_def, he, roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)),
    roots_X_sub_C, roots_X_sub_C]
  rfl

/-- The diagonal shift d=0 gives the assessment, d=1 the normalized field. -/
theorem shifted_charpoly (k l d : ℝ) :
    (jac k l - d • (1 : Matrix (Fin 3) (Fin 3) ℝ)).charpoly =
      (X - C (-d)) * (X^2 - C (2 * (-d - 3*k))*X + C ((-d - 3*k)^2 + 3*l^2)) := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  norm_num [jac, Matrix.charmatrix_apply, Matrix.one_apply, map_ofNat]
  ring

theorem shifted_roots (k l d : ℝ) :
    (jac k l - d • (1 : Matrix (Fin 3) (Fin 3) ℝ)).charpoly.aroots ℂ =
      triple (-d) (-d - 3*k) (Real.sqrt 3*l) := by
  have h := (Matrix.charpoly_monic (jac k l - d • (1 : Matrix (Fin 3) (Fin 3) ℝ))).ne_zero
  rw [shifted_charpoly] at h ⊢
  rw [aroots_mul h, aroots_X_sub_C, quadratic]
  rfl

variable (p : Law) (z h : ℝ) (β : Sensitivity) (t : ℝ)

theorem assessment_roots :
    complexCharacteristicRoots (fderiv ℝ (assessment (tree p z h) β) (fun _ => t)).toLinearMap =
      triple 0 (-3*kappa p z h β) (Real.sqrt 3*skew p β) := by
  rw [complexCharacteristicRoots, ← LinearMap.charpoly_toMatrix _ (Pi.basisFun ℝ (Fin 3))]
  change (LinearMap.toMatrix' (fderiv ℝ (assessment (tree p z h) β)
    (fun _ => t)).toLinearMap).charpoly.aroots ℂ = _
  rw [tied_derivative]
  simpa only [zero_smul, sub_zero, neg_zero, zero_sub, neg_mul] using
    shifted_roots (kappa p z h β) (skew p β) 0

theorem normalized_roots :
    complexCharacteristicRoots (fderiv ℝ (normalizedDrift (tree p z h) β) (fun _ => t)).toLinearMap =
      triple (-1) (-1 - 3*kappa p z h β) (Real.sqrt 3*skew p β) := by
  rw [complexCharacteristicRoots, fderiv_normalizedDrift_eq_normalizedJacobian,
    ← LinearMap.charpoly_toMatrix _ (Pi.basisFun ℝ (Fin 3))]
  change (LinearMap.toMatrix' ((fderiv ℝ (assessment (tree p z h) β) (fun _ => t)).toLinearMap -
    LinearMap.id)).charpoly.aroots ℂ = _
  rw [map_sub, LinearMap.toMatrix'_id, tied_derivative]
  simpa only [one_smul] using shifted_roots (kappa p z h β) (skew p β) 1

/-- The exact spectra of the two vector fields at the same valuation and its
stationary frequencies, using the relative derivative for the joint system. -/
def Spectra (T : ReducedTree (Fin 3)) (b : Sensitivity) (v : Valuation (Fin 3)) (x y : ℝ) : Prop :=
  complexCharacteristicRoots (fderiv ℝ (normalizedDrift T b) v).toLinearMap = triple (-1) x y ∧
  complexCharacteristicRoots (fderiv ℝ (relativeJointDrift T b (v, shares)) 0).toLinearMap =
    triple (-1) x y + Multiset.replicate 2 (-1)

/-- The normalized pair and the two extra tangent roots in the harmonic system. -/
theorem common_spectra :
    Spectra (tree p z h) β (fun _ => value p z h) (-1 - 3*kappa p z h β)
      (Real.sqrt 3*skew p β) := by
  have hn := normalized_roots p z h β (value p z h)
  refine ⟨hn, ?_⟩
  rw [fderiv_normalizedDrift_eq_normalizedJacobian] at hn
  rw [← tied_propensity p z h β (value p z h),
    fderiv_relativeJointDrift _ _ _ (stationary p z h β).1, jointTangentJacobian_complexRoots, hn]
  rfl

/-- (E.28) including both added roots on the joint simplex tangent. -/
theorem singleton_spectra :
    Spectra (singletonTree z) β (fun _ => z / 2)
      (-1 - 3*z*(β : ℝ)/16) (Real.sqrt 3*(β : ℝ)/8) := by
  have hs := common_spectra singletonLaw z 0 β
  rw [singleton_value, (singleton_coefficients z β).1, (singleton_coefficients z β).2] at hs
  rw [singletonTree, show 3*z*(β : ℝ)/16 = 3*(z*(β : ℝ)/16) by ring,
    show Real.sqrt 3*(β : ℝ)/8 = Real.sqrt 3*((β : ℝ)/8) by ring]
  exact hs

/-- (E.29) including both added roots on the joint simplex tangent. -/
theorem ternary_spectra :
    Spectra (ternaryTree h) β (fun _ => h / 4)
      (-1 + 3*h*(β : ℝ)/64) (3*Real.sqrt 3*(β : ℝ)/16) := by
  have hs := common_spectra ternaryLaw 0 h β
  rw [ternary_value, (ternary_coefficients h β).1, (ternary_coefficients h β).2] at hs
  rw [ternaryTree, show -1 + 3*h*(β : ℝ)/64 = -1 - 3*(-h*(β : ℝ)/64) by ring,
    show 3*Real.sqrt 3*(β : ℝ)/16 = Real.sqrt 3*(3*(β : ℝ)/16) by ring]
  exact hs

/-- The two counts refer to the actual normalized and relative joint derivatives. -/
def Counts (T : ReducedTree (Fin 3)) (b : Sensitivity) (v : Valuation (Fin 3)) (n : ℕ) : Prop :=
  unstableRootCount (complexCharacteristicRoots (fderiv ℝ (normalizedDrift T b) v).toLinearMap) = n ∧
  unstableRootCount (complexCharacteristicRoots
    (fderiv ℝ (relativeJointDrift T b (v, shares)) 0).toLinearMap) = n

theorem Spectra.counts {T : ReducedTree (Fin 3)} {b : Sensitivity} {v : Valuation (Fin 3)}
    {x y : ℝ} (hs : Spectra T b v x y) : Counts T b v (if 0 < x then 2 else 0) := by
  rw [Counts, hs.1, hs.2]
  by_cases hx : 0 < x <;>
    norm_num [unstableRootCount, triple, Multiset.filter_add, Multiset.insert_eq_cons,
      Multiset.replicate_succ, Multiset.filter_singleton, hx]

/-- A common expanding root of the two actual field derivatives. -/
theorem Spectra.expanding {T : ReducedTree (Fin 3)} {b : Sensitivity} {v : Valuation (Fin 3)}
    {x y : ℝ} (hs : Spectra T b v x y) (hx : 0 < x) :
    ∃ w : ℂ, 0 < w.re ∧
      w ∈ complexCharacteristicRoots (fderiv ℝ (normalizedDrift T b) v).toLinearMap ∧
      w ∈ complexCharacteristicRoots (fderiv ℝ (relativeJointDrift T b (v, shares)) 0).toLinearMap := by
  rw [hs.1, hs.2]
  have hw : (⟨x,y⟩ : ℂ) ∈ triple (-1) x y := by simp [triple, Multiset.insert_eq_cons]
  exact ⟨⟨x,y⟩, hx, hw, Multiset.mem_add.mpr (.inl hw)⟩

theorem singleton_threshold (hz : z < 0) :
    0 < -1 - 3*z*(β : ℝ)/16 ↔ -16/(3*z) < (β : ℝ) := by
  rw [div_lt_iff_of_neg (show 3*z < 0 by linarith)]
  constructor <;> intro hx <;> linarith

theorem ternary_threshold (hh : 0 < h) :
    0 < -1 + 3*h*(β : ℝ)/64 ↔ 64/(3*h) < (β : ℝ) := by
  rw [div_lt_iff₀ (show 0 < 3*h by linarith)]
  constructor <;> intro hx <;> linarith

/-- E.7. For every finite sensitivity the exact unstable counts distinguish
the strict instability region from the boundary and the subcritical regime. -/
theorem intermediate_singletons (hz : z ∈ Set.Ioo (-1 : ℝ) 0) :
    Stationary (singletonTree z) β (fun _ => z/2) ∧
    Spectra (singletonTree z) β (fun _ => z/2) (-1 - 3*z*(β : ℝ)/16) (Real.sqrt 3*(β : ℝ)/8) ∧
    Counts (singletonTree z) β (fun _ => z/2) (if -16/(3*z) < (β : ℝ) then 2 else 0) := by
  refine ⟨singleton_equilibrium z β, singleton_spectra z β, ?_⟩
  simpa only [singleton_threshold z β hz.2] using (singleton_spectra z β).counts

/-- E.8. The size of the ternary payoff has no upper restriction. -/
theorem ternary_without_singletons (hh : 0 < h) :
    Stationary (ternaryTree h) β (fun _ => h/4) ∧
    Spectra (ternaryTree h) β (fun _ => h/4) (-1 + 3*h*(β : ℝ)/64) (3*Real.sqrt 3*(β : ℝ)/16) ∧
    Counts (ternaryTree h) β (fun _ => h/4) (if 64/(3*h) < (β : ℝ) then 2 else 0) := by
  refine ⟨ternary_equilibrium h β, ternary_spectra h β, ?_⟩
  simpa only [ternary_threshold h β hh] using (ternary_spectra h β).counts

theorem singleton_unstable (hz : z ∈ Set.Ioo (-1 : ℝ) 0) (hβ : -16/(3*z) < (β : ℝ)) :
    Counts (singletonTree z) β (fun _ => z/2) 2 := by
  simpa only [ite_eq_left hβ] using (intermediate_singletons z β hz).2.2

theorem ternary_unstable (hh : 0 < h) (hβ : 64/(3*h) < (β : ℝ)) :
    Counts (ternaryTree h) β (fun _ => h/4) 2 := by
  simpa only [ite_eq_left hβ] using (ternary_without_singletons h β hh).2.2

/-- The numerical case at the end of E.8. -/
theorem ternary_half :
    (-1 : ℝ) < 1/2 ∧ (1 : ℝ)/2 < 1 ∧ (64 : ℝ)/(3*(1/2)) = 128/3 ∧
    Counts (ternaryTree (1/2)) β (fun _ => 1/8) (if 128/3 < (β : ℝ) then 2 else 0) := by
  have hc := (ternary_without_singletons (1/2) β (by norm_num)).2.2
  norm_num at hc ⊢
  exact hc

end CQL.ExtraCycle
