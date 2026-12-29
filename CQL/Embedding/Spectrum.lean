module

public import CQL.Embedding.Fields
public import CQL.Examples.RobustFocus

/-!
# The two spectra on the enlarged fixed support

December 24, lines 5523–5553. The normalized Jacobian admits a rectangular
factorization after adding the identity. Interchanging the factors removes
the singleton coordinates. The relative joint spectrum then follows from
the zero-sum frequency tangent calculation.
-/

@[expose] public section
noncomputable section

namespace CQL.Embedding
open Cycling Cycling.Robust Polynomial
open scoped ComplexConjugate

variable {k : ℕ} (p : Table k) (β : Sensitivity) (v : Valuation (Labels k))

def leftLinear (k : ℕ) : Valuation (Labels k) →L[ℝ] Valuation Classes :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (.inl i)

def includeLinear (k : ℕ) : Valuation Classes →L[ℝ] Valuation (Labels k) :=
  ContinuousLinearMap.pi (Sum.elim (fun i => ContinuousLinearMap.proj i) (fun _ => 0))

theorem hasFDerivAt_liftValues (w : Valuation Classes) :
    HasFDerivAt (liftValues p) (includeLinear k) w := by
  apply hasFDerivAt_pi.mpr
  rintro (s | j)
  · exact (ContinuousLinearMap.proj s : Valuation Classes →L[ℝ] ℝ).hasFDerivAt
  · exact hasFDerivAt_const (prize p j) w

private theorem shift {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (L : Module.End ℝ E) :
    (L - 1).charpoly = L.charpoly.comp (X + 1) := by
  simpa only [one_smul, map_one] using LinearMap.charpoly_sub_smul L 1

private theorem factor (D : Valuation Classes →ₗ[ℝ] Valuation (Labels k))
    (Q : Valuation (Labels k) →ₗ[ℝ] Valuation Classes) :
    (D.comp Q - 1).charpoly = (Q.comp D - 1).charpoly * (X + 1)^k := by
  let e := Pi.basisFun ℝ (Labels k)
  let f := Pi.basisFun ℝ Classes
  have hn : Fintype.card Classes ≤ Fintype.card (Labels k) := by
    rw [card_labels]
    simp [Classes]
  have ho : Fintype.card (Labels k) - Fintype.card Classes = k := by
    rw [card_labels]
    simp [Classes]
  have hc : (D.comp Q).charpoly = X ^ k * (Q.comp D).charpoly := by
    rw [← LinearMap.charpoly_toMatrix _ e, ← LinearMap.charpoly_toMatrix _ f,
      LinearMap.toMatrix_comp e f e, LinearMap.toMatrix_comp f e f,
      Matrix.charpoly_mul_comm_of_le _ _ hn, ho]
  rw [shift, shift, hc, mul_comp, pow_comp, X_comp, mul_comm]

theorem normalized_charpoly :
    (fderiv ℝ (normalizedDrift (enlarged p) β) v).toLinearMap.charpoly =
      (fderiv ℝ (normalizedDrift (core p).tree β) (left v)).toLinearMap.charpoly * (X + 1)^k := by
  let A := assessmentDerivative (core p).tree β (left v)
  let D := (includeLinear k).comp A
  have hd : HasFDerivAt (normalizedDrift (enlarged p) β)
      (D.comp (leftLinear k) - ContinuousLinearMap.id ℝ _) v := by
    have hg : HasFDerivAt (liftValues p ∘ assessment (core p).tree β) D (left v) :=
      (hasFDerivAt_liftValues p _).comp _ (hasFDerivAt_assessment _ _ _)
    rw [show normalizedDrift (enlarged p) β =
      (liftValues p ∘ assessment (core p).tree β) ∘ left - id from
        funext fun u => congrArg (· - u) (assessment_split p β u)]
    exact (hg.comp v (leftLinear k).hasFDerivAt).sub (hasFDerivAt_id v)
  rw [hd.fderiv, (hasFDerivAt_normalizedDrift _ _ _).fderiv]
  exact factor D.toLinearMap (leftLinear k).toLinearMap

theorem normalized_roots :
    complexCharacteristicRoots (fderiv ℝ (normalizedDrift (enlarged p) β) v).toLinearMap =
      complexCharacteristicRoots
        (fderiv ℝ (normalizedDrift (core p).tree β) (left v)).toLinearMap +
      Multiset.replicate k (-1) := by
  have hx : (X + 1 : Polynomial ℝ) ≠ 0 := by simpa using X_add_C_ne_zero (1 : ℝ)
  have hr : (X + 1 : Polynomial ℝ).aroots ℂ = {-1} := by
    rw [aroots_def, Polynomial.map_add, map_X, Polynomial.map_one, ← C_1, roots_X_add_C]
  rw [complexCharacteristicRoots, normalized_charpoly, aroots_mul
    (mul_ne_zero (LinearMap.charpoly_monic _).ne_zero (pow_ne_zero _ hx)), aroots_pow, hr,
    Multiset.nsmul_singleton]
  rfl

theorem joint_roots (hv : IsSVE (enlarged p) β v) :
    complexCharacteristicRoots
      (fderiv ℝ (relativeJointDrift (enlarged p) β (v, propensity (enlarged p) β v)) 0).toLinearMap =
      complexCharacteristicRoots
        (fderiv ℝ (normalizedDrift (core p).tree β) (left v)).toLinearMap +
      Multiset.replicate (2 + 2 * k) (-1) := by
  rw [fderiv_relativeJointDrift _ _ _ hv, jointTangentJacobian_complexRoots,
    ← fderiv_normalizedDrift_eq_normalizedJacobian, normalized_roots, add_assoc,
    ← Multiset.replicate_add, card_labels, show k + (3 + k - 1) = 2 + 2 * k by omega]

/-- Linear instability in each of the actual fields, with the same expanding root. -/
def BothUnstable : Prop :=
  ∃ z : ℂ, 0 < z.re ∧
    z ∈ complexCharacteristicRoots (fderiv ℝ (normalizedDrift (enlarged p) β) v).toLinearMap ∧
    z ∈ complexCharacteristicRoots
      (fderiv ℝ (relativeJointDrift (enlarged p) β (v, propensity (enlarged p) β v)) 0).toLinearMap

theorem unstable (hv : IsSVE (enlarged p) β v)
    (h : SourceInstability (core p) β (left v)) : BothUnstable p β v := by
  obtain ⟨z,hz,hmem,_⟩ := h.both_unstable
  unfold BothUnstable
  rw [normalized_roots, joint_roots p β v hv]
  exact ⟨z,hz,Multiset.mem_add.mpr (Or.inl hmem),Multiset.mem_add.mpr (Or.inl hmem)⟩

/-- A common threshold and open core neighborhood work for all finite
extensions, including the empty extension. -/
theorem uniform_instability :
    ∃ U : Set Θ, IsOpen U ∧ plus ∈ U ∧ ∃ b : Sensitivity, 0 < b ∧
      ∀ k : ℕ, ∀ p : Table k, core p ∈ U → ∀ β ≥ b,
        (∃! v, IsSVE (enlarged p) β v) ∧
        ∀ v, IsSVE (enlarged p) β v → BothUnstable p β v := by
  obtain ⟨U, hU, hp, b, hb, hall⟩ := uniform_source_instability
  refine ⟨U, hU, hp, b, hb, ?_⟩
  intro k p hc β hβ
  obtain ⟨hu, hs⟩ := hall (core p) hc β hβ
  exact ⟨unique_sve p β hu, fun v hv => unstable p β v hv (hs _ ((sve_iff p β v).mp hv).1)⟩

end CQL.Embedding
