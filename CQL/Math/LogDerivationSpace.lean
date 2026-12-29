module

public import CQL.Math.LogExtension
public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.Derivation.Lie
public import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.RankNullity

/-!
# Derivation coordinates in a finite extension

A derivation over the full field of constants is determined by its
values at any tuple over which the field is algebraic. In particular
the logarithmic differential forms of the selected tuple admit a
nonzero simultaneous relation, since the distinguished derivation
annihilates them all.
-/

@[expose] public section
noncomputable section
namespace CQL.ExpTangent
open Set IntermediateField Polynomial
variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
theorem vanish_algebraic {C : Type*} [Field C] [CharZero C] [Algebra C K]
    (δ : Derivation C K K) {u : K} (hu : IsAlgebraic C u) : δ u = 0 := by
  have hp := PerfectField.separable_of_irreducible (minpoly.irreducible hu.isIntegral)
  have hn := hp.aeval_derivative_ne_zero (minpoly.aeval C u)
  have h := δ.map_aeval (minpoly C u) u
  rw [minpoly.aeval,map_zero,smul_eq_mul] at h
  exact (mul_eq_zero.mp h.symm).resolve_left hn

theorem transcendental_of_nonzero (D : Derivation ℚ K K) {u : K} (hu : D u ≠ 0) :
    Transcendental (constants D) u :=
  fun h => hu (vanish_algebraic (overConstants D) h)

variable {C : Subfield K} {ι : Type*} (z : ι → K)

omit [CharZero K] in
theorem kill_adjoin (δ : Derivation C K K) (h : ∀ i, δ (z i) = 0) :
    ∀ a ∈ adjoin C (range z), δ a = 0 := by
  intro a ha
  change a ∈ Subfield.closure (range (algebraMap (↥C) K) ∪ range z) at ha
  induction ha using Subfield.closure_induction with
  | mem a ha =>
    rcases ha with (⟨c,rfl⟩|⟨i,rfl⟩)
    · exact δ.map_algebraMap _
    · exact h i
  | one => exact δ.map_one_eq_zero
  | add a b _ _ ha hb => rw [map_add,ha,hb,zero_add]
  | neg a _ ha => rw [map_neg,ha,neg_zero]
  | mul a b _ _ ha hb => rw [δ.leibniz,ha,hb,smul_zero,smul_zero,zero_add]
  | inv a _ ha => rw [δ.leibniz_inv,ha,smul_zero]

theorem kill_field (hf : FiniteDimensional (adjoin C (range z)) K)
    (δ : Derivation C K K) (h : ∀ i, δ (z i) = 0) : δ = 0 := by
  let P := adjoin C (range z)
  let d : Derivation P K K := Derivation.mk' {
    toFun := δ
    map_add' := δ.map_add
    map_smul' := by
      intro c a
      change δ ((c : K) * a) = (c : K) * δ a
      rw [δ.leibniz,kill_adjoin z δ h c c.property,smul_zero,add_zero,smul_eq_mul] }
    δ.leibniz
  ext a
  exact vanish_algebraic d (Algebra.IsAlgebraic.isAlgebraic a)

def evaluation (C : Subfield K) (z : ι → K) : Derivation C K K →ₗ[K] (ι → K) where
  toFun δ i := δ (z i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem evaluation_injective (hf : FiniteDimensional (adjoin C (range z)) K) :
    Function.Injective (evaluation C z) := by
  intro δ η he
  apply sub_eq_zero.mp
  exact kill_field z hf (δ-η) fun i => sub_eq_zero.mpr (congrFun he i)

def forms (C : Subfield K) (x z : ι → K) : Derivation C K K →ₗ[K] (ι → K) where
  toFun δ i := logD δ (z i) - δ (x i)
  map_add' a b := by
    funext i
    simp only [logD,add_apply,Pi.add_apply,add_div]
    abel
  map_smul' a b := by
    funext i
    simp only [logD,smul_apply,Pi.smul_apply,RingHom.id_apply,smul_eq_mul,
      mul_sub,mul_div_assoc]

end CQL.ExpTangent
