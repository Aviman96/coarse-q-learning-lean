module

public import CQL.Math.LogDerivationSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Differentiating a relation of logarithmic forms

The commutator is another derivation over the constant field.
Consequently the subspace of relations is stable under coefficientwise
differentiation. The result uses the exponential equation only at the
specified coordinates.
-/

@[expose] public section
noncomputable section
namespace CQL.ExpTangent
variable {C K : Type*} [Field C] [Field K] [Algebra C K]
  (D δ : Derivation C K K)

theorem form_derivative {z x : K} (hn : z ≠ 0) (hd : D z = z * D x) :
    D (logD δ z - δ x) = logD ⁅D,δ⁆ z - ⁅D,δ⁆ x := by
  simp only [logD,map_sub,D.leibniz_div,Derivation.commutator_apply,hd,δ.leibniz,smul_eq_mul]
  field_simp
  ring

variable {ι : Type*} [Fintype ι] (x z : ι → K)

def IsRelation (C : Type*) [Field C] [Algebra C K] (x z c : ι → K) : Prop :=
  ∀ δ : Derivation C K K, ∑ i, c i * (logD δ (z i) - δ (x i)) = 0

theorem IsRelation.smul {c : ι → K} (h : IsRelation C x z c) (a : K) :
    IsRelation C x z (fun i => a * c i) := by
  intro η
  simp only [mul_assoc,← Finset.mul_sum,h η,mul_zero]

theorem IsRelation.derivative {c : ι → K} (h : IsRelation C x z c)
    (hnz : ∀ i, z i ≠ 0) (hd : ∀ i, D (z i) = z i * D (x i)) :
    IsRelation C x z (fun i => D (c i)) := by
  intro η
  have he := congrArg D (h η)
  rw [map_sum,map_zero] at he
  have hs (i : ι) :
      D (c i * (logD η (z i) - η (x i))) =
        c i * (logD ⁅D,η⁆ (z i) - ⁅D,η⁆ (x i)) + D (c i) * (logD η (z i) - η (x i)) := by
    rw [D.leibniz,form_derivative D η (hnz i) (hd i),smul_eq_mul,smul_eq_mul,
      mul_comm _ (D (c i))]
  simp only [hs,Finset.sum_add_distrib,h ⁅D,η⁆,zero_add] at he
  exact he

end CQL.ExpTangent
