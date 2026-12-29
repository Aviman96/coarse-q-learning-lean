module

public import CQL.Math.ExpTangentObstruction
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Constant field and logarithmic derivatives

An auxiliary argument for December B.1(i). The ambient derivation is
over the rationals. We first recover its *actual* constant field and
then work over that field. In particular there is no assumption that
the originally chosen real parameters exhaust the constants.
-/

@[expose] public section
noncomputable section
namespace CQL.ExpTangent
open Set
variable {K : Type*} [Field K] [CharZero K] (D : Derivation ℚ K K)

def constants : Subfield K where
  carrier := {a | D a = 0}
  zero_mem' := D.map_zero
  one_mem' := D.map_one_eq_zero
  add_mem' := by
    intro x y hx hy
    exact (D.map_add x y).trans ((congrArg₂ (· + ·) hx hy).trans (zero_add _))
  neg_mem' := by
    intro x hx
    exact (map_neg D x).trans ((congrArg Neg.neg hx).trans neg_zero)
  mul_mem' := by
    intro x y hx hy
    change D x = 0 at hx
    change D y = 0 at hy
    change D (x*y) = 0
    rw [D.leibniz,hx,hy,smul_zero,smul_zero,zero_add]
  inv_mem' := by
    intro x hx
    change D x = 0 at hx
    change D x⁻¹ = 0
    rw [D.leibniz_inv,hx,smul_zero]

theorem mem_constants (a : K) : a ∈ constants D ↔ D a = 0 := Iff.rfl

def overConstants : Derivation (constants D) K K :=
  Derivation.mk' {
    toFun := D
    map_add' := D.map_add
    map_smul' := by
      intro c a
      change D ((c : K) * a) = (c : K) * D a
      rw [D.leibniz,(mem_constants D c).mp c.property,smul_zero,add_zero,smul_eq_mul] }
    D.leibniz

theorem overConstants_apply (a : K) : overConstants D a = D a := rfl

section Logarithms
variable {F L : Type*} [Field F] [Field L] [Algebra F L] (δ : Derivation F L L)

def logD (z : L) : L := δ z / z

theorem logD_eq_zero (z : L) : logD δ z = 0 ↔ δ z = 0 := by
  by_cases hz : z = 0
  · simp [logD,hz]
  · simp [logD,hz]

theorem logD_mul {a b : L} (ha : a ≠ 0) (hb : b ≠ 0) :
    logD δ (a*b) = logD δ a + logD δ b := by
  simp only [logD,δ.leibniz,smul_eq_mul]
  field_simp
  ring

theorem logD_div {a b : L} (ha : a ≠ 0) (hb : b ≠ 0) :
    logD δ (a/b) = logD δ a - logD δ b := by
  simp only [logD,δ.leibniz_div,smul_eq_mul]
  field_simp

theorem logD_zpow {a : L} (ha : a ≠ 0) (n : ℤ) :
    logD δ (a^n) = n • logD δ a := by
  simp only [logD,δ.leibniz_zpow,smul_eq_mul,zsmul_eq_mul,zpow_sub₀ ha,zpow_one]
  field_simp

theorem logD_prod {ι : Type*} (s : Finset ι) (z : ι → L) (hz : ∀ i, z i ≠ 0) :
    logD δ (∏ i ∈ s, z i) = ∑ i ∈ s, logD δ (z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [logD,Derivation.map_one_eq_zero]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi,
      logD_mul δ (hz i) (Finset.prod_ne_zero_iff.mpr fun j _ => hz j),ih]

variable {ι : Type*} [Fintype ι]

def monomial (z : ι → L) (a : ι → ℤ) : L := ∏ i, z i ^ a i

theorem monomial_ne {z : ι → L} (hz : ∀ i, z i ≠ 0) (a : ι → ℤ) :
    monomial z a ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (hz i)

theorem logD_monomial {z : ι → L} (hz : ∀ i, z i ≠ 0) (a : ι → ℤ) :
    logD δ (monomial z a) = ∑ i, a i • logD δ (z i) := by
  rw [monomial,logD_prod δ _ _ (fun i => zpow_ne_zero _ (hz i))]
  exact Finset.sum_congr rfl fun i _ => logD_zpow δ (hz i) _

end Logarithms
end CQL.ExpTangent
