module

public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Eliminating an arbitrary coordinate

December 24, lines 3073–3081. View the other variables as coefficients.
A common factor over their fraction field would yield a primitive common
factor over the original ring by Gauss's lemma. Clear the denominators of
a Bézout identity over that field. This proves an elimination statement
for every coordinate without a generic change of variables.
-/

@[expose] public section
noncomputable section
namespace CQL.BlockDeterminants
open Polynomial IsLocalization
open scoped nonZeroDivisors
variable {A K : Type*} [CommRing A] [IsDomain A] [NormalizedGCDMonoid A]
    [Field K] [Algebra A K] [IsFractionRing A K]

private theorem relatively_prime_over_field {p q : A[X]} (h : IsRelPrime p q) :
    IsCoprime (p.map (algebraMap A K)) (q.map (algebraMap A K)) := by
  refine IsRelPrime.isCoprime ?_
  intro u hp hq
  have inj := Polynomial.map_injective (algebraMap A K) (IsFractionRing.injective A K)
  by_cases hu : u = 0
  · subst u
    have ep : p = 0 := inj (by simpa using zero_dvd_iff.mp hp)
    have eq : q = 0 := inj (by simpa using zero_dvd_iff.mp hq)
    subst p q
    exact (not_isUnit_zero (h (dvd_refl 0) (dvd_refl 0))).elim
  obtain ⟨a,ha,hmap⟩ := integerNormalization_spec A⁰ u
  have hm := Polynomial.map_dvd (algebraMap A K) (integerNormalization A⁰ u).primPart_dvd
  rw [hmap,Algebra.smul_def,Polynomial.algebraMap_apply] at hm
  have hut : IsUnit (algebraMap A K a) := isUnit_iff_ne_zero.mpr
    ((map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr (nonZeroDivisors.ne_zero ha))
  replace hm := (hut.map (C : K →+* K[X])).dvd_mul_left.mp hm
  have prim := (integerNormalization A⁰ u).isPrimitive_primPart
  exact Polynomial.isUnit_or_eq_zero_of_isUnit_integerNormalization_primPart (R := A) hu
    (h (prim.dvd_of_fraction_map_dvd_fraction_map (hm.trans hp))
      (prim.dvd_of_fraction_map_dvd_fraction_map (hm.trans hq)))

private theorem common_projection (K : Type*) [Field K] [Algebra A K] [IsFractionRing A K]
    {p q : A[X]} (h : IsRelPrime p q) :
    ∃ (a : A) (f g : A[X]), a ≠ 0 ∧ f*p+g*q = C a := by
  obtain ⟨F,G,he⟩ := relatively_prime_over_field (K:=K) h
  obtain ⟨a,ha,hF⟩ := integerNormalization_spec A⁰ F
  obtain ⟨b,hb,hG⟩ := integerNormalization_spec A⁰ G
  refine ⟨a*b,C b * integerNormalization A⁰ F,C a * integerNormalization A⁰ G,
    mul_ne_zero (nonZeroDivisors.ne_zero ha) (nonZeroDivisors.ne_zero hb),?_⟩
  apply Polynomial.map_injective (algebraMap A K) (IsFractionRing.injective A K)
  simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,hF,hG,
    Algebra.smul_def,Polynomial.algebraMap_apply,map_mul]
  rw [← mul_assoc,← mul_assoc,mul_comm (C (algebraMap A K b)) (C (algebraMap A K a)),
      mul_assoc (C (algebraMap A K a) * C (algebraMap A K b)),
      mul_assoc (C (algebraMap A K a) * C (algebraMap A K b)),← mul_add,he,mul_one]

/-- Every codimension-one coordinate projection satisfies a proper polynomial equation. -/
theorem eliminate_coordinate {σ : Type*} {p q : MvPolynomial σ K} (h : IsRelPrime p q)
    (j : σ) : ∃ f : MvPolynomial {i // i ≠ j} K, f ≠ 0 ∧
      ∀ x : σ → K, MvPolynomial.eval x p = 0 → MvPolynomial.eval x q = 0 →
         MvPolynomial.eval (fun i => x i.val) f = 0 := by
  classical
  let τ := {i // i ≠ j}
  let E := Equiv.optionSubtypeNe j
  let : NormalizedGCDMonoid (MvPolynomial τ K) := Classical.choice inferInstance
  let e := (MvPolynomial.renameEquiv K E.symm).trans (MvPolynomial.optionEquivLeft K τ)
  have hc : IsRelPrime (e p) (e q) := by
    refine IsRelPrime.of_map e.symm ?_
    simpa only [AlgEquiv.symm_apply_apply] using h
  obtain ⟨f,g,k,hf,H⟩ := common_projection (FractionRing (MvPolynomial τ K)) hc
  refine ⟨f,hf,?_⟩
  intro x hp hq
  let y (i : τ) := x i.val
  let ψ := Polynomial.eval₂RingHom (MvPolynomial.eval y) (x j)
  have eval (P : MvPolynomial σ K) : ψ (e P) = MvPolynomial.eval x P := by
    change Polynomial.eval₂ (MvPolynomial.eval y) (x j)
      ((MvPolynomial.optionEquivLeft K τ) (MvPolynomial.rename E.symm P)) = _
    rw [← Polynomial.eval_map,← MvPolynomial.optionEquivLeft_elim_eval,
      MvPolynomial.eval_rename]
    have eq : (fun t : Option τ => t.elim (x j) y) ∘ E.symm = x := by
      funext i
      by_cases hi : i = j
      · subst i
        simp [E]
      · simp [E,Equiv.optionSubtypeNe_symm_of_ne hi,y]
    rw [eq]
  have hev := congrArg ψ H
  rw [map_add,map_mul,map_mul,eval,eval,hp,hq,mul_zero,mul_zero,zero_add] at hev
  simpa only [ψ,Polynomial.coe_eval₂RingHom,eval₂_C] using hev.symm

end CQL.BlockDeterminants
