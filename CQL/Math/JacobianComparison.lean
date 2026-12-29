module

public import CQL.Math.JacobianIntegral
public import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# Comparing Jacobians under compact changes

We integrate the difference. Neither individual density has to be
integrable, and a different compact set can be used in each row.
-/

@[expose] public section
noncomputable section
namespace CQL.Orientation
open Equiv MeasureTheory
open scoped ContDiff

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {u v : Rows ι} {i : ι}

private theorem minor_agree (hs : ∀ j, j ≠ i → u j = v j) (σ : Perm ι) (x : Space ι) :
    minorTerm u i σ x = minorTerm v i σ x := by
  apply Finset.prod_congr rfl
  intro j hj
  rw [hs j (Finset.mem_erase.mp hj).1]

private theorem change_one (hu : Smooth u) (hv : Smooth v) (hs : ∀ j, j ≠ i → u j = v j)
    (hc : HasCompactSupport (u i - v i)) :
    Integrable (density u - density v) ∧ (∫ x, density u x - density v x) = 0 := by
  let w := Function.update u i (u i - v i)
  have he : w i = u i - v i := Function.update_self _ _ _
  have hn : ∀ j, j ≠ i → w j = u j := fun j hj => Function.update_of_ne hj _ _
  have hw : Smooth w := by
    intro j
    by_cases hj : j = i
    · rw [hj, he]
      exact (hu i).sub (hv i)
    · rw [hn j hj]
      exact hu j
  have hcw : HasCompactSupport (w i) := he.symm ▸ hc
  have hd : density u - density v = density w := by
    funext x
    rw [Pi.sub_apply, expand, expand, expand, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro σ _
    rw [← mul_sub]
    congr 1
    rw [term_eq u σ i, term_eq v σ i, term_eq w σ i,
      minor_agree hn, ← minor_agree hs, ← mul_sub, he]
    unfold part
    rw [fderiv_sub ((hu i).differentiable (by simp) x)
      ((hv i).differentiable (by simp) x)]
    rfl
  change Integrable (density u - density v) ∧ (∫ x, (density u - density v) x) = 0
  rw [hd]
  exact ⟨hw.integrable_density hcw, hw.zero_integral hcw⟩

private theorem change_finite (s : Finset ι) (hu : Smooth u) (hv : Smooth v)
    (hs : ∀ j ∉ s, u j = v j) (hc : ∀ j, HasCompactSupport (u j - v j)) :
    Integrable (density u - density v) ∧ (∫ x, (density u - density v) x) = 0 := by
  induction s using Finset.induction_on generalizing u with
  | empty =>
    have : u = v := funext fun j => hs j (by simp)
    subst u
    simp
  | @insert i t _hi ih =>
    let w := Function.update u i (v i)
    have he : w i = v i := Function.update_self _ _ _
    have hn : ∀ j, j ≠ i → w j = u j := fun j hj => Function.update_of_ne hj _ _
    have hw : Smooth w := by
      intro j
      by_cases hj : j = i
      · rw [hj, he]
        exact hv i
      · rw [hn j hj]
        exact hu j
    obtain ⟨hl, el⟩ := change_one hu hw (fun j hj => (hn j hj).symm)
      (by rw [he]; exact hc i)
    obtain ⟨hr, er⟩ := ih hw (by
      intro j hj
      by_cases h : j = i
      · exact h.symm ▸ he
      · rw [hn j h, hs j (by simp [h, hj])]) (by
      intro j
      by_cases h : j = i
      · rw [h, he, sub_self]
        exact HasCompactSupport.zero
      · rw [hn j h]
        exact hc j)
    change (∫ x, (density u - density w) x) = 0 at el
    have e : density u - density v =
        (density u - density w) + (density w - density v) := by abel
    rw [e]
    refine ⟨hl.add hr, ?_⟩
    simp only [Pi.add_apply, integral_add hl hr, el, er, add_zero]

theorem Smooth.integral_difference (hu : Smooth u) (hv : Smooth v)
    (hc : ∀ j, HasCompactSupport (u j - v j)) :
    Integrable (density u - density v) ∧ (∫ x, density u x - density v x) = 0 :=
  change_finite Finset.univ hu hv (by simp) hc

end CQL.Orientation
