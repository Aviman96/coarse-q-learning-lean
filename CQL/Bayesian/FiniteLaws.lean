module

public import CQL.Core.Equilibrium
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring

/-!
# Finite probability laws with possibly different supports

The spaces in Appendix H are finite. A probability may vanish even
on an objective reward, and support is specified using strict positivity.
-/

@[expose] public section
noncomputable section
namespace CQL.Bayesian

structure Law (I : Type*) [Fintype I] where
  mass : I → ℝ
  nonneg : ∀ i, 0 ≤ mass i
  total : ∑ i, mass i = 1

namespace Law

variable {I : Type*} [Fintype I]

@[ext] theorem ext {p q : Law I} (h : ∀ i, p.mass i = q.mass i) : p = q := by
  cases p
  cases q
  congr
  exact funext h

theorem le_one (p : Law I) (i : I) : p.mass i ≤ 1 :=
  (Finset.single_le_sum (f := p.mass) (fun j _ => p.nonneg j) (Finset.mem_univ i)).trans_eq p.total

theorem exists_pos (p : Law I) : ∃ i, 0 < p.mass i := by
  by_contra! h
  have he := Finset.sum_nonpos (s := Finset.univ) (fun i _ => h i)
  rw [p.total] at he
  exact one_pos.not_ge he

theorem sum_pos (p : Law I) (f : I → ℝ) (hf : ∀ i, 0 ≤ f i) :
    0 < ∑ i, p.mass i * f i ↔ ∃ i, 0 < p.mass i ∧ 0 < f i := by
  constructor
  · intro h
    by_contra! hn
    apply h.not_ge
    apply Finset.sum_nonpos
    intro i _
    rcases (p.nonneg i).eq_or_lt with he | hp
    · simp [← he]
    exact mul_nonpos_of_nonneg_of_nonpos hp.le (hn i hp)
  · rintro ⟨i, hi, hfi⟩
    exact (mul_pos hi hfi).trans_le (Finset.single_le_sum
      (f := fun j => p.mass j * f j) (fun j _ => mul_nonneg (p.nonneg j) (hf j))
      (Finset.mem_univ i))

variable [DecidableEq I] {J : I → Type*} [∀ i, Fintype (J i)]

def product (p : ∀ i, Law (J i)) : Law (∀ i, J i) where
  mass x := ∏ i, (p i).mass (x i)
  nonneg x := Finset.prod_nonneg (fun i _ => (p i).nonneg (x i))
  total := by
    rw [← Fintype.prod_sum (fun i j => (p i).mass j)]
    simp [Law.total]

theorem product_eval (p : ∀ i, Law (J i)) (i : I) (f : J i → ℝ) :
    ∑ x, (product p).mass x * f (x i) = ∑ j, (p i).mass j * f j := by
  let g (k : I) (y : J k) : ℝ := if h : k = i then f (h ▸ y) else 1
  have eg (x : ∀ k, J k) : ∏ k, g k (x k) = f (x i) := by
    rw [Finset.prod_eq_single i]
    · simp [g]
    · intro k _ h
      simp [g,h]
    · simp
  calc
    _ = ∑ x : ∀ k, J k, ∏ k, ((p k).mass (x k) * g k (x k)) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.prod_mul_distrib, eg]
      rfl
    _ = ∏ k, ∑ j, ((p k).mass j * g k j) :=
      (Fintype.prod_sum (fun k j => (p k).mass j * g k j)).symm
    _ = _ := by
      rw [Finset.prod_eq_single i]
      · simp [g]
      · intro k _ h
        simp [g,h,Law.total]
      · simp

end Law
end CQL.Bayesian
