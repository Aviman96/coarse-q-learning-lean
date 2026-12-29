module

public import CQL.Bayesian.FiniteLaws
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.WithBot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite relative entropy with extended values

A zero probability in the comparison law is allowed exactly where
there is no positive objective mass. The real expression alone is
used only in the finite regime. A plan with zero mixing mass contributes
nothing, even when its individual loss would be infinite.
-/

@[expose] public section
noncomputable section
namespace CQL.Bayesian
namespace Law

variable {I A : Type*} [Fintype I] [Fintype A]

def Covered (p q : Law I) : Prop := ∀ i, 0 < p.mass i → 0 < q.mass i

def divergence (p q : Law I) : ℝ :=
  ∑ i, p.mass i * (Real.log (p.mass i) - Real.log (q.mass i))

open scoped Classical in
def kl (p q : Law I) : WithTop ℝ :=
  if Covered p q then ↑(divergence p q) else ⊤

theorem finite_kl (p q : Law I) : p.kl q ≠ ⊤ ↔ Covered p q := by
  classical
  by_cases h : Covered p q <;> simp [kl,h]

private theorem coordinate {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : 0 < a → 0 < b) :
    a - b ≤ a * (Real.log a - Real.log b) ∧
    (a ≠ b → a - b < a * (Real.log a - Real.log b)) := by
  rcases ha.eq_or_lt with rfl | ha
  · simp only [zero_mul, zero_sub]
    exact ⟨neg_nonpos.mpr hb, fun hne => neg_neg_of_pos (lt_of_le_of_ne hb hne)⟩
  have hp := div_pos (h ha) ha
  have aux : a * (b / a - 1) = b - a := by
    rw [mul_sub, mul_div_cancel₀ _ ha.ne', mul_one]
  have log := Real.log_div (h ha).ne' ha.ne'
  constructor
  · have hh := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hp) ha.le
    rw [log, aux] at hh
    linarith
  · intro hn
    have hh := mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos hp
      (fun he => hn ((div_eq_one_iff_eq ha.ne').mp he).symm)) ha
    rw [log, aux] at hh
    linarith

theorem divergence_nonneg (p q : Law I) (h : Covered p q) : 0 ≤ p.divergence q := by
  have c := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => (coordinate (p.nonneg i) (q.nonneg i) (h i)).1)
  unfold divergence
  simpa only [Finset.sum_sub_distrib, total, sub_self] using c

theorem divergence_pos (p q : Law I) (h : Covered p q) (hne : p ≠ q) :
    0 < p.divergence q := by
  obtain ⟨i, hi⟩ : ∃ i, p.mass i ≠ q.mass i := by
    by_contra! h
    exact hne (ext h)
  have c := Finset.sum_lt_sum (s := Finset.univ)
    (fun j _ => (coordinate (p.nonneg j) (q.nonneg j) (h j)).1)
    ⟨i,Finset.mem_univ _,(coordinate (p.nonneg i) (q.nonneg i) (h i)).2 hi⟩
  unfold divergence
  simpa only [Finset.sum_sub_distrib, total, sub_self] using c

theorem divergence_zero (p q : Law I) (h : Covered p q) :
    p.divergence q = 0 ↔ p = q := by
  constructor
  · intro he
    by_contra hn
    exact (p.divergence_pos q h hn).ne' he
  · rintro rfl
    simp [divergence]

theorem self_kl (p : Law I) : p.kl p = 0 := by
  classical
  have h : p.Covered p := fun _ h => h
  simp [kl, h, divergence]

def FiniteRisk (α : Law A) (p q : A → Law I) : Prop :=
  ∀ a, 0 < α.mass a → (p a).Covered (q a)

def risk (α : Law A) (p q : A → Law I) : ℝ :=
  ∑ a, α.mass a * (p a).divergence (q a)

open scoped Classical in
def expectedKL (α : Law A) (p q : A → Law I) : WithTop ℝ :=
  if FiniteRisk α p q then ↑(risk α p q) else ⊤

theorem expected_finite (α : Law A) (p q : A → Law I) :
    expectedKL α p q ≠ ⊤ ↔ ∀ a, 0 < α.mass a → (p a).kl (q a) ≠ ⊤ := by
  classical
  simp only [finite_kl]
  change expectedKL α p q ≠ ⊤ ↔ FiniteRisk α p q
  by_cases h : FiniteRisk α p q <;> simp [expectedKL, h]

end Law
end CQL.Bayesian
