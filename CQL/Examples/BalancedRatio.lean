module

public import CQL.Examples.BalancedTaylor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Two terms and a continuous last coefficient for a scaled ratio

Write N=A₀+sA₁+s²A₂(s) and D=B₀+sB₁+s²B₂(s).
For U=A₀/B₀ and V=(A₁-UB₁)/B₀, the remainder of N/D after
U+sV is s² times (A₂-UB₂-V(B₁+sB₂))/D. All identities are
algebraic and no differentiability of a remainder is assumed.
-/

@[expose] public section
noncomputable section
namespace CQL.Examples.BalancedExample
open Real

variable (u v c d k : ℝ)

def den (s x y : ℝ) := c * exp (s*x) + d * exp (s*y) + k

def ratio (s x y : ℝ) := (u * quotient s x + v * quotient s y) / den c d k s x y
def lead (x y : ℝ) := (u*x + v*y) / (c+d+k)
def nextTerm (x y : ℝ) :=
  ((u*x^2 + v*y^2)/2 - lead u v c d k x y * (c*x+d*y)) / (c+d+k)
def tailTerm (s x y : ℝ) :=
  u*x^3*remainder (s*x) + v*y^3*remainder (s*y)
def lastTerm (s x y : ℝ) :=
  (tailTerm u v s x y - lead u v c d k x y * ((c*x^2+d*y^2)/2 + s*tailTerm c d s x y) -
    nextTerm u v c d k x y * (c*quotient s x + d*quotient s y)) / den c d k s x y

private theorem division {n₀ n₁ n₂ d₀ d₁ d₂ D s U V N : ℝ}
    (hn : N = n₀ + s*n₁ + s^2*n₂) (hd : D = d₀ + s*d₁ + s^2*d₂) (hD : D ≠ 0)
    (hu : U*d₀ = n₀) (hv : V*d₀ = n₁ - U*d₁) :
    N/D = U + s*V + s^2*((n₂ - U*d₂ - V*(d₁+s*d₂))/D) := by
  field_simp
  rw [hn, hd]
  linear_combination -hu - s*hv

theorem ratio_identity {s x y : ℝ} (h : c+d+k ≠ 0) (hn : den c d k s x y ≠ 0) :
    ratio u v c d k s x y =
      lead u v c d k x y + s*nextTerm u v c d k x y + s^2*lastTerm u v c d k s x y := by
  have hd : c*quotient s x + d*quotient s y =
      c*x+d*y + s*((c*x^2+d*y^2)/2 + s*tailTerm c d s x y) := by
    unfold quotient tailTerm
    ring
  unfold ratio lastTerm
  rw [hd]
  apply division (n₀ := u*x+v*y) (n₁ := (u*x^2+v*y^2)/2) (d₀ := c+d+k) _ _ hn
  · exact div_mul_cancel₀ _ h
  · exact div_mul_cancel₀ _ h
  · unfold quotient tailTerm
    ring
  · unfold den
    rw [← quotient_exp,← quotient_exp]
    linear_combination s*hd

theorem last_continuous (h : c+d+k ≠ 0) (x y : ℝ) :
    ContinuousAt (fun p : (ℝ × ℝ) × ℝ => lastTerm u v c d k p.2 p.1.1 p.1.2) ((x,y),0) := by
  have h₁ : ContinuousAt (fun p : (ℝ × ℝ) × ℝ => remainder (p.2*p.1.1)) ((x,y),0) :=
    ContinuousAt.comp (f := fun p : (ℝ × ℝ) × ℝ => p.2*p.1.1)
      (g := remainder) (x := ((x,y),0)) (by simpa using remainder_continuous) (by fun_prop)
  have h₂ : ContinuousAt (fun p : (ℝ × ℝ) × ℝ => remainder (p.2*p.1.2)) ((x,y),0) :=
    ContinuousAt.comp (f := fun p : (ℝ × ℝ) × ℝ => p.2*p.1.2)
      (g := remainder) (x := ((x,y),0)) (by simpa using remainder_continuous) (by fun_prop)
  unfold lastTerm tailTerm nextTerm lead den quotient
  fun_prop (disch := simp [h])

end CQL.Examples.BalancedExample
