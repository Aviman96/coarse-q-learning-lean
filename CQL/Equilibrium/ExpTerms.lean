module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Real exponential terms with parameters

One distinguished nonnegative real coordinate and any finite list of
unrestricted real coordinates are allowed. Division means the total
field operation with inverse zero at zero. Its graph is definable by
two field cases. No closure property of a projection is assumed here.
-/

@[expose] public section
noncomputable section
namespace CQL.RealExp
open scoped NNReal
open Set

abbrev Domain (I : Type*) := ℝ≥0 × (I → ℝ)

inductive Term {I : Type*} : (Domain I → ℝ) → Prop where
  | parameter (a : ℝ) : Term (fun _ => a)
  | base : Term (fun x => (x.1 : ℝ))
  | coord (i : I) : Term (fun x => x.2 i)
  | add {f g} : Term f → Term g → Term (fun x => f x + g x)
  | mul {f g} : Term f → Term g → Term (fun x => f x * g x)
  | sub {f g} : Term f → Term g → Term (fun x => f x - g x)
  | div {f g} : Term f → Term g → Term (fun x => f x / g x)
  | exp {f} : Term f → Term (fun x => Real.exp (f x))

variable {I J : Type*}

theorem Term.sum (s : Finset J) {f : Domain I → J → ℝ}
    (h : ∀ i ∈ s, Term (fun x => f x i)) : Term (fun x => ∑ i ∈ s, f x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Term.parameter (I := I) 0)
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem Term.prod (s : Finset J) {f : Domain I → J → ℝ}
    (h : ∀ i ∈ s, Term (fun x => f x i)) : Term (fun x => ∏ i ∈ s, f x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Term.parameter (I := I) 1)
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).mul
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem Term.det [Fintype J] [DecidableEq J] {M : Domain I → Matrix J J ℝ}
    (h : ∀ i j, Term (fun x => M x i j)) : Term (fun x => (M x).det) := by
  simp_rw [Matrix.det_apply']
  apply Term.sum
  intro σ _
  refine (Term.parameter _).mul ?_
  apply Term.prod
  exact fun i _ => h (σ i) i

/-- The nonnegative real base coordinates admitting a real zero in the fiber. -/
def zeroProjection (f : Domain I → ℝ) : Set ℝ :=
  {b | ∃ t : ℝ≥0, (t : ℝ) = b ∧ ∃ w, f (t,w) = 0}

end CQL.RealExp
