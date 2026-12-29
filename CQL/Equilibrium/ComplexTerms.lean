module

public import CQL.Equilibrium.ExpTerms
public import Mathlib.Analysis.Complex.Basic

/-!
# Real exponential terms under parameter substitution and complex arithmetic

A complex expression means an ordered pair of real exponential terms.
This definition uses only real exponentials. Its determinant rule applies
entrywise to a finite matrix and is independent of the model.
-/

@[expose] public section
noncomputable section
namespace CQL.RealExp

variable {I J : Type*}

theorem Term.substitute {f : Domain I → ℝ} (hf : Term f)
    (g : Domain J → Domain I) (hb : Term (fun x => (g x).1.val))
    (hc : ∀ i, Term (fun x => (g x).2 i)) : Term (fun x => f (g x)) := by
  induction hf with
  | parameter a => exact .parameter _
  | base => exact hb
  | coord i => exact hc i
  | add _ _ h₁ h₂ => exact h₁.add h₂
  | mul _ _ h₁ h₂ => exact h₁.mul h₂
  | sub _ _ h₁ h₂ => exact h₁.sub h₂
  | div _ _ h₁ h₂ => exact h₁.div h₂
  | exp _ h => exact h.exp

def PairTerm (f : Domain I → ℂ) : Prop :=
  Term (fun x => (f x).re) ∧ Term (fun x => (f x).im)

theorem PairTerm.const (a : ℂ) : PairTerm (I := I) (fun _ => a) :=
  ⟨.parameter _,.parameter _⟩

theorem Term.toComplex {f : Domain I → ℝ} (h : Term f) :
    PairTerm (fun x => (f x : ℂ)) :=
  ⟨h,.parameter 0⟩

variable {f g : Domain I → ℂ}

theorem PairTerm.add (hf : PairTerm f) (hg : PairTerm g) :
    PairTerm (fun x => f x + g x) :=
  ⟨hf.1.add hg.1,hf.2.add hg.2⟩

theorem PairTerm.sub (hf : PairTerm f) (hg : PairTerm g) :
    PairTerm (fun x => f x - g x) :=
  ⟨hf.1.sub hg.1,hf.2.sub hg.2⟩

theorem PairTerm.mul (hf : PairTerm f) (hg : PairTerm g) :
    PairTerm (fun x => f x * g x) := by
  simp only [PairTerm,Complex.mul_re,Complex.mul_im]
  exact ⟨(hf.1.mul hg.1).sub (hf.2.mul hg.2),(hf.1.mul hg.2).add (hf.2.mul hg.1)⟩

theorem PairTerm.sum (s : Finset J) {a : Domain I → J → ℂ}
    (h : ∀ i ∈ s, PairTerm (fun x => a x i)) :
    PairTerm (fun x => ∑ i ∈ s, a x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (PairTerm.const (I := I) 0)
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem PairTerm.prod (s : Finset J) {a : Domain I → J → ℂ}
    (h : ∀ i ∈ s, PairTerm (fun x => a x i)) :
    PairTerm (fun x => ∏ i ∈ s, a x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (PairTerm.const (I := I) 1)
  | @insert j s hj ih =>
    simp only [Finset.prod_insert hj]
    exact (h j (Finset.mem_insert_self _ _)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem PairTerm.det [Fintype J] [DecidableEq J] {M : Domain I → Matrix J J ℂ}
    (h : ∀ i j, PairTerm (fun x => M x i j)) : PairTerm (fun x => (M x).det) := by
  simp_rw [Matrix.det_apply']
  apply PairTerm.sum
  intro σ _
  refine (PairTerm.const _).mul ?_
  apply PairTerm.prod
  exact fun i _ => h (σ i) i

end CQL.RealExp
