module

public import CQL.Projection.Projection

/-!
# Single equations for finite Boolean tests

Only the zero test is used by the projection theorem. Since the term
language uses total division, complement is expressible even at zero.
-/

@[expose] public section
noncomputable section
namespace CQL.ShiftGraph
open CQL.RealExp Set Filter
open scoped NNReal Topology
variable {I J : Type*}

def Equation (P : Domain I → Prop) : Prop :=
  ∃ f, Term f ∧ ∀ x, f x = 0 ↔ P x

variable {P Q : Domain I → Prop}

theorem Equation.zero {f : Domain I → ℝ} (hf : Term f) :
    Equation (fun x => f x = 0) := ⟨f,hf,fun _ => Iff.rfl⟩

theorem Equation.equal {f g : Domain I → ℝ} (hf : Term f) (hg : Term g) :
    Equation (fun x => f x = g x) :=
  ⟨_,hf.sub hg,fun _ => sub_eq_zero⟩

theorem Equation.and (hp : Equation P) (hq : Equation Q) :
    Equation (fun x => P x ∧ Q x) := by
  obtain ⟨f,hf,h⟩ := hp
  obtain ⟨g,hg,k⟩ := hq
  refine ⟨_,(hf.mul hf).add (hg.mul hg),fun x => ?_⟩
  dsimp only
  rw [← h,← k,add_eq_zero_iff_of_nonneg (mul_self_nonneg _) (mul_self_nonneg _)]
  simp only [mul_eq_zero,or_self]

theorem Equation.or (hp : Equation P) (hq : Equation Q) :
    Equation (fun x => P x ∨ Q x) := by
  obtain ⟨f,hf,h⟩ := hp
  obtain ⟨g,hg,k⟩ := hq
  refine ⟨_,hf.mul hg,fun x => ?_⟩
  rw [mul_eq_zero,h,k]

theorem Equation.not (hp : Equation P) : Equation (fun x => ¬ P x) := by
  obtain ⟨f,hf,h⟩ := hp
  refine ⟨_,(hf.div hf).sub (Term.parameter 1),fun x => ?_⟩
  dsimp only
  rw [← h]
  by_cases he : f x = 0
  · simp [he]
  · simp [he]

theorem Equation.all [Fintype J] {p : Domain I → J → Prop}
    (h : ∀ i, Equation (fun x => p x i)) : Equation (fun x => ∀ i, p x i) := by
  classical
  have aux (s : Finset J) : Equation (fun x => ∀ i ∈ s, p x i) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨_,Term.parameter 0,by simp⟩
    | @insert a s _ ih =>
      simp only [Finset.forall_mem_insert]
      exact (h a).and ih
  simpa using aux Finset.univ

theorem Equation.pi [Fintype J] {f g : Domain I → J → ℝ}
    (hf : ∀ i, Term (fun x => f x i)) (hg : ∀ i, Term (fun x => g x i)) :
    Equation (fun x => f x = g x) := by
  simp_rw [funext_iff]
  exact Equation.all fun i => Equation.equal (hf i) (hg i)

end CQL.ShiftGraph
