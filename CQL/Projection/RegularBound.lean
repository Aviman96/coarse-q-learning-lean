module

public import CQL.Projection.FiniteZeros
public import CQL.Projection.PolynomialBound

/-!
# Uniform bound for regular zeros with coordinate exponentials

The induction measure is the length of the list of permitted
exponentials. The spatial dimension may increase at every step.
Nothing is imposed on the coefficient functions.
-/

@[expose] public section
noncomputable section
namespace CQL.Projection
open CQL.Orientation
open scoped ContDiff

universe u

variable {ι A : Type u} [Fintype ι]

theorem auxiliary_system [DecidableEq ι] {e : List (Option ι)}
    {F : A → Up ι → Space ι} (h : ∀ j, Family e (fun a z => F a z j)) (i : ι) :
    System e (fun p : A × ℝ × Up ι => auxiliary i (F p.1) p.2.1 p.2.2) := by
  intro r
  cases r with
  | none =>
    exact ((substitute_family i h).param (fun p : A × ℝ × Up ι => p.1)).barrier
      (fun p => p.2.1) (fun p => p.2.2 none)
  | some j =>
    exact ((h j).param (fun p : A × ℝ × Up ι => p.1)).sub (Family.coeff fun p : A × ℝ × Up ι => tail p.2.2 j)

private theorem inductive_bound (n : ℕ) :
    ∀ {ι A : Type u} [Fintype ι] {e : List ι} {F : A → Space ι → Space ι},
      e.length = n → System e F → ∃ N : ℕ, ∀ a : A, Bound (F a) N := by
  classical
  induction n with
  | zero =>
    intro ι A _ e F hn h
    obtain rfl := List.length_eq_zero_iff.mp hn
    exact h.polynomial
  | succ n ih =>
    intro ι A _ e F hn h
    cases e with
    | nil => simp at hn
    | cons i l =>
      choose g hg he using fun j => (h j).lift
      let G := fun a z j => g j a z
      have hG : ∀ j, Family (l.map some) (fun a z => G a z j) := hg
      have hl : (l.map some).length = n := by simpa using hn
      obtain ⟨N,hN⟩ := ih hl (auxiliary_system hG i)
      refine ⟨N + N,fun a => ?_⟩
      have hs : ContDiff ℝ ∞ (G a) := contDiff_pi.mpr fun j => (hG j).smooth a
      have eq : F a = G a ∘ graph i := funext fun x => funext fun j => (he j a x).symm
      rw [eq]
      exact graph_bound i hs ((substitute_family i hG).smooth a) (fun s u => hN (a,s,u))

theorem System.uniform {e : List ι} {F : A → Space ι → Space ι} (h : System e F) :
    ∃ N : ℕ, ∀ a : A, Bound (F a) N :=
  inductive_bound e.length rfl h

end CQL.Projection
