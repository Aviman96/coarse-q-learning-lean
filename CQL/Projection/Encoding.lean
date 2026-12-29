module

public import CQL.Projection.GraphLift
public import CQL.Equilibrium.ExpTerms
import Mathlib.Algebra.Order.Ring.Unbundled.Basic

/-!
# Finite encodings of real exponential terms

The result of an expression and its auxiliary constraints are separate
scalar functions. An encoding is both total on the original domain and
sound for every possible satisfying auxiliary vector.
-/

@[expose] public section
noncomputable section
namespace CQL.Projection
open CQL.Orientation CQL.RealExp Function
open scoped NNReal

universe u

variable {ι J : Type*}

def Scalar (f : Space ι → ℝ) : Prop := ∃ e : List ι, Family e (fun _ : Unit => f)

namespace Scalar
variable {f g : Space ι → ℝ}

theorem const (a : ℝ) : Scalar (fun _ : Space ι => a) := ⟨[], Family.const a⟩
theorem coord (i : ι) : Scalar (fun x : Space ι => x i) := ⟨[], Family.coord i⟩
theorem expo (i : ι) : Scalar (fun x : Space ι => Real.exp (x i)) :=
  ⟨[i], Family.expo (by simp)⟩

theorem reindex (h : Scalar f) (p : ι → J) : Scalar (fun x : Space J => f (x ∘ p)) := by
  obtain ⟨e,he⟩ := h
  exact ⟨e.map p,he.reindex p (fun i hi => List.mem_map.mpr ⟨i,hi,rfl⟩)⟩

theorem common (hf : Scalar f) (hg : Scalar g) :
    ∃ e, Family e (fun _ : Unit => f) ∧ Family e (fun _ : Unit => g) := by
  obtain ⟨e,he⟩ := hf
  obtain ⟨d,hd⟩ := hg
  exact ⟨e ++ d,he.reindex id (fun _ h => List.mem_append.mpr (.inl h)),
    hd.reindex id (fun _ h => List.mem_append.mpr (.inr h))⟩

theorem add (hf : Scalar f) (hg : Scalar g) : Scalar (fun x => f x + g x) := by
  obtain ⟨e,h,k⟩ := common hf hg
  exact ⟨e,h.add k⟩

theorem mul (hf : Scalar f) (hg : Scalar g) : Scalar (fun x => f x * g x) := by
  obtain ⟨e,h,k⟩ := common hf hg
  exact ⟨e,h.mul k⟩

theorem sub (hf : Scalar f) (hg : Scalar g) : Scalar (fun x => f x - g x) := by
  obtain ⟨e,h,k⟩ := common hf hg
  exact ⟨e,h.sub k⟩

theorem square (h : Scalar f) : Scalar (fun x => f x ^ 2) := by
  obtain ⟨e,he⟩ := h
  exact ⟨e,he.pow 2⟩

end Scalar

variable {I A B : Type u}

abbrev Variables (I A : Type u) := Option (I ⊕ A)

def assign (x : Domain I) (y : Space A) : Space (Variables I A) :=
  stack (x.1 : ℝ) (Sum.elim x.2 y)

def Encoded (f : Domain I → ℝ) : Prop :=
  ∃ (A : Type u), Finite A ∧ ∃ c v : Space (Variables I A) → ℝ,
    Scalar c ∧ Scalar v ∧ (∀ x, ∃ y, c (assign x y) = 0) ∧
      ∀ x y, c (assign x y) = 0 → v (assign x y) = f x

theorem simple [Finite I] {f : Domain I → ℝ} {v : Space (Variables I I) → ℝ}
    (hv : Scalar v) (he : ∀ x y, v (assign x y) = f x) : Encoded f :=
  ⟨I,inferInstance,_,v,Scalar.const 0,hv,fun _ => ⟨0,rfl⟩,fun x y _ => he x y⟩

def rename (p : A → B) : Variables I A → Variables I B := Option.map (Sum.map id p)

theorem assign_rename (x : Domain I) (y : Space B) (p : A → B) :
    assign x y ∘ rename p = assign x (y ∘ p) := by
  funext k
  rcases k with _ | (i | j) <;> rfl

end CQL.Projection
