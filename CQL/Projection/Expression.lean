module

public import CQL.Projection.Reindex
public import CQL.Projection.Slabs
import Mathlib.Analysis.Real.Sqrt

/-!
# Compiling the given term grammar

The nonnegative base is a real coordinate constrained to be a square.
The unrestricted auxiliary variables range over all real values.
-/

@[expose] public section
noncomputable section
namespace CQL.Projection
open CQL.Orientation CQL.RealExp Function Set
open scoped NNReal

universe u

variable {I A : Type u} {f : Domain I → ℝ}

theorem encode_term [Finite I] (h : Term f) : Encoded f := by
  induction h with
  | parameter a => exact simple (Scalar.const a) (fun _ _ => rfl)
  | base => exact simple (Scalar.coord none) (fun _ _ => rfl)
  | coord i => exact simple (Scalar.coord (some (.inl i))) (fun _ _ => rfl)
  | add _ _ h k => exact h.binary k (· + ·) (fun u v => u.add v)
  | sub _ _ h k => exact h.binary k (· - ·) (fun u v => u.sub v)
  | mul _ _ h k => exact h.binary k (· * ·) (fun u v => u.mul v)
  | @div f g _ _ h k =>
    simp only [div_eq_mul_inv]
    exact h.binary k.inverse (· * ·) (fun u v => u.mul v)
  | exp _ h => exact h.exp

def constraint (c v : Space (Variables I A) → ℝ) (z : Up (Variables I A)) : ℝ :=
  (z (some none) - z none ^ 2)^2 + (c (tail z)^2 + v (tail z)^2)^2

theorem scalar_constraint {c v : Space (Variables I A) → ℝ} (hc : Scalar c) (hv : Scalar v) :
    Scalar (constraint c v) :=
  ((Scalar.coord (some none)).sub (Scalar.coord none).square).square.add
    ((hc.reindex some).square.add (hv.reindex some).square).square

theorem constraint_zero {c v : Space (Variables I A) → ℝ} {z : Up (Variables I A)} :
    constraint c v z = 0 ↔
      z (some none) = z none ^ 2 ∧ c (tail z) = 0 ∧ v (tail z) = 0 := by
  rw [constraint,sq_add_sq_eq_zero,sq_add_sq_eq_zero,sub_eq_zero]

theorem unassign (q : Space (Variables I A)) (h : 0 ≤ q none) :
    ∃ (x : Domain I) (y : Space A), assign x y = q := by
  refine ⟨(⟨q none,h⟩,fun i => q (some (.inl i))),fun j => q (some (.inr j)),?_⟩
  funext k
  rcases k with _ | (i | j) <;> rfl

theorem shadow_constraint {c v : Space (Variables I A) → ℝ}
    (ht : ∀ x, ∃ y, c (assign x y) = 0)
    (hs : ∀ x y, c (assign x y) = 0 → v (assign x y) = f x) :
    zeroProjection f = shadow (some none) (constraint c v) := by
  ext t
  constructor
  · rintro ⟨b,hb,w,hf⟩
    obtain ⟨y,hy⟩ := ht (b,w)
    refine ⟨stack (Real.sqrt b) (assign (b,w) y),hb,constraint_zero.mpr ?_⟩
    exact ⟨(Real.sq_sqrt b.property).symm,hy,(hs _ _ hy).trans hf⟩
  · rintro ⟨z,hz,hc⟩
    obtain ⟨he,hc',hv⟩ := constraint_zero.mp hc
    obtain ⟨x,y,hq⟩ := unassign (tail z) (show 0 ≤ z (some none) by rw [he]; exact sq_nonneg _)
    rw [← hq] at hc' hv
    refine ⟨x.1,?_,x.2,(hs x y hc').symm.trans hv⟩
    exact (congrFun hq none).trans hz

end CQL.Projection
