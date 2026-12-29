module

public import CQL.Math.JacobianRows
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

/-!
# Polynomial families in coordinates and designated coordinate exponentials

The parameters are completely unrestricted. A fixed expression, with
arbitrary functions of the parameters as coefficients, admits a common
bound after elimination. Differentiation here is only in the spatial
coordinates.
-/

@[expose] public section
noncomputable section
namespace CQL.Projection
open Orientation
open scoped ContDiff

inductive Family {ι A : Type*} (e : List ι) : (A → Space ι → ℝ) → Prop where
  | coeff (c : A → ℝ) : Family e (fun a _ => c a)
  | coord (i : ι) : Family e (fun _ x => x i)
  | expo {i : ι} : i ∈ e → Family e (fun _ x => Real.exp (x i))
  | add {f g} : Family e f → Family e g → Family e (fun a x => f a x + g a x)
  | sub {f g} : Family e f → Family e g → Family e (fun a x => f a x - g a x)
  | mul {f g} : Family e f → Family e g → Family e (fun a x => f a x * g a x)

variable {ι J A B : Type*} {e : List ι} {f g : A → Space ι → ℝ}

namespace Family

theorem const (r : ℝ) : Family e (fun _ : A => fun _ => r) := coeff (fun _ => r)

theorem pow (h : Family e f) (n : ℕ) : Family e (fun a x => f a x ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using (const (A := A) (e := e) 1)
  | succ n ih => simpa only [pow_succ] using ih.mul h

theorem sum (s : Finset J) {p : J → A → Space ι → ℝ} (h : ∀ i ∈ s, Family e (p i)) :
    Family e (fun a x => ∑ i ∈ s, p i a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (const (A := A) (e := e) 0)
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem prod (s : Finset J) {p : J → A → Space ι → ℝ} (h : ∀ i ∈ s, Family e (p i)) :
    Family e (fun a x => ∏ i ∈ s, p i a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using (const (A := A) (e := e) 1)
  | @insert i t hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (by simp)).mul (ih fun j hj => h j (by simp [hj]))

theorem param (h : Family e f) (p : B → A) : Family e (fun b x => f (p b) x) := by
  induction h with
  | coeff c => exact coeff (c ∘ p)
  | coord i => exact coord i
  | expo hi => exact expo hi
  | add _ _ h k => exact h.add k
  | sub _ _ h k => exact h.sub k
  | mul _ _ h k => exact h.mul k

theorem reindex (h : Family e f) {L : List J} (p : ι → J) (hp : ∀ i ∈ e, p i ∈ L) :
    Family L (fun a y => f a (y ∘ p)) := by
  induction h with
  | coeff c => exact coeff c
  | coord i => exact coord (p i)
  | expo hi => exact expo (hp _ hi)
  | add _ _ h k => exact h.add k
  | sub _ _ h k => exact h.sub k
  | mul _ _ h k => exact h.mul k

theorem smooth [Fintype ι] (h : Family e f) (a : A) : ContDiff ℝ ∞ (f a) := by
  induction h with
  | coeff _ => exact contDiff_const
  | coord i => exact contDiff_apply ℝ (fun _ : ι => ℝ) i
  | @expo i _ => exact (contDiff_apply ℝ (fun _ : ι => ℝ) i).exp
  | add _ _ h k => exact h.add k
  | sub _ _ h k => exact h.sub k
  | mul _ _ h k => exact h.mul k

end Family
end CQL.Projection
