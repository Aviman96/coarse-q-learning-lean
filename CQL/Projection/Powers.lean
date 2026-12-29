module

public import CQL.Projection.Families
public import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Ring

/-!
# A uniform degree bound for families without exponentials

An elementary polynomial is built by taking finite linear combinations
of power products. Only upper bounds are needed, so cancellation is free.
-/

@[expose] public section
noncomputable section
namespace CQL.Projection
open CQL.Orientation

variable {ι : Type*} [Fintype ι]

def weight (p : ι → ℕ) := ∑ i, p i

def monomial (p : ι → ℕ) (x : Space ι) := ∏ i, x i ^ p i

theorem weight_add (p q : ι → ℕ) : weight (p + q) = weight p + weight q := by
  simp [weight, Finset.sum_add_distrib]

theorem monomial_add (p q : ι → ℕ) (x : Space ι) :
    monomial (p + q) x = monomial p x * monomial q x := by
  simp only [monomial, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

theorem weight_single [DecidableEq ι] (i : ι) (n : ℕ) : weight (Pi.single i n) = n := by
  simp [weight, Pi.single_apply]

theorem monomial_single [DecidableEq ι] (i : ι) (n : ℕ) (x : Space ι) :
    monomial (Pi.single i n) x = x i ^ n := by
  rw [monomial, Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, pow_zero]
  · simp

inductive Degree (d : ℕ) : (Space ι → ℝ) → Prop where
  | mono (p : ι → ℕ) (h : weight p ≤ d) : Degree d (monomial p)
  | add {f g} : Degree d f → Degree d g → Degree d (fun x => f x + g x)
  | scale (c : ℝ) {f} : Degree d f → Degree d (fun x => c * f x)

variable {d n : ℕ} {f g : Space ι → ℝ}

namespace Degree

theorem enlarge (hf : Degree d f) (h : d ≤ n) : Degree n f := by
  induction hf with
  | mono p hp => exact mono p (hp.trans h)
  | add _ _ h k => exact h.add k
  | scale c _ ih => exact scale c ih

theorem sub (hf : Degree d f) (hg : Degree d g) : Degree d (fun x => f x - g x) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using hf.add (scale (-1) hg)

theorem const (a : ℝ) : Degree d (fun _ : Space ι => a) := by
  have h := scale a (mono (ι := ι) (d := d) 0 (by simp [weight]))
  simpa [monomial] using h

theorem coord (i : ι) : Degree 1 (fun x : Space ι => x i) := by
  classical
  have h := mono (d := 1) (Pi.single i 1) (weight_single i 1).le
  rwa [show monomial (Pi.single i 1) = fun x => x i from
    funext fun x => (monomial_single i 1 x).trans (pow_one _)] at h

theorem mul_mono (hf : Degree d f) (p : ι → ℕ) (hp : weight p ≤ n) :
    Degree (d+n) (fun x => f x * monomial p x) := by
  induction hf with
  | mono q hq =>
    have h := mono (d := d+n) (q+p) ((weight_add q p).trans_le (Nat.add_le_add hq hp))
    rwa [show monomial (q+p) = _ from funext (monomial_add q p)] at h
  | add _ _ h k => simpa only [add_mul] using h.add k
  | scale c _ ih => simpa only [mul_assoc] using scale c ih

theorem mul (hf : Degree d f) (hg : Degree n g) : Degree (d+n) (fun x => f x * g x) := by
  induction hg with
  | mono p h => exact hf.mul_mono p h
  | add _ _ h k => simpa only [mul_add] using h.add k
  | scale c _ ih => simpa only [mul_left_comm c] using scale c ih

end Degree

theorem Family.degree {A : Type*} {u : A → Space ι → ℝ} (h : Family [] u) :
    ∃ d : ℕ, ∀ a, Degree d (u a) := by
  induction h with
  | coeff c => exact ⟨0,fun _ => Degree.const _⟩
  | coord i => exact ⟨1,fun _ => Degree.coord i⟩
  | expo hi => simp at hi
  | add _ _ h k =>
    obtain ⟨d,hd⟩ := h
    obtain ⟨n,hn⟩ := k
    exact ⟨max d n,fun a =>
      ((hd a).enlarge (le_max_left _ _)).add ((hn a).enlarge (le_max_right _ _))⟩
  | sub _ _ h k =>
    obtain ⟨d,hd⟩ := h
    obtain ⟨n,hn⟩ := k
    exact ⟨max d n,fun a =>
      ((hd a).enlarge (le_max_left _ _)).sub ((hn a).enlarge (le_max_right _ _))⟩
  | mul _ _ h k =>
    obtain ⟨d,hd⟩ := h
    obtain ⟨n,hn⟩ := k
    exact ⟨d+n,fun a => (hd a).mul (hn a)⟩

end CQL.Projection
