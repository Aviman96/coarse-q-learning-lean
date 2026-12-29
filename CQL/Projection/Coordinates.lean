module

public import CQL.Projection.Families
public import CQL.Math.JacobianMaps
import Mathlib.Tactic.Linarith

/-!
# Differentiating families and taking determinants

All parameter specializations share the same list of permitted
exponential arguments, including after spatial differentiation.
-/

@[expose] public section
noncomputable section
namespace CQL.Projection
open CQL.Orientation Equiv
open scoped ContDiff

variable {ι J A : Type*} [Fintype ι] {e : List ι}

def sq (x : Space ι) := ∑ i, (x i)^2

theorem squares_nonneg (x : Space ι) : 0 ≤ sq x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem coord_sq_le (x : Space ι) (i : ι) : x i ^ 2 ≤ sq x :=
  Finset.single_le_sum (f := fun j => x j ^ 2) (fun _ _ => _root_.sq_nonneg _)
    (Finset.mem_univ _)

theorem norm_le_of_sq (x : Space ι) {r : ℝ} (hr : 0 ≤ r) (hx : sq x ≤ r^2) :
    ‖x‖ ≤ r := by
  apply (pi_norm_le_iff_of_nonneg hr).mpr
  intro i
  rw [Real.norm_eq_abs]
  exact (sq_le_sq.mp ((coord_sq_le x i).trans hx)).trans_eq (abs_of_nonneg hr)

theorem Family.squares : Family e (fun _ : A => (sq : Space ι → ℝ)) :=
  Family.sum (p := fun i _ x => x i ^ 2) Finset.univ fun i _ => (Family.coord i).pow 2

omit [Fintype ι] in
theorem Family.determinant [Fintype J] [DecidableEq J] {m : A → Space ι → Matrix J J ℝ}
    (h : ∀ i j, Family e (fun a x => m a x i j)) :
    Family e (fun a x => (m a x).det) := by
  classical
  simp only [Matrix.det_apply']
  apply Family.sum
  intro σ _
  exact (Family.const _).mul (Family.prod _ fun i _ => h _ _)

variable [DecidableEq ι] {f : A → Space ι → ℝ}

theorem Family.partial (hf : Family e f) (j : ι) :
    Family e (fun a => part (f a) j) := by
  induction hf with
  | coeff c =>
    have he (a : A) : part (fun _ : Space ι => c a) j = fun _ => 0 := by
      funext x
      simp [part]
    simp only [he]
    exact Family.const _
  | coord i =>
    have he (x : Space ι) : part (fun z : Space ι => z i) j x = axis j i := by
      rw [part, (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : ι => ℝ) i x).fderiv]
      rfl
    simp only [funext he]
    exact Family.const _
  | @expo i hi =>
    have he (x : Space ι) : part (fun z : Space ι => Real.exp (z i)) j x =
        Real.exp (x i) * axis j i := by
      have hd := hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : ι => ℝ) i x
      rw [part, hd.exp.fderiv]
      rfl
    simp only [funext he]
    exact (Family.expo hi).mul (Family.const _)
  | @add f g hf hg h k =>
    have he (a : A) (x : Space ι) : part (fun z => f a z + g a z) j x =
        part (f a) j x + part (g a) j x := by
      rw [part, fderiv_fun_add ((hf.smooth a).differentiable (by simp) x)
        ((hg.smooth a).differentiable (by simp) x)]
      rfl
    have eq (a : A) := funext (he a)
    simp only [eq]
    exact h.add k
  | @sub f g hf hg h k =>
    have he (a : A) (x : Space ι) : part (fun z => f a z - g a z) j x =
        part (f a) j x - part (g a) j x := by
      rw [part, fderiv_fun_sub ((hf.smooth a).differentiable (by simp) x)
        ((hg.smooth a).differentiable (by simp) x)]
      rfl
    have eq (a : A) := funext (he a)
    simp only [eq]
    exact h.sub k
  | @mul f g hf hg h k =>
    have he (a : A) (x : Space ι) : part (fun z => f a z * g a z) j x =
        f a x * part (g a) j x + g a x * part (f a) j x := by
      rw [part, fderiv_fun_mul ((hf.smooth a).differentiable (by simp) x)
        ((hg.smooth a).differentiable (by simp) x)]
      rfl
    have eq (a : A) := funext (he a)
    simp only [eq]
    exact (hf.mul k).add (hg.mul h)

end CQL.Projection
