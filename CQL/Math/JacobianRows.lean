module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Calculus.FDeriv.Const

/-!
# Jacobian terms and mixed directional derivatives

For a fixed output coordinate, remove its factor from a permutation
term of the Jacobian. Differentiating the remaining product gives the
terms that cancel in the orientation integral.
-/

@[expose] public section
noncomputable section
namespace CQL.Orientation
open Equiv MeasureTheory
open scoped ContDiff

abbrev Space (ι : Type*) := ι → ℝ
abbrev Rows (ι : Type*) := ι → Space ι → ℝ

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def axis (i : ι) : Space ι := Pi.single i 1

def part (u : Space ι → ℝ) (i : ι) (x : Space ι) : ℝ := fderiv ℝ u x (axis i)

def Smooth (u : Rows ι) : Prop := ∀ i, ContDiff ℝ ∞ (u i)

def minorTerm (u : Rows ι) (i : ι) (σ : Perm ι) (x : Space ι) : ℝ :=
  ∏ j ∈ Finset.univ.erase i, part (u j) (σ j) x

def term (u : Rows ι) (σ : Perm ι) (x : Space ι) : ℝ := ∏ j, part (u j) (σ j) x

def mixed (u : Rows ι) (i j : ι) (σ : Perm ι) (x : Space ι) : ℝ :=
  (∏ k ∈ (Finset.univ.erase i).erase j, part (u k) (σ k) x) *
    part (part (u j) (σ j)) (σ i) x

theorem smooth_part {f : Space ι → ℝ} (hf : ContDiff ℝ ∞ f) (j : ι) :
    ContDiff ℝ ∞ (part f j) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem partial_commute {f : Space ι → ℝ} (hf : ContDiff ℝ ∞ f)
    (i j : ι) (x : Space ι) : part (part f i) j x = part (part f j) i x := by
  have he (k l : ι) : part (part f k) l x = fderiv ℝ (fderiv ℝ f) x (axis l) (axis k) := by
    let u : Space ι → Space ι := fun _ => axis k
    change fderiv ℝ (fun y => (fderiv ℝ f y) (u y)) x (axis l) = _
    have hd := (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
    rw [fderiv_clm_apply hd (differentiableAt_const (axis k))]
    simp
  rw [he,he]
  exact hf.contDiffAt.isSymmSndFDerivAt (by simp) _ _

theorem term_eq (u : Rows ι) (σ : Perm ι) (i : ι) (x : Space ι) :
    term u σ x = minorTerm u i σ x * part (u i) (σ i) x :=
  (Finset.prod_erase_mul _ _ (Finset.mem_univ i)).symm

variable {u : Rows ι}

theorem Smooth.minor (h : Smooth u) (i : ι) (σ : Perm ι) :
    ContDiff ℝ ∞ (minorTerm u i σ) := by
  unfold minorTerm
  exact contDiff_prod fun k _ => smooth_part (h k) _

theorem Smooth.minor_part (h : Smooth u) (i : ι) (σ : Perm ι) (x : Space ι) :
    part (minorTerm u i σ) (σ i) x = ∑ j ∈ Finset.univ.erase i, mixed u i j σ x := by
  have hd (j : ι) : DifferentiableAt ℝ (part (u j) (σ j)) x :=
    (smooth_part (h j) _).differentiable (by simp) x
  change fderiv ℝ (minorTerm u i σ) x (axis (σ i)) = _
  unfold minorTerm
  rw [fderiv_finsetProd (g := fun j => part (u j) (σ j)) (fun j _ => hd j)]
  simp only [sum_apply,smul_apply,smul_eq_mul]
  rfl

end CQL.Orientation
