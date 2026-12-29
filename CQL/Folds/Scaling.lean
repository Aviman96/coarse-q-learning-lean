module

public import CQL.Folds.Hypersurface
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Linarith

/-!
# Separately affine determinants in row scales

At a critical point the value is unaffected by changing one scale.
No assumption of a positive or invertible scale vector occurs in this
auxiliary calculation.
-/

@[expose] public section
noncomputable section
namespace CQL.Folds
open Function Set Filter
open scoped Topology
variable {W ι : Type*} [DecidableEq ι]

abbrev Rows (W ι : Type*) := W × (ι → ℝ)

def write (x : Rows W ι) (i : ι) (t : ℝ) : Rows W ι := (x.1,update x.2 i t)

def Separate (D : Rows W ι → ℝ) : Prop :=
  ∀ x i t, D (write x i t) = D (write x i 0) + (D (write x i 1) - D (write x i 0)) * t

theorem write_self (x : Rows W ι) (i : ι) : write x i (x.2 i) = x := by
  simp [write]

theorem Separate.expand {D : Rows W ι → ℝ} (h : Separate D) (x : Rows W ι) (i : ι) :
    D x = D (write x i 0) + (D (write x i 1) - D (write x i 0)) * x.2 i := by
  simpa only [write_self] using h x i (x.2 i)

variable [NormedAddCommGroup W] [NormedSpace ℝ W] [Fintype ι]

def axis (W : Type*) [Zero W] (i : ι) : Rows W ι := (0,Pi.single i 1)

omit [Fintype ι] [NormedSpace ℝ W] in
theorem axis_ne (i : ι) : axis W i ≠ 0 := by
  intro h
  have he := congrArg (fun z : Rows W ι => z.2 i) h
  simp [axis] at he

omit [Fintype ι] in
theorem slide (x : Rows W ι) (i : ι) (t : ℝ) :
    x + t • axis W i = write x i (x.2 i + t) := by
  apply Prod.ext
  · simp [axis,write]
  funext j
  by_cases h : j = i
  · subst j
    simp [write,axis]
  simp [write,axis,h]

theorem Separate.critical {D : Rows W ι → ℝ} (h : Separate D) {x : Rows W ι}
    (hd : DifferentiableAt ℝ D x) (hc : fderiv ℝ D x = 0) (i : ι) :
    D (write x i 0) = D x := by
  have hv : HasDerivAt (fun t : ℝ => x + t • axis W i) (axis W i) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (axis W i)).const_add x
  have hu : HasDerivAt (fun t : ℝ => D (x + t • axis W i)) 0 0 := by
    have hh : HasFDerivAt D (0 : Rows W ι →L[ℝ] ℝ) (x + (0:ℝ) • axis W i) := by
      simpa [hc] using hd.hasFDerivAt
    exact hh.comp_hasDerivAt (0 : ℝ) hv
  let c := D (write x i 1) - D (write x i 0)
  have he : HasDerivAt (fun t : ℝ => D (x + t • axis W i)) c 0 := by
    have hh : (fun t : ℝ => D (x + t • axis W i)) =
        (fun t => D (write x i 0) + c * (x.2 i + t)) := by
      funext t
      rw [slide,h x i]
    rw [hh]
    simpa only [mul_one] using
      ((((hasDerivAt_id' (0 : ℝ)).const_add (x.2 i)).const_mul c).const_add (D (write x i 0)))
  have hz : D (write x i 1) - D (write x i 0) = 0 := he.unique hu
  exact ((h.expand x i).trans (by rw [hz,zero_mul,add_zero])).symm

end CQL.Folds
