module

public import CQL.Critical.Radial
public import CQL.Folds.MatrixRows
import Mathlib.Tactic.LinearCombination

/-!
# Four evaluations at two adjacent scales

Suppose that one row can be reset while preserving singularity.
When its scale is nonzero, separate affinity makes the entire line
singular. Evaluating at zero and one then gives a vanishing minor
which ignores both scales.
-/

@[expose] public section
noncomputable section
namespace CQL.Critical
open CQL.Folds Function
variable {W ι : Type*} [DecidableEq ι] {D : Rows W ι → ℝ} {i j : ι}

def sample (D : Rows W ι → ℝ) (i j : ι) (s t : ℝ) (x : Rows W ι) :=
  D (write (write x j t) i s)

def minor (D : Rows W ι → ℝ) (i j : ι) (x : Rows W ι) :=
  sample D i j 0 0 x * sample D i j 1 1 x - sample D i j 1 0 x * sample D i j 0 1 x

theorem sample_write (h : i ≠ j) (s t u : ℝ) (x : Rows W ι) :
    sample D i j s t (write x i u) = sample D i j s t x := by
  have he : write (write x i u) j t = write (write x j t) i u := by
    exact Prod.ext rfl (update_comm h _ _ _)
  rw [sample,he]
  simp [sample,write]

theorem minor_vanishes (hs : Separate D) {x : Rows W ι}
    (hx : D x = 0) (hj : D (write x j 0) = 0) (hn : x.2 j ≠ 0) (i : ι) :
    minor D i j x = 0 := by
  have he := hs.expand x j
  rw [hx,hj,zero_add,sub_zero] at he
  have hj' := (mul_eq_zero.mp he.symm).resolve_right hn
  have h₀ := hs.expand (write x j 0) i
  have h₁ := hs.expand (write x j 1) i
  by_cases h : i = j
  · subst i
    simp [minor,sample,write,mul_comm]
  rw [hj] at h₀
  rw [hj'] at h₁
  have hz (t : ℝ) : (write x j t).2 i = x.2 i := by simp [write,h]
  rw [hz] at h₀ h₁
  unfold minor sample
  linear_combination
    (D (write (write x j 0) i 1) - D (write (write x j 0) i 0)) * h₁ -
    (D (write (write x j 1) i 1) - D (write (write x j 1) i 0)) * h₀

variable [NormedAddCommGroup W] [NormedSpace ℝ W] [Fintype ι]

theorem analytic_write (i : ι) (s : ℝ) (x : Rows W ι) :
    AnalyticAt ℝ (fun y => write y i s) x := by
  refine analyticAt_fst.prod (AnalyticAt.pi ?_)
  intro k
  by_cases h : k = i
  · subst k
    simp only [update_self]
    exact analyticAt_const
  · simp only [update_of_ne h]
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) k).analyticAt _).comp
      analyticAt_snd

theorem analytic_sample (hq : ∀ x, AnalyticAt ℝ D x) (i j : ι) (s t : ℝ) (x : Rows W ι) :
    AnalyticAt ℝ (sample D i j s t) x :=
  (hq _).comp ((analytic_write i s _).comp (analytic_write j t x))

theorem analytic_minor (hq : ∀ x, AnalyticAt ℝ D x) (i j : ι) (x : Rows W ι) :
    AnalyticAt ℝ (minor D i j) x :=
  ((analytic_sample hq i j 0 0 x).mul (analytic_sample hq i j 1 1 x)).sub
    ((analytic_sample hq i j 1 0 x).mul (analytic_sample hq i j 0 1 x))

end CQL.Critical
