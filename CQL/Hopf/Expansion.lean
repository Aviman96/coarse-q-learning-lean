module

public import CQL.Examples.CyclingLinearization
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The exact vector field at a variable distance from the Hopf point

December 24, Appendix E, lines 5222–5227 and 5270–5295. The coordinate
pair here is `(X, √3 Y)` divided by the positive amplitude parameter s.
The polynomial expansions are identities with analytic remainders.
-/

@[expose] public section
noncomputable section
namespace CQL.Cycling.Hopf
open Real Set Filter
open scoped Topology

def remExp := dslope (dslope (dslope Real.exp 0) 0) 0

private theorem exp_coeff :
    dslope Real.exp 0 0 = 1 ∧ dslope (dslope Real.exp 0) 0 0 = 1/2 ∧ remExp 0 = 1/6 := by
  have he : HasFPowerSeriesAt Real.exp (NormedSpace.expSeries ℝ ℝ) 0 := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.exp_hasFPowerSeriesAt_zero
  unfold remExp
  rw [← he.dslope_fslope.coeff_zero 1, ← he.dslope_fslope.dslope_fslope.coeff_zero 1,
    ← he.dslope_fslope.dslope_fslope.dslope_fslope.coeff_zero 1]
  change (NormedSpace.expSeries ℝ ℝ).fslope.coeff 0 = 1 ∧
    (NormedSpace.expSeries ℝ ℝ).fslope.fslope.coeff 0 = 1/2 ∧
    (NormedSpace.expSeries ℝ ℝ).fslope.fslope.fslope.coeff 0 = 1/6
  simp only [FormalMultilinearSeries.coeff_fslope]
  have cf (i : ℕ) : (NormedSpace.expSeries ℝ ℝ).coeff i = 1^i / (i.factorial:ℝ) :=
    NormedSpace.expSeries_apply_eq_div 1 i
  rw [cf, cf, cf]
  norm_num [Nat.factorial]

private theorem exp_decomp (x : ℝ) : Real.exp x = 1 + x + x^2/2 + x^3*remExp x := by
  have a := sub_smul_dslope Real.exp 0 x
  have b := sub_smul_dslope (dslope Real.exp 0) 0 x
  have c := sub_smul_dslope (dslope (dslope Real.exp 0) 0) 0 x
  simp only [sub_zero, smul_eq_mul, Real.exp_zero, exp_coeff.1, exp_coeff.2.1] at a b c
  unfold remExp
  linear_combination -a - x*b - x^2*c

def remSig (x : ℝ) := (remExp x/2 - 1/8 - x*remExp x/4)/(1+Real.exp x)

@[simp] theorem remSig_zero : remSig 0 = -1/48 := by
  norm_num [remSig, exp_coeff.2.2]

theorem remSig_smooth : ContDiff ℝ 1 remSig := by
  have h : ContDiff ℝ 1 remExp :=
    contDiff_iff_contDiffAt.mpr fun _ => (((analyticAt_rexp.dslope 0).dslope 0).dslope 0).contDiffAt
  unfold remSig
  fun_prop (disch := intros; positivity)

theorem sigmoid_decomp (x : ℝ) :
    Real.sigmoid x = 1/2 + x/4 + x^3 * remSig x := by
  rw [Real.sigmoid_def, Real.exp_neg, remSig]
  have h := Real.exp_pos x
  have h' : 0 < 1 + Real.exp x := by positivity
  field_simp
  rw [exp_decomp]
  ring

end CQL.Cycling.Hopf
