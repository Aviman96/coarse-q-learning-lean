module

public import CQL.Repelling.Rotation
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # The unscaled Jacobian and its transversal crossing -/

@[expose] public section
noncomputable section
namespace CQL.Repelling
open Examples.BalancedExample PlanarReturn Real

theorem rotated_linear (ε : ℝ) (z : Plane) :
    rotate (fderiv ℝ (gap ε) 0 (fromScaled 1 z)) = spin (1/18) z - ε • z := by
  have hp : HasDerivAt (fun s => fromScaled s z) (fromScaled 1 z) 0 := by
    exact ((hasDerivAt_id' (0:ℝ)).mul_const z.1).prodMk ((hasDerivAt_id' (0:ℝ)).mul_const (back z))
  have he : (0:Plane) = fromScaled 0 z := by ext <;> simp [fromScaled]
  have hq := (analytic_gap ε 0 (Set.mem_univ _)).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hp he
  have hq₁ := hasFDerivAt_fst.comp_hasDerivAt 0 hq
  have hq₂ := normal.hasFDerivAt.comp_hasDerivAt 0 hq
  refine Eq.trans ?_ (rotated_derivatives ε z).1
  apply Prod.ext
  · exact hq₁.deriv.symm
  · simp only [rotated,rotate,normal_height]
    exact hq₂.deriv.symm

theorem jacobian (ε : ℝ) (v : Plane) :
    fderiv ℝ (gap ε) 0 v =
    ((1/54-ε)*v.1-8/189*v.2,35/432*v.1+(-1/54-ε)*v.2) := by
  have he := congrArg (fromScaled 1) (rotated_linear ε (rotate v))
  rw [rotate_inverse,rotate_inverse] at he
  rw [he]
  ext <;> simp [spin,rotate,height,fromScaled,back] <;> ring

def characteristic (ε : ℝ) (w : ℂ) : ℂ :=
  let v := fderiv ℝ (gap ε) 0 (1,0)
  let u := fderiv ℝ (gap ε) 0 (0,1)
  (w-v.1)*(w-u.2)-v.2*u.1

theorem roots (ε : ℝ) (w : ℂ) :
    characteristic ε w = 0 ↔ w = -ε + Complex.I/18 ∨ w = -ε - Complex.I/18 := by
  have he : characteristic ε w = (w-(-ε+Complex.I/18))*(w-(-ε-Complex.I/18)) := by
    simp [characteristic,jacobian]
    linear_combination (1/324:ℂ) * Complex.I_sq
  rw [he,mul_eq_zero,sub_eq_zero,sub_eq_zero]

theorem crossing (ε : ℝ) :
    HasDerivAt (fun x : ℝ => (-(x:ℂ)+Complex.I/18).re) (-1) ε ∧
    HasDerivAt (fun x : ℝ => (-(x:ℂ)-Complex.I/18).re) (-1) ε := by
  have h : HasDerivAt (fun x : ℝ => -x) (-1) ε := (hasDerivAt_id' ε).neg
  constructor <;> simpa [Complex.div_re] using h

end CQL.Repelling
