module

public import CQL.Examples.BalancedExpansion
public import CQL.Examples.BalancedRadius
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The cubic radial coefficient in Appendix I

The two polynomial cancellations below yield 247/663552 in the printed
time and coordinate normalization. Multiplication by two converts the
radial coefficient into the coefficient for a squared radius.
-/

@[expose] public section
noncomputable section
namespace CQL.Examples.BalancedExample
open PlanarReturn

theorem rotation_cancel (z : Plane) : d2 z (spin (1/18) z) = 0 := by
  simp only [d2, spin]
  ring

theorem cubic_cancel (z : Plane) : d2 z (quad z) + d3 z (spin (1/18) z) = 0 := by
  simp only [d2,d3,quad,spin]
  ring

theorem quartic_cancel (z : Plane) :
    d2 z (cube z - z) + d3 z (quad z) + d4 z (spin (1/18) z) =
    2 * sqrad z * (247/663552 * sqrad z - 1) := by
  simp only [d2,d3,d4,cube,quad,spin,Prod.fst_sub,Prod.snd_sub,sqrad]
  ring

def reducedDrift (s : ℝ) (z : Plane) :=
  d2 z (cubic s z - z) + d3 z (quad z) + d4 z (spin (1/18) z) +
  s * (d3 z (cubic s z - z) + d4 z (quad z)) + s^2 * d4 z (cubic s z - z)

theorem drift_zero (z : Plane) : reducedDrift 0 z =
    2*sqrad z * (247/663552 * sqrad z - 1) := by
  simp only [reducedDrift,cubic_zero,zero_mul,add_zero,zero_pow (by decide : 2 ≠ 0)]
  exact quartic_cancel z

theorem drift_cont (z : Plane) :
    ContinuousAt (fun p : Plane × ℝ => reducedDrift p.2 p.1) (z,0) := by
  have hc := cubic_cont z
  unfold reducedDrift d2 d3 d4 quad spin
  fun_prop

private theorem lin (x y s : ℝ) (u v w : Plane) :
    x*(u+s•v+s^2•w).1 + y*(u+s•v+s^2•w).2 =
    (x*u.1+y*u.2) + s*(x*v.1+y*v.2) + s^2*(x*w.1+y*w.2) := by
  simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

theorem drift_identity (s : ℝ) (z : Plane) :
    d2 z (scaled s z) + s*d3 z (scaled s z) + s^2*d4 z (scaled s z) =
    s^2 * reducedDrift s z := by
  let u := spin (1/18) z
  let v := quad z
  let w := cubic s z - z
  have h₂ : d2 z (scaled s z) = d2 z u + s*d2 z v + s^2*d2 z w := by
    rw [scaled_expansion]
    exact lin _ _ s u v w
  have h₃ : d3 z (scaled s z) = d3 z u + s*d3 z v + s^2*d3 z w := by
    rw [scaled_expansion]
    exact lin _ _ s u v w
  have h₄ : d4 z (scaled s z) = d4 z u + s*d4 z v + s^2*d4 z w := by
    rw [scaled_expansion]
    exact lin _ _ s u v w
  rw [h₂,h₃,h₄]
  unfold u v w reducedDrift
  linear_combination rotation_cancel z + s*cubic_cancel z

theorem follows (s : ℝ) : Along (scaled s) (radius s) (reducedDrift s) s := by
  intro u t h
  rw [← drift_identity]
  exact radius_deriv s h

end CQL.Examples.BalancedExample
