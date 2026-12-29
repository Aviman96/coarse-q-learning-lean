module

public import CQL.Math.SmallCycle
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Ring

/-!
# A corrected squared radius for the three-menu gap equations

The homogeneous cubic removes order one in the rescaling parameter.
The homogeneous quartic removes the angular dependence in order two.
All derivatives here are exact derivatives of the displayed polynomials.
-/

@[expose] public section
noncomputable section
namespace CQL.Examples.BalancedExample
open PlanarReturn Set Filter
open scoped Topology

def third (x y : ℝ) :=
  -13/288*x^3 - 11/32*x^2*y - 5/96*x*y^2 + 269/864*y^3
def fourth (x y : ℝ) :=
  103/18432*x^3*y + 383/9216*x^2*y^2 - 2401/55296*x*y^3 + 241/2592*y^4

def d2 (z v : Plane) := 2*z.1*v.1 + 2*z.2*v.2
def d3 (z v : Plane) :=
  (-13*z.1^2/96 - 11*z.1*z.2/16 - 5*z.2^2/96)*v.1 +
  (-11*z.1^2/32 - 5*z.1*z.2/48 + 269*z.2^2/288)*v.2
def d4 (z v : Plane) :=
  (103*z.1^2*z.2/6144 + 383*z.1*z.2^2/4608 - 2401*z.2^3/55296)*v.1 +
  (103*z.1^3/18432 + 383*z.1^2*z.2/4608 - 2401*z.1*z.2^2/18432 + 241*z.2^3/648)*v.2

def radius (s : ℝ) (z : Plane) : ℝ := sqrad z + s*third z.1 z.2 + s^2*fourth z.1 z.2

theorem radius_cont (s : ℝ) : Continuous (radius s) := by
  unfold radius sqrad third fourth
  fun_prop

variable {z : ℝ → Plane} {v : Plane} {t : ℝ}

theorem third_deriv (h : HasDerivAt z v t) :
    HasDerivAt (fun a => third (z a).1 (z a).2) (d3 (z t) v) t := by
  have x : HasDerivAt (fun a => (z a).1) v.1 t := by have a := hasFDerivAt_fst.comp_hasDerivAt t h; exact a
  have y : HasDerivAt (fun a => (z a).2) v.2 t := by have a := hasFDerivAt_snd.comp_hasDerivAt t h; exact a
  unfold third d3
  convert (((((x.pow 3).const_mul (-13/288)).sub
    (((x.pow 2).const_mul (11/32)).mul y)).sub
    ((x.const_mul (5/96)).mul (y.pow 2))).add ((y.pow 3).const_mul (269/864))) using 1
  simp only [Pi.pow_apply]
  ring

theorem fourth_deriv (h : HasDerivAt z v t) :
    HasDerivAt (fun a => fourth (z a).1 (z a).2) (d4 (z t) v) t := by
  have x : HasDerivAt (fun a => (z a).1) v.1 t := by have a := hasFDerivAt_fst.comp_hasDerivAt t h; exact a
  have y : HasDerivAt (fun a => (z a).2) v.2 t := by have a := hasFDerivAt_snd.comp_hasDerivAt t h; exact a
  unfold fourth d4
  convert ((((((x.pow 3).const_mul (103/18432)).mul y).add
    (((x.pow 2).const_mul (383/9216)).mul (y.pow 2))).sub
    ((x.const_mul (2401/55296)).mul (y.pow 3))).add
    ((y.pow 4).const_mul (241/2592))) using 1
  simp only [Pi.pow_apply]
  ring

theorem radius_deriv (s : ℝ) (h : HasDerivAt z v t) :
    HasDerivAt (fun a => radius s (z a))
      (d2 (z t) v + s*d3 (z t) v + s^2*d4 (z t) v) t := by
  have hs : HasDerivAt (fun a => sqrad (z a)) (d2 (z t) v) t := by
    unfold sqrad d2
    have x : HasDerivAt (fun a => (z a).1) v.1 t := by have a := hasFDerivAt_fst.comp_hasDerivAt t h; exact a
    have y : HasDerivAt (fun a => (z a).2) v.2 t := by have a := hasFDerivAt_snd.comp_hasDerivAt t h; exact a
    convert (x.pow 2).add (y.pow 2) using 1
    ring
  exact (hs.add ((third_deriv h).const_mul s)).add ((fourth_deriv h).const_mul (s^2))

/-- The corrected radius is injective on the required part of the ray.
The coefficient of x⁴ on this axis has been normalized to zero. -/
theorem ray {s : ℝ} (hs : |s| < 1/100) :
    InjOn (fun x => radius s (x,0)) (Ioo 0 101) := by
  have hm : StrictMonoOn (fun x => radius s (x,0)) (Ioo 0 101) := by
    intro x hx y hy h
    have h₁ : s*y < 2 := by
      have := mul_lt_mul_of_pos_right (abs_lt.mp hs).2 hy.1
      linarith [hy.2]
    have h₂ : s*x < 2 := by
      have := mul_lt_mul_of_pos_right (abs_lt.mp hs).2 hx.1
      linarith [hx.2]
    have hp : 0 < (x+y) - 13/288*s*(y^2+x*y+x^2) := by
      nlinarith [mul_lt_mul_of_pos_right h₁ hy.1,mul_lt_mul_of_pos_right h₂ hx.1,
        mul_lt_mul_of_pos_right h₂ hy.1, hx.1, hy.1]
    have he : radius s (y,0) - radius s (x,0) =
        (y-x)*((x+y) - 13/288*s*(y^2+x*y+x^2)) := by
      simp only [radius,sqrad,third,fourth]
      ring
    exact sub_pos.mp (he.symm ▸ mul_pos (sub_pos.mpr h) hp)
  exact hm.injOn

end CQL.Examples.BalancedExample
