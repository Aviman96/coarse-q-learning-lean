module

public import CQL.Hopf.Scale
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The angular change of radius for December E.1(iv)

Directions n belong to the ellipse x²+y²/3 = 1. Along the linear equation
they have velocity (-y,3x). Two polynomial primitives remove, successively,
the order s term and the anisotropic order s² term in the radial field.
-/

@[expose] public section
noncomputable section
namespace CQL.Cycling.Hopf
open Real Set
open scoped Topology

def energy (z : Pair) : ℝ := z.1^2+z.2^2/3
def unit : Set Pair := {z | energy z = 1}

def radial (n v : Pair) := n.1*v.1+n.2*v.2/3
def tangent (n v : Pair) := (n.1*v.2-n.2*v.1)/3

def u (n : Pair) := radial n (quad n)
def v (n : Pair) := tangent n (quad n)
def w (n : Pair) := radial n (cube n)

def a (n : Pair) :=
  55/54*n.1^3 + 1/2*n.1^2*n.2 + 7/18*n.1*n.2^2 - 5/162*n.2^3
def b (n : Pair) :=
  -563/2916*n.1^6 + 193/81*n.1^5*n.2 - 65/243*n.1^4*n.2^2 +
    3187/4374*n.1^3*n.2^3 - 1033/2916*n.1^2*n.2^4 - 103/1458*n.1*n.2^5

def db (n : Pair) :=
  2*a n*u n + energy n*w n - v n*u n + k*(energy n)^3

def radius (s : ℝ) (n : Pair) (r : ℝ) := r + s*r^2*a n + s^2*r^3*b n
def dr (s : ℝ) (n : Pair) (r : ℝ) := 1 + 2*s*r*a n + 3*s^2*r^2*b n
def da (s : ℝ) (n : Pair) (r : ℝ) := s*r^2*u n + s^2*r^3*db n
def polar (s : ℝ) (n : Pair) (r : ℝ) : Pair := radius s n r • n

theorem decompose (n z : Pair) (hn : n ∈ unit) :
    radial n z • n + tangent n z • spin n = z := by
  change energy n = 1 at hn
  unfold energy at hn
  apply Prod.ext <;> simp only [radial,tangent,spin,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  · linear_combination z.1*hn
  · linear_combination z.2*hn

variable {N : ℝ → Pair} {r : ℝ → ℝ} {I : Set ℝ} {c t d : ℝ}

theorem a_deriv (h : HasDerivWithinAt N (c • spin (N t)) I t) :
    HasDerivWithinAt (fun q => a (N q)) (c*u (N t)) I t := by
  have x : HasDerivWithinAt (fun q => (N q).1) (c*(-(N t).2)) I t :=
    by have hh := hasFDerivAt_fst.comp_hasDerivWithinAt t h; exact hh
  have y : HasDerivWithinAt (fun q => (N q).2) (c*(3*(N t).1)) I t :=
    by have hh := hasFDerivAt_snd.comp_hasDerivWithinAt t h; exact hh
  refine (((((x.pow 3).const_mul (55/54)).add (((x.pow 2).const_mul (1/2)).mul y)).add
    ((x.const_mul (7/18)).mul (y.pow 2))).sub ((y.pow 3).const_mul (5/162))).congr_deriv ?_
  simp only [u,radial,quad,Pi.pow_apply]
  ring

set_option maxHeartbeats 800000 in
theorem b_deriv (h : HasDerivWithinAt N (c • spin (N t)) I t) :
    HasDerivWithinAt (fun q => b (N q)) (c*db (N t)) I t := by
  have x : HasDerivWithinAt (fun q => (N q).1) (c*(-(N t).2)) I t :=
    by have hh := hasFDerivAt_fst.comp_hasDerivWithinAt t h; exact hh
  have y : HasDerivWithinAt (fun q => (N q).2) (c*(3*(N t).1)) I t :=
    by have hh := hasFDerivAt_snd.comp_hasDerivWithinAt t h; exact hh
  refine (((((((x.pow 6).const_mul (-563/2916)).add (((x.pow 5).const_mul (193/81)).mul y)).sub
    (((x.pow 4).const_mul (65/243)).mul (y.pow 2))).add
    (((x.pow 3).const_mul (3187/4374)).mul (y.pow 3))).sub
    (((x.pow 2).const_mul (1033/2916)).mul (y.pow 4))).sub
    ((x.const_mul (103/1458)).mul (y.pow 5))).congr_deriv ?_
  simp only [db,energy,k,u,v,w,radial,tangent,quad,cube,a,Pi.pow_apply]
  ring

theorem radius_deriv (s : ℝ) (h : HasDerivWithinAt N (c • spin (N t)) I t)
    (hr : HasDerivWithinAt r d I t) :
    HasDerivWithinAt (fun q => radius s (N q) (r q))
      (dr s (N t) (r t)*d + c*da s (N t) (r t)) I t := by
  refine ((hr.add (((hr.pow 2).const_mul s).mul (a_deriv h))).add
    (((hr.pow 3).const_mul (s^2)).mul (b_deriv h))).congr_deriv ?_
  simp only [da,dr,Pi.pow_apply]
  ring

theorem radius_partial (s : ℝ) (n : Pair) (r : ℝ) :
    HasDerivAt (radius s n) (dr s n r) r := by
  have h := hasDerivAt_id' r
  refine ((h.add (((h.pow 2).const_mul s).mul_const (a n))).add
    (((h.pow 3).const_mul (s^2)).mul_const (b n))).congr_deriv ?_
  unfold dr
  ring

theorem polar_deriv (s : ℝ) (h : HasDerivWithinAt N (c • spin (N t)) I t)
    (hr : HasDerivWithinAt r d I t) :
    HasDerivWithinAt (fun q => polar s (N q) (r q))
      ((dr s (N t) (r t)*d+c*da s (N t) (r t)) • N t +
        (radius s (N t) (r t)*c) • spin (N t)) I t := by
  have hh := (radius_deriv s h hr).smul h
  rw [smul_smul,add_comm] at hh
  exact hh

theorem toPlane_deriv {z : Pair} (s : ℝ) (h : HasDerivWithinAt N z I t) :
    HasDerivWithinAt (fun q => toPlane s (N q)) (toVelocity s z) I t := by
  have x : HasDerivWithinAt (fun q => (N q).1) z.1 I t :=
    by have hh := hasFDerivAt_fst.comp_hasDerivWithinAt t h; exact hh
  have y : HasDerivWithinAt (fun q => (N q).2) z.2 I t :=
    by have hh := hasFDerivAt_snd.comp_hasDerivWithinAt t h; exact hh
  exact ((x.const_mul s).const_add (1/2)).prodMk
    ((((x.add y).div_const 2).const_mul s).const_add (1/2))

end CQL.Cycling.Hopf
