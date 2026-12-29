module

public import CQL.Hopf.Radius
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Exact radial equation in the angular variable

The time parameter in the angular equation advances at unit speed at the
bifurcation. Thus a full turn has length 2π / √3 in this variable. No
change of time enters the coefficient at the bifurcation.
-/

@[expose] public section
noncomputable section
namespace CQL.Cycling.Hopf

def angleTail (s : ℝ) (n : Pair) (r : ℝ) :=
  radius s n r*v n + s*tangent n (cubic s (polar s n r)) / radius s n r

def speed (s : ℝ) (n : Pair) (r : ℝ) := 1+s*angleTail s n r

def reduced (s : ℝ) (n : Pair) (r : ℝ) :=
  r^2*(a n+s*r*b n)*(radius s n r+r)*u n - r^3*db n +
  radial n (cubic s (polar s n r)) - angleTail s n r*(r^2*u n+s*r^3*db n)

def rate (s : ℝ) (n : Pair) (r : ℝ) :=
  reduced s n r / (dr s n r * speed s n r)

def flow (s : ℝ) (n : Pair) (r : ℝ) := s^2*rate s n r

@[simp] theorem speed_zero (n : Pair) (r : ℝ) : speed 0 n r = 1 := by simp [speed]
@[simp] theorem dr_zero (n : Pair) (r : ℝ) : dr 0 n r = 1 := by simp [dr]
@[simp] theorem radius_zero (n : Pair) (r : ℝ) : radius 0 n r = r := by simp [radius]

theorem cubic_radial_zero {n : Pair} (hn : n ∈ unit) (r : ℝ) :
    radial n (cubic 0 (polar 0 n r)) = r^3*w n + k*r := by
  change energy n = 1 at hn
  unfold energy at hn
  simp only [cubic_zero,w,cube,polar,radius_zero,spin,radial,Prod.smul_fst,Prod.smul_snd,
    Prod.fst_add,Prod.snd_add,smul_eq_mul]
  linear_combination k*r*hn

/-- The nonzero cubic coefficient and its sign in the printed time units. -/
theorem rate_zero {n : Pair} (hn : n ∈ unit) (r : ℝ) :
    rate 0 n r = 97/27*r*(1-r^2) := by
  change energy n = 1 at hn
  simp only [rate,dr_zero,speed_zero,one_mul,div_one,reduced,cubic_radial_zero hn,
    radius_zero,angleTail,zero_mul,zero_div,add_zero,db,hn,k]
  ring

theorem scaled_radial (s : ℝ) (n : Pair) (r : ℝ) :
    radial n (scaled s (polar s n r)) =
      s^2*reduced s n r + speed s n r*da s n r := by
  have h : radial n (scaled s (polar s n r)) =
      s*(radius s n r)^2*u n+s^2*radial n (cubic s (polar s n r)) := by
    simp only [scaled,radial,u,quad,spin,polar,Prod.smul_fst,Prod.smul_snd,Prod.fst_add,
      Prod.snd_add,smul_eq_mul]
    ring
  rw [h]
  unfold speed da reduced
  have he : radius s n r - r = s*r^2*(a n+s*r*b n) := by unfold radius; ring
  linear_combination s*u n*(radius s n r+r)*he

theorem scaled_tangent (s : ℝ) {n : Pair} (hn : n ∈ unit) (r : ℝ)
    (hr : radius s n r ≠ 0) :
    tangent n (scaled s (polar s n r)) = radius s n r * speed s n r := by
  change energy n = 1 at hn
  unfold energy at hn
  have h : tangent n (scaled s (polar s n r)) =
      radius s n r + s*(radius s n r)^2*v n+s^2*tangent n (cubic s (polar s n r)) := by
    simp only [scaled,tangent,v,quad,spin,polar,Prod.smul_fst,Prod.smul_snd,Prod.fst_add,
      Prod.snd_add,smul_eq_mul]
    linear_combination radius s n r*hn
  rw [h]
  unfold speed angleTail
  field_simp
  ring

theorem scaled_eq_polar (s : ℝ) {n : Pair} (hn : n ∈ unit) (r : ℝ)
    (hr : radius s n r ≠ 0) (hd : dr s n r ≠ 0) (hw : speed s n r ≠ 0) :
    scaled s (polar s n r) =
      speed s n r • ((dr s n r*flow s n r+da s n r) • n + radius s n r • spin n) := by
  have h : s^2*reduced s n r = speed s n r*(dr s n r*flow s n r) := by
    unfold flow rate
    field_simp
  calc
    _ = _ := (decompose _ _ hn).symm
    _ = _ := by
      rw [scaled_radial s n, scaled_tangent s hn _ hr, h, smul_add, smul_smul, smul_smul,
        mul_add, mul_comm (speed s n r) (radius s n r)]

end CQL.Cycling.Hopf
