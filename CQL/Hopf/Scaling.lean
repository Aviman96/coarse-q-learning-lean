module

public import CQL.Hopf.Gain
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Physical radial parametrization and its relation to the scaled annulus -/

@[expose] public section
noncomputable section
namespace CQL.Cycling.Hopf
open Real Set Filter PlanarReturn
open scoped Topology

theorem radius_rescale (s : ℝ) (n : Pair) (r : ℝ) :
    radius s n r = r * radius (s*r) n 1 := by unfold radius; ring

theorem da_rescale (s : ℝ) (n : Pair) (r : ℝ) :
    da s n r = r * da (s*r) n 1 := by unfold da; ring

theorem point_rescale (s : ℝ) (n : Pair) (r : ℝ) :
    point s n r = point (s*r) n 1 := by
  apply Prod.ext <;> simp only [point,toPlane,polar,mid,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul,radius_rescale s n r] <;> ring

theorem shape_eq (n : Pair) (u : ℝ) : shape n u = u*radius u n 1 := by
  rw [shape,radius_rescale,one_mul]

theorem point_one (n : Pair) (u : ℝ) : point 1 n u = point u n 1 := by
  rw [point_rescale,one_mul]

theorem testLinear_rescale (s : ℝ) (n v : Pair) {r : ℝ} (hr : 0 < r) :
    testLinear n (s*r) v = radial n v - tangent n v * (da s n r / radius s n r) := by
  rw [testLinear,da_rescale s n r,radius_rescale s n r,mul_div_mul_left _ _ hr.ne']

theorem raw_velocity (s : ℝ) (v : Pair) :
    fromVelocity 1 (toVelocity s v) = s • v := by
  apply Prod.ext <;> simp [fromVelocity,toVelocity,mid]; ring

theorem testLinear_smul (n : Pair) (u c : ℝ) (v : Pair) :
    testLinear n u (c • v) = c * testLinear n u v := by
  simp only [testLinear,radial,tangent,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

theorem Small.test_scaled {s r : ℝ} {n : Pair} (h : Small s) (hn : n ∈ unit)
    (hr : r ∈ band) : test n (s*r) (beta s : ℝ) =
      s * (speed s n r * (dr s n r * flow s n r)) := by
  have hf := h.frame hn hr
  have hp : 0 < r := lt_of_lt_of_le (by norm_num : (0:ℝ) < 3/4) hr.1
  have hR : radius s n r ≠ 0 := hf.positive.ne'
  have hD : dr s n r ≠ 0 := hf.monotone.ne'
  have hS := (h.speed_pos hn hr).ne'
  rw [test,← point_rescale,planeField_eq,point,scaled_eq _ _ hf.regular,raw_velocity,
    testLinear_smul,testLinear_rescale _ _ _ hp,scaled_radial,scaled_tangent _ hn _ hR]
  congr 1
  unfold flow rate
  field_simp
  ring

theorem physical_motion {n : Pair} {u : ℝ} (hn : n ∈ unit) (hu : 0 < u)
    (hr : 0 < shape n u) (hd : 0 < dr 1 n u) (b : ℝ) :
    let w := fromVelocity 1 (planeField (point 1 n u) b)
    planeField (point 1 n u) b = motion 1 n u (tangent n w / shape n u)
      (test n u b / dr 1 n u) := by
  intro w
  have he : test n u b = radial n w - tangent n w * (da 1 n u / shape n u) := by
    rw [test,← point_one]
    simpa only [one_mul,shape] using testLinear_rescale 1 n w hu
  have hx : dr 1 n u * (test n u b / dr 1 n u) + (tangent n w / shape n u)*da 1 n u =
      radial n w := by
    rw [he,mul_div_cancel₀ _ hd.ne']
    ring
  rw [motion,hx,show radius 1 n u = shape n u from rfl,mul_div_cancel₀ _ hr.ne',decompose _ _ hn]
  exact (toVelocity_fromVelocity one_pos _).symm

end CQL.Cycling.Hopf
