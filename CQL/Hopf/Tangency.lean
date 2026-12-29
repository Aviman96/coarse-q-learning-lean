module

public import CQL.Hopf.Scaling
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tangency at an extremum of the corrected radius

The trajectory need only be differentiable at the contact point. The
test is evaluated in the original coordinates and learning time.
-/

@[expose] public section
noncomputable section
namespace CQL.Cycling.Hopf
open Real Set Filter
open scoped Topology

theorem raw_one (z : Pair) : raw 1 (toPlane 1 z) = z := by
  apply Prod.ext <;> dsimp [raw,fromVelocity,toPlane,center,mid] <;> ring

theorem plane_one (p : Pair) : toPlane 1 (raw 1 p) = p := by
  apply Prod.ext <;> dsimp [raw,fromVelocity,toPlane,center,mid] <;> ring

theorem zero_radius_iff {p : Pair} : magnitude 1 p = 0 ↔ p = center := by
  constructor
  · intro hm
    have hz : energy (raw 1 p) = 0 := by
      have hh := Real.sq_sqrt (show 0 ≤ energy (raw 1 p) by unfold energy; positivity)
      change magnitude 1 p ^ 2 = _ at hh
      simpa [hm] using hh.symm
    have h : raw 1 p = 0 := by
      unfold energy at hz
      exact Prod.ext (show (raw 1 p).1 = 0 by nlinarith [sq_nonneg (raw 1 p).2])
        (show (raw 1 p).2 = 0 by nlinarith [sq_nonneg (raw 1 p).1])
    rw [← plane_one p,h]
    norm_num [toPlane,mid,center]
  · rintro rfl
    norm_num [magnitude,raw,fromVelocity,energy]

theorem point_coordinates {n : Pair} {u : ℝ} (hn : n ∈ unit) (hp : 0 < shape n u) :
    magnitude 1 (point 1 n u) = shape n u ∧ normal 1 (point 1 n u) = n := by
  have hr : magnitude 1 (point 1 n u) = shape n u := by
    rw [magnitude,point,raw_one,polar,energy_smul,show energy n = 1 from hn,mul_one]
    exact Real.sqrt_sq hp.le
  exact ⟨hr,by rw [normal,hr,point,raw_one,polar,← show shape n u = radius 1 n u from rfl,
    inv_smul_smul₀ hp.ne']⟩

variable {p : ℝ → Pair} {t u : ℝ} {w n : Pair}

theorem raw_deriv (hp : HasDerivAt p w t) :
    HasDerivAt (raw 1 ∘ p) (fromVelocity 1 w) t := by
  have hx := hasFDerivAt_fst.comp_hasDerivAt t hp
  have hy := hasFDerivAt_snd.comp_hasDerivAt t hp
  exact ((hx.sub_const center.1).div_const 1).prodMk
    ((((hy.sub_const center.2).const_mul 2).sub (hx.sub_const center.1)).div_const 1)

theorem mag_deriv (hp : HasDerivAt p w t) (hm : 0 < magnitude 1 (p t)) :
    HasDerivAt (magnitude 1 ∘ p) (radial (normal 1 (p t)) (fromVelocity 1 w)) t := by
  have hx := hasFDerivAt_fst.comp_hasDerivAt t (raw_deriv hp)
  have hy := hasFDerivAt_snd.comp_hasDerivAt t (raw_deriv hp)
  have hn : energy (raw 1 (p t)) ≠ 0 := (Real.sqrt_pos.mp hm).ne'
  refine (((hx.pow 2).add ((hy.pow 2).div_const 3)).sqrt hn).congr_deriv ?_
  set v := fromVelocity 1 w
  set z := raw 1 (p t)
  change ((2:ℕ)*z.1^((2:ℕ)-1)*v.1 + (2:ℕ)*z.2^((2:ℕ)-1)*v.2/3) /
    (2*magnitude 1 (p t)) = radial ((magnitude 1 (p t))⁻¹ • z) v
  simp only [radial,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  field_simp
  ring

theorem normal_rate {m : ℝ} {v z : Pair} (hm : 0 < m) (hz : z = m • n) (hn : n ∈ unit) :
    m⁻¹ • v + (-radial n v / m^2) • z = (tangent n v / m) • spin n := by
  rw [hz,smul_smul,show -radial n v / m^2 * m = -(m⁻¹ * radial n v) by field_simp,
    neg_smul,← smul_smul,← sub_eq_add_neg,← smul_sub,
    show v - radial n v • n = tangent n v • spin n from
      sub_eq_iff_eq_add'.mpr (decompose _ _ hn).symm,smul_smul,div_eq_inv_mul]

theorem normal_deriv (hp : HasDerivAt p w t) (hm : 0 < magnitude 1 (p t)) :
    HasDerivAt (normal 1 ∘ p)
      ((tangent (normal 1 (p t)) (fromVelocity 1 w) / magnitude 1 (p t)) •
        spin (normal 1 (p t))) t := by
  have hz : raw 1 (p t) = magnitude 1 (p t) • normal 1 (p t) := by
    rw [normal,smul_inv_smul₀ hm.ne']
  exact (((mag_deriv hp hm).inv hm.ne').smul (raw_deriv hp)).congr_deriv
    (normal_rate hm hz (normal_unit hm))

def difference (u : ℝ) (p : Pair) := magnitude 1 p - shape (normal 1 p) u

theorem test_contact {β : Sensitivity} (hp : HasDerivAt p (planarDrift β (p t)) t)
    (ht : p t = point 1 n u) (hn : n ∈ unit) (hu : 0 < u) (hr : 0 < shape n u) :
    HasDerivAt (difference u ∘ p) (test n u (β:ℝ)) t := by
  obtain ⟨hm,hN⟩ := point_coordinates hn hr
  rw [← ht] at hm hN
  have hm' : 0 < magnitude 1 (p t) := hm.symm ▸ hr
  have hθ := normal_deriv hp hm'
  have hu' := hasDerivAt_const t u
  have hρ := radius_deriv 1 (I := univ) hθ.hasDerivWithinAt hu'.hasDerivWithinAt
  have hρ' := hasDerivWithinAt_univ.mp hρ
  refine ((mag_deriv hp hm').sub hρ').congr_deriv ?_
  simp only [Function.comp_apply,hN,hm,mul_zero,zero_add]
  rw [test,← point_one,← ht,planeField_eq]
  have hlinear := testLinear_rescale 1 n (fromVelocity 1 (planarDrift β (p t))) hu
  rw [one_mul] at hlinear
  rw [hlinear,shape]
  ring

end CQL.Cycling.Hopf
