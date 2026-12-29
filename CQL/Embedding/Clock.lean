module

public import CQL.Embedding.Reduction
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# An exact forward time change

December 24, lines 5538–5553. For initial core frequency b and target
mass a, interchanging a and b in the clock gives its inverse. Thus the
reduction covers the entire original forward trajectory.
-/

@[expose] public section
noncomputable section

open Set Filter
open scoped Topology
namespace CQL.Embedding
open Cycling

def clock (a b t : ℝ) := Real.log (1 + a / b * (Real.exp t - 1))

@[simp] theorem clock_zero (a b : ℝ) : clock a b 0 = 0 := by simp [clock]

variable {a b t : ℝ}

private theorem clock_argument (ha : 0 < a) (hb : 0 < b) (ht : 0 ≤ t) :
    1 ≤ 1 + a / b * (Real.exp t - 1) :=
  le_add_of_nonneg_right (mul_nonneg (div_pos ha hb).le
    (sub_nonneg.mpr (Real.one_le_exp_iff.mpr ht)))

theorem clock_nonneg (ha : 0 < a) (hb : 0 < b) (ht : 0 ≤ t) : 0 ≤ clock a b t :=
  Real.log_nonneg (clock_argument ha hb ht)

theorem clock_exp (ha : 0 < a) (hb : 0 < b) (ht : 0 ≤ t) :
    Real.exp (clock a b t) = 1 + a / b * (Real.exp t - 1) :=
  Real.exp_log (one_pos.trans_le (clock_argument ha hb ht))

theorem clock_inverse (ha : 0 < a) (hb : 0 < b) (ht : 0 ≤ t) :
    clock b a (clock a b t) = t := by
  apply Real.exp_injective
  rw [clock_exp hb ha (clock_nonneg ha hb ht), clock_exp ha hb ht]
  field_simp
  ring

theorem clock_strict (ha : 0 < a) (hb : 0 < b) : StrictMonoOn (clock a b) (Ici 0) := by
  intro u hu v hv huv
  rw [← Real.exp_lt_exp, clock_exp ha hb hu, clock_exp ha hb hv]
  exact add_lt_add_right (mul_lt_mul_of_pos_left
    (sub_lt_sub_right (Real.exp_lt_exp.mpr huv) 1) (div_pos ha hb)) _

theorem clock_tendsto (ha : 0 < a) (hb : 0 < b) : Tendsto (clock a b) atTop atTop := by
  rw [tendsto_atTop]
  intro y
  filter_upwards [eventually_gt_atTop (clock b a (max y 0))] with x hx
  have hm := le_max_right y (0 : ℝ)
  have hc := clock_nonneg hb ha hm
  have h := (clock_strict ha hb hc (hc.trans hx.le) hx).le
  rw [clock_inverse hb ha hm] at h
  exact (le_max_left _ _).trans h

theorem clock_deriv (ha : 0 < a) (hb : 0 < b) (ht : 0 ≤ t) :
    HasDerivAt (clock a b) (a / b * Real.exp t / Real.exp (clock a b t)) t := by
  rw [clock_exp ha hb ht]
  exact ((((Real.hasDerivAt_exp t).sub_const 1).const_mul (a/b)).const_add 1).log
    (one_pos.trans_le (clock_argument ha hb ht)).ne'

variable {k : ℕ} {p : Table k} {β : Sensitivity} {z : ℝ → Pair (Labels k)}

theorem clock_total (hz : IsJointTrajectoryOn (enlarged p) β z (Ici 0)) (ht : 0 ≤ t) :
    total (z t).2 = total (z 0).2 * Real.exp (clock (mass p) (total (z 0).2) t) / Real.exp t := by
  have hb := total_pos (hz.1 (mem_Ici.mpr le_rfl)).2
  rw [relaxation_formula (x := fun u => total (z u).2) (fun _ hu => total_deriv hz hu) ht,
    clock_exp (mass_pos p) hb ht, Real.exp_neg]
  field_simp
  ring

theorem clock_speed (hz : IsJointTrajectoryOn (enlarged p) β z (Ici 0)) (ht : 0 ≤ t) :
    HasDerivAt (clock (mass p) (total (z 0).2)) (mass p / total (z t).2) t ∧
      0 < mass p / total (z t).2 := by
  have hb := total_pos (hz.1 (mem_Ici.mpr le_rfl)).2
  refine ⟨(clock_deriv (mass_pos p) hb ht).congr_deriv ?_,
    div_pos (mass_pos p) (total_pos (hz.1 ht).2)⟩
  rw [clock_total hz ht]
  field_simp

theorem inverse_speed (hz : IsJointTrajectoryOn (enlarged p) β z (Ici 0)) (ht : 0 ≤ t) :
    HasDerivAt (clock (total (z 0).2) (mass p))
      (total (z (clock (total (z 0).2) (mass p) t)).2 / mass p) t := by
  have ha := mass_pos p
  have hb := total_pos (hz.1 (mem_Ici.mpr le_rfl)).2
  apply (clock_deriv hb ha ht).congr_deriv
  rw [clock_total hz (clock_nonneg hb ha ht), clock_inverse hb ha ht]
  field_simp

/-- The actual asynchronous core trajectory with its own time parameter. -/
def coreTrajectory (p : Table k) (z : ℝ → Pair (Labels k)) : ℝ → Pair Classes :=
  projectJoint ∘ z ∘ clock (total (z 0).2) (mass p)

theorem coreTrajectory_eq (hz : IsJointTrajectoryOn (enlarged p) β z (Ici 0)) (ht : 0 ≤ t) :
    coreTrajectory p z (clock (mass p) (total (z 0).2) t) = projectJoint (z t) := by
  simp only [coreTrajectory, Function.comp_apply,
    clock_inverse (mass_pos p) (total_pos (hz.1 (mem_Ici.mpr le_rfl)).2) ht]

theorem joint_projection (hz : IsJointTrajectoryOn (enlarged p) β z (Ici 0)) :
    IsJointTrajectoryOn (core p).tree β (coreTrajectory p z) (Ici 0) := by
  let c := clock (total (z 0).2) (mass p)
  have hc : MapsTo c (Ici 0) (Ici 0) := fun _ h =>
    clock_nonneg (total_pos (hz.1 (mem_Ici.mpr le_rfl)).2) (mass_pos p) h
  rw [isJointTrajectoryOn_iff_toSufficient]
  have he : jointToSufficient ∘ coreTrajectory p z =
      (projectSufficient ∘ jointToSufficient ∘ z) ∘ c :=
    funext fun u => project_commutes (z (c u))
  rw [he]
  refine ⟨fun _ ht => ⟨projectSimplex (hz.1 (hc ht)).2, mem_univ _⟩, ?_⟩
  intro u hu
  have h := sufficient_projection hz.toSufficient (hc hu)
  apply (h.scomp u (inverse_speed hz hu).hasDerivWithinAt hc).congr_deriv
  have hp := total_pos (hz.1 (hc hu)).2
  change (total (z (c u)).2 / mass p) • ((mass p / total (z (c u)).2) • _) = _
  rw [smul_smul, div_mul_div_cancel₀ (mass_pos p).ne', div_self hp.ne', one_smul]
  rfl

end CQL.Embedding
