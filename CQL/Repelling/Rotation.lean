module

public import CQL.Repelling.Jets
import Mathlib.Tactic.Ring

/-! # Exact jets of the damped gap vector field in the rotating coordinates -/

@[expose] public section
noncomputable section
namespace CQL.Repelling
open Examples.BalancedExample PlanarReturn Real

def rotate (v : Plane) : Plane := (v.1,height v)
def rotated (ε : ℝ) (z : Plane) (s : ℝ) := rotate (gap ε (fromScaled s z))

theorem rotate_inverse (v : Plane) : fromScaled 1 (rotate v) = v := by
  refine Prod.ext (one_mul _) ?_
  simp [fromScaled,rotate,back,height]
  ring

theorem inverse_rotate (s : ℝ) (z : Plane) : rotate (fromScaled s z) = s • z :=
  Prod.ext rfl (height_from _ _)

theorem rotated_formula (ε : ℝ) (z : Plane) (s : ℝ) :
    rotated ε z s = s • (spin (1/18) z - ε • z) + s^2 • quad z + s^3 • cubic s z := by
  have he := eq_add_of_sub_eq (scaled_identity s z).symm
  unfold rotated gap
  rw [he,scaled_expansion]
  ext <;> simp [rotate,height,fromScaled,back] <;> ring

theorem analytic_tail_pair (z : Plane) (t : ℝ) :
    AnalyticAt ℝ (fun s => cubic s z) t := by
  have ha : AnalyticAt ℝ (fun s => (s,z,(0:ℝ))) t :=
    analyticAt_id.prod analyticAt_const
  have hc := (analytic_cubic (t,z,0)).comp_of_eq (x := t) ha rfl
  exact hc

theorem rotated_derivatives (ε : ℝ) (z : Plane) :
    (deriv (fun s => (rotated ε z s).1) 0, deriv (fun s => (rotated ε z s).2) 0) =
        spin (1/18) z - ε • z ∧
    (iteratedDeriv 2 (fun s => (rotated ε z s).1) 0,
      iteratedDeriv 2 (fun s => (rotated ε z s).2) 0) = (2:ℝ) • quad z ∧
    (iteratedDeriv 3 (fun s => (rotated ε z s).1) 0,
      iteratedDeriv 3 (fun s => (rotated ε z s).2) 0) = (6:ℝ) • cube z := by
  have h₁ := scalar_jet (fun s => (rotated ε z s).1) (fun s => (cubic s z).1)
    (spin (1/18) z - ε • z).1 (quad z).1
    (fun s => analyticAt_fst.comp (analytic_tail_pair z s))
    (fun s => by rw [rotated_formula]; rfl)
  have h₂ := scalar_jet (fun s => (rotated ε z s).2) (fun s => (cubic s z).2)
    (spin (1/18) z - ε • z).2 (quad z).2
    (fun s => analyticAt_snd.comp (analytic_tail_pair z s))
    (fun s => by rw [rotated_formula]; rfl)
  rw [cubic_zero] at h₁ h₂
  exact ⟨Prod.ext h₁.1 h₂.1,Prod.ext h₁.2.1 h₂.2.1,Prod.ext h₁.2.2 h₂.2.2⟩

end CQL.Repelling
