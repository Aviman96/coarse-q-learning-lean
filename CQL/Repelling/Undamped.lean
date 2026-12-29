module

public import CQL.Repelling.Extended
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact displacement on the undamped system -/

@[expose] public section
noncomputable section
namespace CQL.Repelling
open Examples.BalancedExample PlanarReturn Real AnalyticFlow Set

def r₀ : ℝ := √(663552/247)
def period : ℝ := 36 * π
def radial (r : ℝ) : ℝ := 2*r^2*(247/663552*r^2-1)

theorem period_pos : 0 < period := by unfold period; positivity

theorem r₀_pos : 0 < r₀ := by unfold r₀; positivity

theorem r₀_sq : r₀^2 = 663552/247 := sq_sqrt (by norm_num)

theorem r₀_mem : r₀ ∈ Ioo (0:ℝ) 101 :=
  ⟨r₀_pos, by nlinarith [r₀_sq]⟩

theorem radial_zero : radial r₀ = 0 := by
  norm_num [radial, r₀_sq]

theorem radial_deriv : HasDerivAt radial (4 * r₀) r₀ := by
  have hp := (hasDerivAt_id' r₀).pow 2
  have h := (hp.const_mul 2).mul ((hp.const_mul (247/663552)).sub_const 1)
  apply h.congr_deriv
  norm_num [r₀_sq]
  ring

def circle (r t : ℝ) : State := (0,turn (1/18) r t,t*radial r)

theorem circle_deriv (r t : ℝ) : HasDerivAt (circle r) (field (circle r t)) t := by
  simp only [field, circle, scaled_zero, drift_zero, sqrad_turn]
  have h : HasDerivAt (fun t => t * radial r) (radial r) t := by
    simpa only [one_mul] using (hasDerivAt_id' t).mul_const (radial r)
  exact (hasDerivAt_const t (0:ℝ)).prodMk ((turn_deriv _ _ _).prodMk h)

theorem circle_reaches (r t : ℝ) : Reaches univ field (start (0,r)) t (circle r t) :=
  ⟨circle r, by simp [circle,start], rfl, mapsTo_univ _ _,
    fun s _ => (circle_deriv r s).hasDerivWithinAt⟩

theorem circle_period (r : ℝ) : circle r period = (0,(r,0),period*radial r) := by
  have h : (1:ℝ)/18 * period = 2*π := by unfold period; ring
  simp only [circle,turn,h,cos_two_pi,sin_two_pi,mul_one,mul_zero]

theorem zero_period (r : ℝ) :
    flow univ field (start (0,r),period) = (0,(r,0),period*radial r) :=
  ((circle_reaches r period).flow_eq analytic).trans (circle_period r)

theorem initial_return : Reaches univ field (start (0,r₀)) period (start (0,r₀)) := by
  have h := circle_reaches r₀ period
  rw [circle_period,radial_zero,mul_zero] at h
  exact h

end CQL.Repelling
