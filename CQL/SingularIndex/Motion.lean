module

public import CQL.SingularIndex.Degree
public import CQL.Equilibrium.Derivatives
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FinCases

/-! # The derivative along main and auxiliary valuation changes -/

@[expose] public section
noncomputable section
namespace CQL.SingularIndex
open WitnessTree WitnessJets Real
open scoped Topology

def path (w : State) (t : ℝ) : State := origin + t • w

@[simp] theorem path_zero (w : State) : path w 0 = origin := by simp [path]

theorem path_deriv (w : State) : HasDerivAt (path w) w 0 := by
  apply hasDerivAt_pi.mpr
  intro i
  have hd := ((hasDerivAt_id' (0:ℝ)).mul_const (w i)).const_add (origin i)
  rw [one_mul] at hd
  exact hd

theorem along (w : State) (i : Label) :
    HasDerivAt (fun t => residual (path w t) i) (fderiv ℝ residual origin w i) 0 := by
  have hd : DifferentiableAt ℝ residual origin :=
    (Degree.admissible model 1).smooth.differentiable (by simp) _
  exact hasDerivAt_pi.mp
    (hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 (path_deriv w) (path_zero w).symm) i

theorem auxiliary_deriv (w : State) (a : Key) :
    fderiv ℝ residual origin w (.inr a) = w (.inr a) := by
  have hd := along w (.inr a)
  simp only [residual_aux] at hd
  exact hd.unique ((hasDerivAt_pi.mp (path_deriv w) (.inr a)).sub_const (fixed center a))

theorem main_path {w : State} (hw : ∀ a, w (.inr a) = 0) (t : ℝ) :
    path w t = embed center (t • project w) := by
  ext s
  rcases s with i|a
  · fin_cases i <;> simp [path,origin_main,coord,project]
  · simp [path,origin,hw]

theorem along_values (z : Triple) (i : Fin 3) :
    HasDerivAt (fun t : ℝ => coord (values (t • z)) i) 0 0 := by
  have h (u : ℝ) : HasDerivAt (fun t : ℝ => t*u) u 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).mul_const u
  have h₂ (u : ℝ) : HasDerivAt (fun t => X (t*z.1) (t*u)) 0 0 := by
    exact X_hasFDerivAt_zero.comp_hasDerivAt_of_eq 0 ((h z.1).prodMk (h u)) (by simp only [zero_mul]; rfl)
  fin_cases i
  · exact T_hasFDerivAt_zero.comp_hasDerivAt_of_eq 0
      ((h z.1).prodMk ((h z.2.1).prodMk (h z.2.2))) (by simp)
  · exact h₂ z.2.1
  · exact h₂ z.2.2

theorem factor_diff (w : State) (s : Label) :
    DifferentiableAt ℝ (fun t => factor center (path w t) s) 0 := by
  have hu := (path_deriv w).differentiableAt
  have hm := (hasFDerivAt_propensity_coord model 1 (path w 0) s).differentiableAt.comp 0 hu
  have hv := (hasDerivAt_pi.mp (path_deriv w) s).differentiableAt
  change DifferentiableAt ℝ (fun t => 15 * propensity model 1 (path w t) s /
    exp ((center.2:ℝ) * path w t s)) 0
  exact (hm.const_mul _).div (hv.const_mul _).exp (exp_ne_zero _)

theorem main_deriv {w : State} (hw : ∀ a, w (.inr a) = 0) (i : Fin 3) :
    fderiv ℝ residual origin w (.inl i) = 0 := by
  have he : (fun t => factor center (path w t) (.inl i) * residual (path w t) (.inl i)) =
      (fun t : ℝ => coord (values (t • project w)) i) := by
    funext t
    rw [main_path hw,← rows_center]
    exact (row_eq ..).symm
  have hd := (factor_diff w (.inl i)).hasDerivAt.mul (along w (.inl i))
  have h' := (he.symm ▸ along_values (project w) i : HasDerivAt
    (fun t => factor center (path w t) (.inl i) * residual (path w t) (.inl i)) 0 0)
  have hc := hd.unique h'
  simp only [path_zero,residual_zero,Pi.zero_apply,mul_zero,zero_add] at hc
  exact (mul_eq_zero.mp hc).resolve_left (factor_pos ..).ne'

end CQL.SingularIndex
