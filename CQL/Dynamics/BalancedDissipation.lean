module

public import CQL.Equilibrium.BalancedCancellation
public import CQL.Dynamics.BalancedEnergy
public import CQL.Dynamics.ForwardDomain
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Dissipation of the weighted cosh function

December 24, Appendix I, physical pp. 148–149, lines 9446–9465. The
first derivative identity allows either actual frequencies or current
propensities as weights. Only the former obey the joint frequency filter.
-/

@[expose] public section
noncomputable section
namespace CQL.Balanced

open Real Set

/-- Scalar comparison including the initial endpoint. -/
theorem decay {E dE : ℝ → ℝ} {a t : ℝ} (ht : 0 ≤ t)
    (hd : ∀ u ∈ Icc 0 t, HasDerivWithinAt E (dE u) (Ici 0) u)
    (hle : ∀ u ∈ Icc 0 t, dE u ≤ -(a * E u)) :
    E t ≤ exp (-(a*t)) * E 0 := by
  let L := fun u => exp (a*u) * E u
  let dL := fun u => exp (a*u)*a*E u + exp (a*u)*dE u
  have hL (u : ℝ) (hu : u ∈ Icc 0 t) : HasDerivWithinAt L (dL u) (Icc 0 t) u := by
    have hex : HasDerivAt (fun s => exp (a*s)) (exp (a*u)*a) u := by
      simpa using ((hasDerivAt_id u).const_mul a).exp
    exact hex.hasDerivWithinAt.mul ((hd u hu).mono Icc_subset_Ici_self)
  have hm : AntitoneOn L (Icc 0 t) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t)
      (HasDerivWithinAt.continuousOn hL)
      (fun u hu => (hL u (interior_subset hu)).mono interior_subset) ?_
    intro u hu
    dsimp only [dL]
    linarith only [mul_le_mul_of_nonneg_left (hle u (interior_subset hu)) (exp_pos (a*u)).le]
  have h := hm (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  rw [exp_neg,le_inv_mul_iff₀ (exp_pos _)]
  simpa [L] using h

variable {S : Type*} [Fintype S] [DecidableEq S] {T : ReducedTree S}
    {β : Sensitivity} {c : ℝ} {I : Set ℝ} {t : ℝ}

/-- The valuation derivative enters only through `xₛ v'ₛ = Λₛ(gₛ-vₛ)`. -/
theorem energy_deriv (h : Balanced T c) {v x : ℝ → Valuation S} {dv dx : Valuation S}
    (hv : ∀ s, HasDerivWithinAt (fun u => v u s) (dv s) I t)
    (hx : ∀ s, HasDerivWithinAt (fun u => x u s) (dx s) I t)
    (he : ∀ s, x t s * dv s = propensity T β (v t) s * normalizedDrift T β (v t) s) :
    HasDerivWithinAt (fun u => energy β c (v u) (x u))
      (∑ s, dx s * (cosh (β * (v t s - c)) - 1) -
        ∑ s, propensity T β (v t) s * ((β * (v t s - c)) * sinh (β * (v t s - c)))) I t := by
  have hd := HasDerivWithinAt.fun_sum (u := Finset.univ) fun s _ =>
    (hx s).mul ((((hv s).sub_const c).const_mul (β : ℝ)).cosh.sub_const 1)
  apply hd.congr_deriv
  have hzero := h.cancellation β (v t)
  rw [← Finset.sum_sub_distrib]
  refine Eq.trans ?_ (add_zero _)
  rw [← mul_zero (β : ℝ), ← hzero, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hs := (he s).trans (propensity_mul_normalizedDrift T β (v t) s)
  linear_combination (β : ℝ) * sinh (β * (v t s - c)) * hs

variable {z : ℝ → Valuation S × Valuation S}

/-- Exact derivative along the physical joint dynamics. -/
theorem joint_deriv (h : Balanced T c) (hz : IsJointTrajectoryOn T β z I) (ht : t ∈ I) :
    HasDerivWithinAt (fun u => energy β c (z u).1 (z u).2)
      (-energy β c (z t).1 (z t).2 +
        ∑ s, propensity T β (z t).1 s * (cosh (β * ((z t).1 s - c)) - 1 -
          (β * ((z t).1 s - c)) * sinh (β * ((z t).1 s - c)))) I t := by
  have hd := h.energy_deriv (β := β) (v := fun u => (z u).1) (x := fun u => (z u).2)
    (fun s => (jointTrajectory_deriv_coords hz.2 ht s).1)
    (fun s => (jointTrajectory_deriv_coords hz.2 ht s).2)
    (fun s => by rw [← mul_assoc, mul_div_cancel₀ _ ((hz.1 ht).2.1 s).ne']; rfl)
  apply hd.congr_deriv
  rw [energy, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The nonpositive remainder yields the printed unit-rate bound. -/
theorem joint_energy_le (h : Balanced T c) (hz : IsJointTrajectoryOn T β z (Ici 0)) (ht : 0 ≤ t) :
    energy β c (z t).1 (z t).2 ≤ exp (-t) * energy β c (z 0).1 (z 0).2 := by
  have hd (u : ℝ) (hu : u ∈ Icc 0 t) := h.joint_deriv hz (show u ∈ Ici 0 from hu.1)
  have he := decay (a := 1) ht hd
  rw [one_mul] at he
  apply he
  intro u _
  rw [one_mul]
  exact add_le_of_nonpos_right (Finset.sum_nonpos fun s _ =>
    mul_nonpos_of_nonneg_of_nonpos (propensity_pos T β _ s).le (sub_nonpos.mpr (cosh_dissipation _)))

end CQL.Balanced
