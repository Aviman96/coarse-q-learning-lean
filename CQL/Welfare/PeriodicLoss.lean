module

public import CQL.Dynamics.FrequencyFilter
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Welfare loss at every phase of a periodic orbit

December 24, Proposition F.2(iii), lines 6188–6195 and 6248–6259 (physical PDF page 108).
Here `H` and `W` are the statistic and expected welfare along a complete trajectory.
The scalar calculation needs no assumption on how the period or the phase was selected.
-/

@[expose] public section

noncomputable section

open Set

namespace CQL

variable {H W : ℝ → ℝ} {oracle T : ℝ}

/-- The exact one-period loss formula. Integrate the deficit equation from `t - T` to `t`,
then identify the two endpoint values. -/
theorem periodic_loss_eq (hT : 0 < T) (hH : Function.Periodic H T) (hc : Continuous W)
    (hd : ∀ t, HasDerivAt H (W t - H t) t) (t : ℝ) :
    oracle - H t = 1 / (1 - Real.exp (-T)) *
      ∫ u in (0 : ℝ)..T, Real.exp (-u) * (oracle - W (t - u)) := by
  have hx (u : ℝ) (_ : u ∈ Icc (t - T) t) :
      HasDerivWithinAt (fun s => oracle - H s) ((oracle - W u) - (oracle - H u))
        (Icc (t - T) t) u := by
    simpa only [neg_sub, sub_sub_sub_cancel_left] using
      ((hd u).const_sub oracle).hasDerivWithinAt (s := Icc (t - T) t)
  have he := relaxation_integral_eq (f := fun s => oracle - W s) hx
    (continuous_const.sub hc).continuousOn (t := t) ⟨sub_le_self _ hT.le, le_rfl⟩
  have hchange := intervalIntegral.integral_comp_sub_left (a := 0) (b := T)
    (fun s => Real.exp (-(t - s)) * (oracle - W s)) t
  simp only [sub_sub_cancel, sub_zero] at hchange
  rw [sub_sub_cancel, hH.sub_eq, ← hchange] at he
  have hpos : 0 < 1 - Real.exp (-T) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hT))
  rw [div_mul_eq_mul_div, one_mul, eq_div_iff hpos.ne']
  linarith only [he]

/-- The unweighted deficit over any turn uses the same mean expected payoff. -/
theorem periodic_deficit_integral (hT : 0 < T) (hW : Function.Periodic W T)
    (hc : Continuous W) (t : ℝ) :
    (∫ u in (0 : ℝ)..T, oracle - W (t - u)) =
      T * (oracle - T⁻¹ * ∫ s in (0 : ℝ)..T, W s) := by
  have hturn := hW.intervalIntegral_add_eq (t - T) 0
  rw [sub_add_cancel, zero_add] at hturn
  rw [intervalIntegral.integral_comp_sub_left (fun s => oracle - W s) t, sub_zero,
    intervalIntegral.integral_sub intervalIntegrable_const (hc.intervalIntegrable _ _),
    hturn, intervalIntegral.integral_const, smul_eq_mul, sub_sub_cancel,
    mul_sub, ← mul_assoc, mul_inv_cancel₀ hT.ne', one_mul]

/-- Proposition F.2(iii), both inequalities at every phase. The mean is over one period
of the forcing `W`, with no strictness or positivity assumption on either payoff. -/
theorem periodic_loss_bounds (hT : 0 < T) (hH : Function.Periodic H T)
    (hW : Function.Periodic W T) (hc : Continuous W)
    (hd : ∀ t, HasDerivAt H (W t - H t) t) (hbound : ∀ t, W t ≤ oracle) (t : ℝ) :
    T / (Real.exp T - 1) * (oracle - T⁻¹ * ∫ s in (0 : ℝ)..T, W s) ≤ oracle - H t ∧
    oracle - H t ≤ T / (1 - Real.exp (-T)) * (oracle - T⁻¹ * ∫ s in (0 : ℝ)..T, W s) := by
  let d (u : ℝ) := oracle - W (t - u)
  have hd0 (u : ℝ) : 0 ≤ d u := sub_nonneg.mpr (hbound _)
  have hdC : Continuous d := continuous_const.sub (hc.comp (continuous_const.sub continuous_id))
  have hkC : Continuous (fun u => Real.exp (-u) * d u) :=
    (Real.continuous_exp.comp continuous_id.neg).mul hdC
  have hlo := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume)
    (f := fun u => Real.exp (-T) * d u) hT.le
    ((continuous_const.mul hdC).intervalIntegrable _ _) (hkC.intervalIntegrable _ _)
    (fun u hu => mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hu.2)) (hd0 u))
  have hhi := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hT.le
    (hkC.intervalIntegrable _ _) (hdC.intervalIntegrable _ _)
    (fun u hu => mul_le_of_le_one_left (hd0 u)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu.1)))
  have hturn : (∫ u in (0 : ℝ)..T, d u) =
      T * (oracle - T⁻¹ * ∫ s in (0 : ℝ)..T, W s) :=
    periodic_deficit_integral hT hW hc t
  rw [intervalIntegral.integral_const_mul, hturn] at hlo
  rw [hturn] at hhi
  have hpos : 0 < 1 - Real.exp (-T) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hT))
  have hfac : 1 / (1 - Real.exp (-T)) * Real.exp (-T) = 1 / (Real.exp T - 1) := by
    rw [div_mul_eq_mul_div, one_mul, div_eq_div_iff hpos.ne'
      (sub_pos.mpr (Real.one_lt_exp_iff.mpr hT)).ne',
      mul_sub, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, one_mul]
  have hnn := (one_div_pos.mpr hpos).le
  rw [periodic_loss_eq hT hH hc hd t]
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hlo hnn)
    rw [← mul_assoc, hfac]
    exact le_of_eq (by ring)
  · refine le_trans (mul_le_mul_of_nonneg_left hhi hnn) ?_
    exact le_of_eq (by ring)

end CQL
