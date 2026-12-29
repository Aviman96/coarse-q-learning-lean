module

public import CQL.Welfare.Clock
import Mathlib.Tactic.Ring

/-!
# The clock equivalent for any positive real pseudocounts

Promote the independent calculation in
Audit/December/production/cycle-capture-final/Clock.lean
to a reusable statement for the standing experiment.
-/

@[expose] public section
noncomputable section
namespace CQL.StandingModel

open Set Filter
open scoped Topology

/-- Either integral bound has the required coefficient of log n. -/
theorem shiftedLog {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => Real.log ((c+n)/c) / Real.log n) atTop (𝓝 1) := by
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have hr : Tendsto (fun n : ℕ => (c+n)/n) atTop (𝓝 1) := by
    have ht := (hn.const_div_atTop c).add_const 1
    rw [zero_add] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n h
    rw [add_div,div_self (Nat.cast_ne_zero.mpr h.ne')]
  have hs := ((hr.log one_ne_zero).sub_const (Real.log c)).div_atTop
    (Real.tendsto_log_atTop.comp hn)
  have ht := hs.const_add 1
  rw [add_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with n h
  have h₁ : (1:ℝ) < n := by exact_mod_cast h
  have h₀ := zero_lt_one.trans h₁
  have hp := add_pos hc h₀
  simp only [Function.comp_apply, Real.log_div hp.ne' hc.ne', Real.log_div hp.ne' h₀.ne']
  rw [← div_self (Real.log_pos h₁).ne',← add_div]
  ring

/-- TeX lines 300–307 and 5352, for arbitrary positive real prior counts. -/
theorem exactClock {S : Type*} [Fintype S] [Nonempty S] (κ : Prior S) :
    Tendsto (fun n : ℕ => learningClock κ n / Real.log n) atTop (𝓝 1) := by
  have hc := priorMass_pos κ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (shiftedLog (add_pos hc zero_lt_one)) (shiftedLog hc) ?_ ?_ <;>
    filter_upwards [eventually_gt_atTop 1] with n hn
  · have h := (learningClock_sub_log_bounds κ (Nat.zero_le n)).1
    have h₀ : learningClock κ 0 = 0 := by simp [learningClock]
    rw [h₀,sub_zero,Nat.cast_zero,add_zero] at h
    exact div_le_div_of_nonneg_right h (Real.log_pos (by exact_mod_cast hn)).le
  · have h := (learningClock_sub_log_bounds κ (Nat.zero_le n)).2
    have h₀ : learningClock κ 0 = 0 := by simp [learningClock]
    rw [h₀,sub_zero,Nat.cast_zero,add_zero] at h
    exact div_le_div_of_nonneg_right h (Real.log_pos (by exact_mod_cast hn)).le

end CQL.StandingModel
