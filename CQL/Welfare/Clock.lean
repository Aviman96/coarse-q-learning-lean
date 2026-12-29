module

public import CQL.Core.HarmonicIdentities
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Learning time and the share of recent observations

December 24, lines 1166–1169 and 6262–6266 (physical PDF pages 29 and 108).
The clock is sampled just before update `k`. We count dates `k < N` by their
learning-time age relative to `learningClock κ N`, with either endpoint convention.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology

namespace CQL

variable {S : Type*} [Fintype S] [Nonempty S] (κ : Prior S) {T : ℝ}

private theorem shifted_reciprocal_integral (c : ℝ) (hc : 0 < c) (m N : ℕ) :
    (∫ x in (m : ℝ)..(N : ℝ), 1 / (c + x)) = Real.log ((c + N) / (c + m)) := by
  rw [intervalIntegral.integral_comp_add_left (fun x : ℝ => 1 / x) c,
    integral_one_div_of_pos (add_pos_of_pos_of_nonneg hc (Nat.cast_nonneg _))
      (add_pos_of_pos_of_nonneg hc (Nat.cast_nonneg _))]

/-- Integral comparison with the exact shift in `commonGain`. Left endpoints for the
lower bound and right endpoints for the upper bound produce the same discrete sum. -/
theorem learningClock_sub_log_bounds {m N : ℕ} (hm : m ≤ N) :
    Real.log ((priorMass κ + 1 + N) / (priorMass κ + 1 + m)) ≤
      learningClock κ N - learningClock κ m ∧
    learningClock κ N - learningClock κ m ≤
      Real.log ((priorMass κ + N) / (priorMass κ + m)) := by
  have hanti (c : ℝ) (hc : 0 < c) :
      AntitoneOn (fun x => 1 / (c + x)) (Icc (m : ℝ) N) := by
    intro x hx y _ hxy
    exact one_div_le_one_div_of_le
      (add_pos_of_pos_of_nonneg hc ((Nat.cast_nonneg _).trans hx.1))
      (add_le_add_right hxy c)
  have hc := priorMass_pos κ
  have hc' := add_pos hc zero_lt_one
  unfold learningClock
  rw [← Finset.sum_Ico_eq_sub _ hm]
  constructor
  · have hlo := (hanti _ hc').integral_le_sum_Ico hm
    rw [shifted_reciprocal_integral _ hc'] at hlo
    simpa only [commonGain, add_right_comm (priorMass κ) 1] using hlo
  · have hhi := (hanti _ hc).sum_le_integral_Ico hm
    rw [shifted_reciprocal_integral _ hc] at hhi
    simpa only [commonGain, Nat.cast_add, Nat.cast_one, ← add_assoc] using hhi

private theorem clock_floor_le (hT : 0 < T) (N : ℕ) :
    ⌊(N : ℝ) * Real.exp (-T)⌋₊ ≤ N :=
  Nat.floor_le_of_le (mul_le_of_le_one_right (Nat.cast_nonneg _)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hT.le)))

private theorem tendsto_clock_floor_ratio (T : ℝ) :
    Tendsto (fun N : ℕ => (⌊(N : ℝ) * Real.exp (-T)⌋₊ : ℝ) / N)
      atTop (𝓝 (Real.exp (-T))) := by
  simpa only [Function.comp_def, mul_comm (Real.exp (-T))] using
    (tendsto_nat_floor_mul_div_atTop (Real.exp_pos (-T)).le).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))

private theorem tendsto_clock_log_ratio (T c : ℝ) :
    Tendsto (fun N : ℕ => Real.log ((c + N) / (c + ⌊(N : ℝ) * Real.exp (-T)⌋₊)))
      atTop (𝓝 T) := by
  have hc := (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop c
  have hn : Tendsto (fun N : ℕ => c / N + 1) atTop (𝓝 (0 + 1)) :=
    hc.add tendsto_const_nhds
  have hq := hn.div (hc.add (tendsto_clock_floor_ratio T))
    (add_pos_of_nonneg_of_pos le_rfl (Real.exp_pos (-T))).ne'
  have he : (0 + (1 : ℝ)) / (0 + Real.exp (-T)) = Real.exp T := by
    rw [zero_add, zero_add, one_div, Real.exp_neg, inv_inv]
  rw [he] at hq
  have hlog := hq.log (Real.exp_pos _).ne'
  rw [Real.log_exp] at hlog
  refine hlog.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp only [Pi.div_apply]
  rw [← div_self hne, ← add_div, ← add_div, div_div_div_cancel_right₀ hne]

/-- The window starting at the proposed calendar index has limiting length `T`
in the actual harmonic clock. -/
theorem tendsto_learningClock_sub_floor (hT : 0 < T) :
    Tendsto (fun N : ℕ => learningClock κ N -
      learningClock κ ⌊(N : ℝ) * Real.exp (-T)⌋₊) atTop (𝓝 T) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le
    (tendsto_clock_log_ratio T (priorMass κ + 1)) (tendsto_clock_log_ratio T (priorMass κ))
    (fun N => (learningClock_sub_log_bounds κ (clock_floor_le hT N)).1)
    (fun N => (learningClock_sub_log_bounds κ (clock_floor_le hT N)).2)

private theorem tendsto_clock_tail_share (hT : 0 < T) :
    Tendsto (fun N : ℕ =>
      ((Finset.Ico ⌊(N : ℝ) * Real.exp (-T)⌋₊ N).card : ℝ) / N)
      atTop (𝓝 (1 - Real.exp (-T))) := by
  refine ((tendsto_clock_floor_ratio T).const_sub 1).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  rw [Nat.card_Ico, Nat.cast_sub (clock_floor_le hT N), sub_div,
    div_self (Nat.cast_ne_zero.mpr hN.ne')]

/-- Invert the clock comparison. Any test that includes ages strictly below `T` and
excludes ages strictly above `T` gives the same limiting share. -/
private theorem tendsto_learningClock_recent (hT : 0 < T) (p : ℝ → Prop) [DecidablePred p]
    (hin : ∀ x, x < T → p x) (hout : ∀ x, p x → x ≤ T) :
    Tendsto (fun N : ℕ => (((Finset.range N).filter
      (fun k => p (learningClock κ N - learningClock κ k))).card : ℝ) / N)
      atTop (𝓝 (1 - Real.exp (-T))) := by
  have hclock : Monotone (learningClock κ) := by
    refine monotone_nat_of_le_succ (fun n => ?_)
    unfold learningClock
    rw [Finset.sum_range_succ]
    exact le_add_of_nonneg_right
      (one_div_pos.mpr (add_pos (priorMass_add_time_pos κ n) zero_lt_one)).le
  have hc : Continuous (fun t : ℝ => 1 - Real.exp (-t)) :=
    continuous_const.sub (Real.continuous_exp.comp continuous_id.neg)
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro a ha
    -- Choose a slightly shorter window, so the full calendar tail eventually qualifies.
    have hpos : ∀ᶠ u in 𝓝[<] T, 0 < u :=
      (eventually_gt_nhds hT).filter_mono nhdsWithin_le_nhds
    have hlt : ∀ᶠ u in 𝓝[<] T, u < T := self_mem_nhdsWithin
    have ha' : ∀ᶠ u in 𝓝[<] T, a < 1 - Real.exp (-u) :=
      hc.continuousWithinAt.tendsto.eventually_const_lt ha
    obtain ⟨U, hU, hUT, haU⟩ := (hpos.and (hlt.and ha')).exists
    filter_upwards [(tendsto_learningClock_sub_floor κ hU).eventually_lt_const hUT,
      (tendsto_clock_tail_share hU).eventually_const_lt haU] with N htime hshare
    refine hshare.trans_le (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (Finset.card_le_card ?_)) (Nat.cast_nonneg _))
    intro k hk
    obtain ⟨hstart, hend⟩ := Finset.mem_Ico.mp hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hend,
      hin _ ((sub_le_sub_left (hclock hstart) _).trans_lt htime)⟩
  · intro b hb
    -- A slightly longer window eventually covers every qualifying date.
    have hgt : ∀ᶠ u in 𝓝[>] T, T < u := self_mem_nhdsWithin
    have hb' : ∀ᶠ u in 𝓝[>] T, 1 - Real.exp (-u) < b :=
      hc.continuousWithinAt.tendsto.eventually_lt_const hb
    obtain ⟨U, hTU, hbU⟩ := (hgt.and hb').exists
    have hU := hT.trans hTU
    filter_upwards [(tendsto_learningClock_sub_floor κ hU).eventually_const_lt hTU,
      (tendsto_clock_tail_share hU).eventually_lt_const hbU] with N htime hshare
    refine lt_of_le_of_lt (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (Finset.card_le_card ?_)) (Nat.cast_nonneg _)) hshare
    intro k hk
    obtain ⟨hend, hage⟩ := Finset.mem_filter.mp hk
    refine Finset.mem_Ico.mpr ⟨?_, Finset.mem_range.mp hend⟩
    exact le_of_not_gt fun h =>
      (not_lt_of_ge (hout _ hage)) (htime.trans_le (sub_le_sub_left (hclock h.le) _))

/-- The share of dates in the last `T` learning-time units, including a date at the cutoff. -/
theorem tendsto_learningClock_share_le (hT : 0 < T) :
    Tendsto (fun N : ℕ => (((Finset.range N).filter
      (fun k => learningClock κ N - learningClock κ k ≤ T)).card : ℝ) / N)
      atTop (𝓝 (1 - Real.exp (-T))) :=
  tendsto_learningClock_recent κ hT (· ≤ T) (fun _ h => h.le) (fun _ h => h)

/-- The share has the same limit if a date exactly at the cutoff is excluded. -/
theorem tendsto_learningClock_share_lt (hT : 0 < T) :
    Tendsto (fun N : ℕ => (((Finset.range N).filter
      (fun k => learningClock κ N - learningClock κ k < T)).card : ℝ) / N)
      atTop (𝓝 (1 - Real.exp (-T))) :=
  tendsto_learningClock_recent κ hT (· < T) (fun _ h => h) (fun _ h => h.le)

end CQL
