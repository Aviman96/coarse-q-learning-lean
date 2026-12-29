module

public import CQL.Prominence.PolicyData
import Mathlib.Tactic.FieldSimp

/-!
# Finest-partition purchase limits for a common fixed policy

December 24, lines 7539–7581, physical pp. 124–125. Promote the proof in
Audit/M09/resumed-sparse-audit/FineLimits.lean, including equality at the
outside and competitor payoffs. The policy stays fixed in the limit.
-/

@[expose] public section
noncomputable section
open Filter
open scoped Topology
namespace CQL.Prominence.FineLimits

variable {J : ℕ}

private theorem competitive_scaled (M : Market J) (b : Sensitivity) (x : ℝ) :
    competitiveRate M b x = 1 / (1 + expValue b (M.outside - x) + expValue b (M.competitor - x)) := by
  rw [expValue_sub, expValue_sub]
  unfold competitiveRate fullDenom
  field_simp [(expValue_pos b x).ne']

theorem fine_promoted_limit (M : Market J) (x : ℝ) :
    Tendsto (fun b => promotedRate M b x) atTop (𝓝 (fineLimitRate x M.outside)) := by
  rcases lt_trichotomy x M.outside with lo | eq | hi
  · simpa [fineLimitRate, not_lt.mpr lo.le, lo.ne'] using
      (promotedRate_tendsto_zero (M := M) (v := fun _ => x) tendsto_const_nhds lo)
  · subst x
    norm_num [promotedRate_eq_inv, fineLimitRate, expValue]
  · simpa [fineLimitRate, hi] using (promotedRate_tendsto_one (M := M) (v := fun _ => x) tendsto_const_nhds hi)

theorem fine_competitive_limit (M : Market J) (x : ℝ) :
    Tendsto (fun b => competitiveRate M b x) atTop (𝓝 (fineLimitRate x M.competitor)) := by
  rcases lt_trichotomy x M.competitor with lo | eq | hi
  · simpa [fineLimitRate, not_lt.mpr lo.le, lo.ne'] using
      (competitiveRate_tendsto_zero (M := M) (v := fun _ => x) tendsto_const_nhds lo)
  · subst x
    have h := expValue_tendsto_zero (sub_neg.mpr M.outside_lt_competitor)
    have denominator := (h.const_add 1).add_const 1
    simpa [competitive_scaled, fineLimitRate, expValue, Pi.div_def, show (1 : ℝ) + 1 = 2 by norm_num] using
      (tendsto_const_nhds (x := (1 : ℝ))).div denominator (by norm_num)
  · have ho := expValue_tendsto_zero (sub_neg.mpr (M.outside_lt_competitor.trans hi))
    have hc := expValue_tendsto_zero (sub_neg.mpr hi)
    have denominator := (ho.const_add 1).add hc
    simpa [competitive_scaled, fineLimitRate, hi, expValue, Pi.div_def] using
      (tendsto_const_nhds (x := (1 : ℝ))).div denominator (by norm_num)

/-- The infinite evaluation in the mixed economic objective is the limit of
the actual finite evaluation at the same fixed stationary rule. -/
theorem population_limit (M : Market J) (p : Rule J) (share : ℝ) :
    Tendsto (fun b => populationProfit M (equilibriumBranch M) share (some b) p)
      atTop (𝓝 (populationProfit M (equilibriumBranch M) share none p)) := by
  have fine : Tendsto (fun b => fineSales M p (some b)) atTop (𝓝 (fineSales M p none)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    exact ((fine_promoted_limit M (M.product i)).const_mul (p i : ℝ)).add
      ((fine_competitive_limit M (M.product i)).const_mul (1 - (p i : ℝ)))
  exact (((equilibriumBranch_isBranch M p).profit_tendsto).const_mul share).add
    ((weighted_mean_tendsto fine M.margin).const_mul (1 - share))

end CQL.Prominence.FineLimits
