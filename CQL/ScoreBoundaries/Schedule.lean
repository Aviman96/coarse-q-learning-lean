module

public import CQL.ScoreBoundaries.Boundary
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! # The printed k-squared schedule at equal endpoints -/

@[expose] public section
noncomputable section

open Filter Set
open scoped Topology
namespace CQL.ScoreBoundaries
open ConflictingMenus ConflictingMenus.Label

def schedule (k : ℕ) : Valuation Label
  | A => -1 / k
  | B => 1 / k
  | C => 0

def direction : Valuation Label
  | A => -1
  | B => 1
  | C => 0

theorem scores_zero : Tendsto schedule atTop (𝓝 0) := by
  apply tendsto_pi_nhds.mpr
  intro i
  cases i
  · exact (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop (-1)
  · exact (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop 1
  · exact tendsto_const_nhds

theorem calibrated :
    Tendsto (fun k => Metric.infDist (schedule k) (payoffBox boundary)) atTop (𝓝 0) := by
  have hz : (0 : Valuation Label) ∈ payoffBox boundary := by
    rw [boundary_box]
    norm_num
  exact squeeze_zero (fun k => Metric.infDist_nonneg)
    (fun k => Metric.infDist_le_dist_of_mem hz) (tendsto_iff_dist_tendsto_zero.mp scores_zero)

theorem rescale (k : ℕ) (hk : 1 ≤ k) :
    logitProfile support ((k : Sensitivity)^2) (schedule k) =
      logitProfile support (k : Sensitivity) direction := by
  have h : (k : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hk)
  have he (s : Label) : (k : ℝ)^2 * schedule k s = (k : ℝ) * direction s := by
    cases s <;> simp [schedule, direction] <;> field_simp
  apply Subtype.ext
  funext m i
  simp only [logitProfile, logit, logitDenom, NNReal.coe_pow, NNReal.coe_natCast, he]

theorem limit_policy :
    Tendsto (fun k : ℕ => logitProfile support ((k : Sensitivity)^2) (schedule k))
      atTop (𝓝 (pureProfile oracleSelector)) := by
  have hd : IsStrictSelector support direction oracleSelector := by
    rw [efficient_iff]
    norm_num [direction]
  have h : Tendsto (fun k : ℕ => (k : Sensitivity)) atTop atTop := tendsto_natCast_atTop_atTop
  exact (hd.tendsto_logitProfile.comp h).congr' (by
    filter_upwards [eventually_ge_atTop 1] with k hk using (rescale k hk).symm)

theorem efficient_probabilities (m : Menu support) :
    Tendsto (fun k : ℕ =>
        (logitProfile support ((k : Sensitivity)^2) (schedule k)).val m (oracleSelector m).val)
      atTop (𝓝 1) := by
  simpa [pureProfile] using tendsto_pi_nhds.mp
    (tendsto_pi_nhds.mp (tendsto_subtype_rng.mp limit_policy) m) (oracleSelector m).val

end CQL.ScoreBoundaries
