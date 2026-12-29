module

public import CQL.Core.HarmonicIdentities
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Harmonic scores under a finite prior and constant observations -/

@[expose] public section
noncomputable section
open Filter
open scoped Topology

namespace CQL.ScoreBoundaries
variable {S : Type*} [DecidableEq S]

theorem harmonic_bound (κ : Prior S) (v : Valuation S) (c : ℕ → S) (r : ℕ → ℝ)
    (n : ℕ) (s : S) {B : ℝ} (hv : |v s| ≤ B) (hr : ∀ i, |r i| ≤ B) :
    |learningValuation κ v c r n s| ≤ B := by
  have hp := prior_add_visitsBefore_pos κ c n s
  rw [learningValuation_eq_sampleAverage, abs_div, abs_of_pos hp, div_le_iff₀ hp, mul_add]
  apply (abs_add_le _ _).trans
  refine add_le_add ?_ ?_
  · rw [abs_mul, abs_of_pos (κ.property s), mul_comm B]
    exact mul_le_mul_of_nonneg_left hv (κ.property s).le
  · rw [visitsBefore_eq_sum_indicator, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    by_cases h : c i = s
    · simpa [visitIndicator, h] using hr i
    · simp [visitIndicator, h]

theorem harmonic_constant (κ : Prior S) (v : Valuation S) (c : ℕ → S) (r : ℕ → ℝ)
    (s : S) {a : ℝ} (hr : ∀ k, c k = s → r k = a) (n : ℕ) :
    learningValuation κ v c r n s = a + κ.val s * (v s - a) /
      (κ.val s + (visitsBefore c n s : ℝ)) := by
  have he : (∑ i ∈ Finset.range n, visitIndicator c i s * r i) =
      (visitsBefore c n s : ℝ) * a := by
    rw [visitsBefore_eq_sum_indicator, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by
      by_cases h : c i = s
      · rw [hr i h]
      · simp [visitIndicator, h]
  rw [learningValuation_eq_sampleAverage, he]
  have hp := prior_add_visitsBefore_pos κ c n s
  field_simp
  ring

theorem harmonic_limit (κ : Prior S) (v : Valuation S) (c : ℕ → S) (r : ℕ → ℝ)
    (s : S) {a : ℝ} (hr : ∀ k, c k = s → r k = a)
    (h : Tendsto (fun n => (visitsBefore c n s : ℝ)) atTop atTop) :
    Tendsto (fun n => learningValuation κ v c r n s) atTop (𝓝 a) := by
  simp only [harmonic_constant κ v c r s hr]
  simpa using (((tendsto_atTop_add_const_left atTop (κ.val s) h).const_div_atTop
    (κ.val s * (v s - a))).const_add a)

end CQL.ScoreBoundaries
