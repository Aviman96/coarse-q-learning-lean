module

public import CQL.Core.Recursion

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Exact identities on an observed learning path

Main text (2)–(4), lines 156–202 (PDF pp. 7–8), and Appendix A,
equations (A.8) and (A.10), lines 278–284 and 332–339 (PDF pp. 50–51).
The choice and real reward sequences are arbitrary.
-/

@[expose] public section

namespace CQL

variable {S : Type*}

theorem priorMass_pos [Fintype S] [Nonempty S] (κ : Prior S) : 0 < priorMass κ :=
  Finset.sum_pos (fun s _ => κ.property s) Finset.univ_nonempty

theorem priorMass_add_time_pos [Fintype S] [Nonempty S] (κ : Prior S) (k : ℕ) :
    0 < priorMass κ + (k : ℝ) :=
  add_pos_of_pos_of_nonneg (priorMass_pos κ) (Nat.cast_nonneg _)

variable [DecidableEq S]

@[simp] theorem visitsBefore_zero (choice : ℕ → S) (s : S) :
    visitsBefore choice 0 s = 0 := by
  simp [visitsBefore]

/-- In real coordinates, the before-period count is the sum of past visit indicators. -/
theorem visitsBefore_eq_sum_indicator (choice : ℕ → S) (k : ℕ) (s : S) :
    (visitsBefore choice k s : ℝ) = ∑ j ∈ Finset.range k, visitIndicator choice j s :=
  Finset.natCast_card_filter _ _

theorem visitsBefore_succ (choice : ℕ → S) (k : ℕ) (s : S) :
    (visitsBefore choice (k + 1) s : ℝ) = visitsBefore choice k s + visitIndicator choice k s := by
  rw [visitsBefore_eq_sum_indicator, Finset.sum_range_succ, ← visitsBefore_eq_sum_indicator]

theorem sum_visitIndicator [Fintype S] (choice : ℕ → S) (k : ℕ) :
    ∑ s, visitIndicator choice k s = 1 := by
  simp [visitIndicator]

theorem sum_visitsBefore [Fintype S] (choice : ℕ → S) (k : ℕ) :
    ∑ s, visitsBefore choice k s = k := by
  simpa [visitsBefore] using Finset.sum_card_fiberwise_eq_card_filter (Finset.range k) Finset.univ choice

theorem prior_add_visitsBefore_pos (κ : Prior S) (choice : ℕ → S) (k : ℕ) (s : S) :
    0 < κ.val s + (visitsBefore choice k s : ℝ) :=
  add_pos_of_pos_of_nonneg (κ.property s) (Nat.cast_nonneg _)

theorem gain_pos (κ : Prior S) (choice : ℕ → S) (k : ℕ) (s : S) : 0 < gain κ choice k s :=
  one_div_pos.mpr (add_pos (prior_add_visitsBefore_pos κ choice k s) one_pos)

/-- The first visit has the same gain regardless of its calendar date. -/
theorem gain_of_visitsBefore_eq_zero (κ : Prior S) (choice : ℕ → S) (k : ℕ) (s : S)
    (h : visitsBefore choice k s = 0) : gain κ choice k s = 1 / (κ.val s + 1) := by
  simp [gain, h]

@[simp] theorem learningValuation_zero (κ : Prior S) (v₀ : Valuation S) (choice : ℕ → S)
    (reward : ℕ → ℝ) : learningValuation κ v₀ choice reward 0 = v₀ := rfl

theorem learningValuation_succ (κ : Prior S) (v₀ : Valuation S) (choice : ℕ → S)
    (reward : ℕ → ℝ) (k : ℕ) (s : S) :
    learningValuation κ v₀ choice reward (k + 1) s = learningValuation κ v₀ choice reward k s +
      visitIndicator choice k s * gain κ choice k s * (reward k - learningValuation κ v₀ choice reward k s) :=
  rfl

/-- Accumulated weight times valuation is the prior contribution plus the observed reward sum. -/
theorem learningValuation_mul_weight (κ : Prior S) (v₀ : Valuation S) (choice : ℕ → S)
    (reward : ℕ → ℝ) (k : ℕ) (s : S) :
    learningValuation κ v₀ choice reward k s * (κ.val s + visitsBefore choice k s) =
      κ.val s * v₀ s + ∑ j ∈ Finset.range k, visitIndicator choice j s * reward j := by
  induction k with
  | zero => simp [mul_comm]
  | succ k ih =>
    rw [learningValuation_succ, visitsBefore_succ, Finset.sum_range_succ,
      ← add_assoc (κ.val s * v₀ s), ← ih]
    by_cases h : choice k = s
    · simp only [visitIndicator, ite_eq_left h, one_mul, gain, ← add_assoc]
      have hden := (add_pos (prior_add_visitsBefore_pos κ choice k s) one_pos).ne'
      field_simp [hden]
      ring
    · simp [visitIndicator, h]

/-- Main (4) and Appendix (A.8), evaluated immediately before the observation in period `k`. -/
theorem learningValuation_eq_sampleAverage (κ : Prior S) (v₀ : Valuation S) (choice : ℕ → S)
    (reward : ℕ → ℝ) (k : ℕ) (s : S) :
    learningValuation κ v₀ choice reward k s =
      (κ.val s * v₀ s + ∑ j ∈ Finset.range k, visitIndicator choice j s * reward j) /
        (κ.val s + visitsBefore choice k s) :=
  (eq_div_iff (prior_add_visitsBefore_pos κ choice k s).ne').mpr
    (learningValuation_mul_weight κ v₀ choice reward k s)

variable [Fintype S]

theorem learningFrequency_pos (κ : Prior S) (choice : ℕ → S) (k : ℕ) (s : S) :
    0 < learningFrequency κ choice k s := by
  let : Nonempty S := ⟨s⟩
  exact div_pos (prior_add_visitsBefore_pos κ choice k s) (priorMass_add_time_pos κ k)

theorem learningFrequency_mem_positiveSimplex (κ : Prior S) (choice : ℕ → S) (k : ℕ) :
    learningFrequency κ choice k ∈ positiveSimplex S := by
  let : Nonempty S := ⟨choice k⟩
  refine ⟨learningFrequency_pos κ choice k, ?_⟩
  simp only [learningFrequency, ← Finset.sum_div, Finset.sum_add_distrib, ← Nat.cast_sum,
    sum_visitsBefore]
  exact div_self (priorMass_add_time_pos κ k).ne'

theorem learningStatistic_eq_mul (κ : Prior S) (v₀ : Valuation S) (choice : ℕ → S)
    (reward : ℕ → ℝ) (k : ℕ) :
    learningStatistic κ v₀ choice reward k =
      learningFrequency κ choice k * learningValuation κ v₀ choice reward k := rfl

theorem learningStatistic_div_frequency (κ : Prior S) (v₀ : Valuation S) (choice : ℕ → S)
    (reward : ℕ → ℝ) (k : ℕ) :
    learningStatistic κ v₀ choice reward k / learningFrequency κ choice k =
      learningValuation κ v₀ choice reward k := by
  funext s
  exact mul_div_cancel_left₀ _ (learningFrequency_pos κ choice k s).ne'

/-- Every statistic has the common denominator `χ + k` and its own accumulated reward numerator. -/
theorem learningStatistic_eq_rewardSum_div (κ : Prior S) (v₀ : Valuation S) (choice : ℕ → S)
    (reward : ℕ → ℝ) (k : ℕ) (s : S) :
    learningStatistic κ v₀ choice reward k s =
      (κ.val s * v₀ s + ∑ j ∈ Finset.range k, visitIndicator choice j s * reward j) /
        (priorMass κ + k) := by
  rw [learningStatistic_eq_mul, Pi.mul_apply, learningFrequency, div_mul_eq_mul_div,
    mul_comm (κ.val s + _), learningValuation_mul_weight]

private theorem ratio_increment (total observation : ℝ) {weight : ℝ} (hw : 0 < weight) :
    (total + observation) / (weight + 1) - total / weight =
      1 / (weight + 1) * (observation - total / weight) := by
  have hw' := (add_pos hw one_pos).ne'
  field_simp [hw.ne', hw']
  ring

/-- The first coordinate of Appendix (A.10), for the update from `k` to `k + 1`. -/
theorem learningFrequency_sub (κ : Prior S) (choice : ℕ → S) (k : ℕ) (s : S) :
    learningFrequency κ choice (k + 1) s - learningFrequency κ choice k s =
      commonGain κ k * (visitIndicator choice k s - learningFrequency κ choice k s) := by
  let : Nonempty S := ⟨s⟩
  simp only [learningFrequency, commonGain, Nat.cast_add_one, visitsBefore_succ, ← add_assoc]
  exact ratio_increment _ _ (priorMass_add_time_pos κ k)

/-- The second coordinate of Appendix (A.10) uses the same common gain as the frequency. -/
theorem learningStatistic_sub (κ : Prior S) (v₀ : Valuation S) (choice : ℕ → S)
    (reward : ℕ → ℝ) (k : ℕ) (s : S) :
    learningStatistic κ v₀ choice reward (k + 1) s - learningStatistic κ v₀ choice reward k s =
      commonGain κ k * (visitIndicator choice k s * reward k -
        learningStatistic κ v₀ choice reward k s) := by
  let : Nonempty S := ⟨s⟩
  simp only [learningStatistic_eq_rewardSum_div, commonGain, Finset.sum_range_succ,
    Nat.cast_add_one, ← add_assoc]
  exact ratio_increment _ _ (priorMass_add_time_pos κ k)

end CQL
