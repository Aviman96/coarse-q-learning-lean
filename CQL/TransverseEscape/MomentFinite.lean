module

public import CQL.TransverseEscape.MomentExpansion

/-!
# Moment bounds on all finite discounted sums

December 24, Appendix A, physical p. 59, lines 2627–2652.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace CQL.TransverseEscape

variable {Ω E : Type*} [mΩ : MeasurableSpace Ω] [NormedAddCommGroup E]
variable {P : Measure Ω} {F : Filtration ℕ mΩ} {n k j : ℕ} {D : ℕ → Ω → E} {K : ℝ}

namespace MomentProof

/-- Summing a reciprocal-square bound and keeping the initial denominator. -/
theorem sum_increments {Y : ℕ → Ω → ℝ} {a : ℝ} (hn : 1 ≤ n) (ha : 0 ≤ a)
    (hz : ∀ j ≤ n, ∀ᵐ x ∂P, Y j x = 0)
    (hs : ∀ k ≥ n, ∀ᵐ x ∂P, Y (k + 1) x ≤ Y k x + a / ((k : ℝ) + 1) ^ 2)
    (j : ℕ) : ∀ᵐ x ∂P, Y j x ≤ a / (n : ℝ) := by
  by_cases hj : j ≤ n
  · filter_upwards [hz j hj] with x hx using hx.le.trans (by positivity)
  have he (k : ℕ) (hk : n ≤ k) :
      a / ((k : ℝ) + 1) ^ 2 ≤ a / k - a / ((k : ℝ) + 1) := by
    have hk' : (0 : ℝ) < k := by exact_mod_cast hn.trans hk
    calc
      _ ≤ a / ((k : ℝ) * (k + 1)) := by
        apply div_le_div_of_nonneg_left ha (by positivity)
        nlinarith
      _ = _ := by field_simp; ring
  have hj' : n ≤ j := le_of_not_ge hj
  suffices ∀ᵐ x ∂P, Y j x ≤ a / n - a / j by
    filter_upwards [this] with x hx using hx.trans (sub_le_self _ (by positivity))
  clear hj
  induction j, hj' using Nat.le_induction with
  | base =>
    filter_upwards [hz n le_rfl] with x hx
    rw [hx, sub_self]
  | succ k hk ih =>
    filter_upwards [ih, hs k hk] with x hx hy
    rw [Nat.cast_add, Nat.cast_one]
    linarith only [hx, hy, he k hk]

theorem fourth_arithmetic {u n t : ℝ} (hK : 0 ≤ K) (hn : 0 < n) (ht : n ≤ t)
    (hu : u ≤ K / n) :
    8 * (K / t ^ 2 * u) + 3 * (K ^ 2 / t ^ 3) ≤ (11 * K ^ 2 / n) / t ^ 2 := by
  have ht' := hn.trans_le ht
  have h1 := mul_le_mul_of_nonneg_left hu (show 0 ≤ K / t ^ 2 by positivity)
  have h2 : K ^ 2 / t ^ 3 ≤ K / t ^ 2 * (K / n) := by
    calc
      _ = K / t ^ 2 * (K / t) := by rw [div_mul_div_comm]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hK hn ht) (by positivity)
  have h3 : (11 * K ^ 2 / n) / t ^ 2 = 11 * (K / t ^ 2 * (K / n)) := by ring
  linarith only [h1, h2, h3]

end MomentProof

open MomentProof

variable [InnerProductSpace ℝ E] [CompleteSpace E] [IsProbabilityMeasure P]

/-- The conditional variance is exactly the sum of the variances at date `n`. -/
theorem DiscountedSteps.partial_second_eq_sum (h : DiscountedSteps P F n D K) (j : ℕ) :
    ∀ᵐ x ∂P, P[fun y => ‖discountedPartial n D j y‖ ^ 2 | F n] x =
      ∑ k ∈ Finset.Ico n j, P[fun y => ‖D k y‖ ^ 2 | F n] x := by
  by_cases hj : j ≤ n
  · simp [discountedPartial_eq_zero hj, Finset.Ico_eq_empty_of_le hj, condExp_const (F.le n)]
  have hj' : n ≤ j := le_of_not_ge hj
  clear hj
  induction j, hj' using Nat.le_induction with
  | base => simp [discountedPartial_eq_zero le_rfl, condExp_const (F.le n)]
  | succ k hk ih =>
    filter_upwards [ih, second_succ h hk] with x hx hy
    rw [hy, hx, Finset.sum_Ico_succ_top hk]

theorem DiscountedSteps.partial_second (h : DiscountedSteps P F n D K) (j : ℕ) :
    ∀ᵐ x ∂P, P[fun y => ‖discountedPartial n D j y‖ ^ 2 | F n] x ≤ K / (n : ℝ) := by
  refine sum_increments (Y := fun i => P[fun y => ‖discountedPartial n D i y‖ ^ 2 | F n])
    h.start h.nonneg ?_ ?_ j
  · intro i hi
    simp [discountedPartial_eq_zero hi, condExp_const (F.le n)]
  · intro k hk
    have hv := tower_bound (P := P) (F := F) (f := fun y => ‖D k y‖ ^ 2) hk (h.variance k hk)
    filter_upwards [second_succ h hk, hv] with x hx hvx
    exact hx.le.trans (add_le_add le_rfl hvx)

theorem DiscountedSteps.partial_fourth (h : DiscountedSteps P F n D K) (j : ℕ) :
    ∀ᵐ x ∂P, P[fun y => ‖discountedPartial n D j y‖ ^ 4 | F n] x ≤
      11 * K ^ 2 / (n : ℝ) ^ 2 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast h.start
  rw [sq (n : ℝ), ← div_div]
  refine sum_increments (Y := fun i => P[fun y => ‖discountedPartial n D i y‖ ^ 4 | F n])
    h.start (by positivity) ?_ ?_ j
  · intro i hi
    simp [discountedPartial_eq_zero hi, condExp_const (F.le n)]
  · intro k hk
    have hkn : (n : ℝ) ≤ k + 1 := by exact_mod_cast hk.trans (Nat.le_succ k)
    filter_upwards [fourth_succ h hk, h.partial_second k] with x hx hv
    rw [add_assoc] at hx
    exact hx.trans (add_le_add le_rfl (fourth_arithmetic h.nonneg hn hkn hv))

/-- The lower estimate is needed only at the doubled date. -/
theorem DiscountedSteps.partial_second_lower (h : DiscountedSteps P F n D K)
    {G : Set Ω} {c : ℝ} (hb : ∀ k ∈ Finset.Ico n (2 * n), ∀ᵐ x ∂P,
      x ∈ G → c / (n : ℝ) ^ 2 ≤ P[fun y => ‖D k y‖ ^ 2 | F n] x) :
    ∀ᵐ x ∂P, x ∈ G →
      c / (n : ℝ) ≤ P[fun y => ‖discountedPartial n D (2 * n) y‖ ^ 2 | F n] x := by
  have ha : ∀ᵐ x ∂P, ∀ k ∈ Finset.Ico n (2 * n),
      x ∈ G → c / (n : ℝ) ^ 2 ≤ P[fun y => ‖D k y‖ ^ 2 | F n] x :=
    ae_all_iff.mpr fun k => ae_all_iff.mpr fun hk => hb k hk
  filter_upwards [ha, h.partial_second_eq_sum (2 * n)] with x hx he hG
  rw [he]
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum (s := Finset.Ico n (2 * n))
    fun k hk => hx k hk hG)
  have hn : (0 : ℝ) < n := by exact_mod_cast h.start
  rw [Finset.sum_const, Nat.card_Ico, show 2 * n - n = n by omega, nsmul_eq_mul]
  field_simp

end CQL.TransverseEscape
