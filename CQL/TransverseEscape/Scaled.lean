module

public import CQL.TransverseEscape.Rates
public import CQL.TransverseEscape.Truncation

/-!
# The discounted martingale differences

December 24, Appendix A, lines 2628–2644.
At date `k` the gain, survival indicator and inverse product through
that step are already known. Apply this bounded operator to the
centered truncated innovation to obtain the jump and variance estimates.
-/

@[expose] public section
noncomputable section

namespace CQL.TransverseEscape

open Set Filter MeasureTheory
open scoped Topology

variable {Ω U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {mΩ : MeasurableSpace Ω}

def scaledInverse (H : ℕ → Set Ω) (n : ℕ) (χ : ℝ) (B : ℕ → Ω → U →L[ℝ] U)
    (k : ℕ) (x : Ω) : U →L[ℝ] U :=
  gain χ k • (alive H n k).indicator (discount n B (k+1)) x

def increment (H : ℕ → Set Ω) (n : ℕ) (χ : ℝ) (B : ℕ → Ω → U →L[ℝ] U)
    (V : ℕ → Ω → U) (k : ℕ) (x : Ω) : U :=
  scaledInverse H n χ B k x (V k x)

variable {ℱ : Filtration ℕ mΩ} {H : ℕ → Set Ω} {n k : ℕ} {χ d K C : ℝ}
    {B : ℕ → Ω → U →L[ℝ] U} {V : ℕ → Ω → U}

theorem increment_eq (x : Ω) :
    increment H n χ B V k x = gain χ k • discount n B (k+1) x (stoppedNoise H n V k x) := by
  by_cases hx : x ∈ alive H n k
  · rw [increment, scaledInverse, indicator_of_mem hx, stoppedNoise, indicator_of_mem hx]
    rfl
  · simp [increment, scaledInverse, stoppedNoise, hx]

theorem Rates.scaled_bound (h : Rates ℱ H n B χ d K) (k : ℕ) (x : Ω) :
    ‖scaledInverse H n χ B k x‖ ≤ 1 / ((k:ℝ)+1) := by
  rw [scaledInverse, norm_smul, Real.norm_of_nonneg (gain_pos h.prior _).le]
  refine le_trans (mul_le_of_le_one_right (gain_pos h.prior _).le ?_) (gain_le h.prior k)
  by_cases hx : x ∈ alive H n k
  · rw [indicator_of_mem hx]
    exact discount_contracts h.contracts _ _
  · rw [indicator_of_notMem hx, norm_zero]
    exact zero_le_one

variable [FiniteDimensional ℝ U]

theorem Rates.scaled_known (h : Rates ℱ H n B χ d K) (k : ℕ) :
    StronglyMeasurable[ℱ k] (scaledInverse H n χ B k) :=
  ((discount_known h.predictable h.invertible k).indicator
    (alive_known h.known n k)).const_smul (gain χ k)

variable [MeasurableSpace U] [BorelSpace U] {P : Measure Ω} [IsProbabilityMeasure P]

theorem Rates.steps (h : Rates ℱ H n B χ d K) (hn : 1 ≤ n) (hC : 0 < C)
    (hv : ∀ i, MomentBounds P (ℱ i) (ℱ (i+1)) (V i) C)
    (ht : ∀ i, ∀ᵐ x ∂P, ‖V i x‖ ≤ C * truncationLevel i) :
    DiscountedSteps P ℱ n (increment H n χ B V) (max C (C^2)) := by
  have hi (i : ℕ) :
      MomentBounds P (ℱ i) (ℱ (i+1)) (increment H n χ B V i)
        ((1 / ((i:ℝ)+1))^2*C) :=
    (hv i).image (ℱ.le i) (ℱ.mono (Nat.le_succ i)) (h.scaled_known i) (h.scaled_bound i)
  refine ⟨hn, le_trans hC.le (le_max_left _ _),
    fun k _ => (hi k).known.stronglyMeasurable, fun k _ => (hi k).moment,
    fun k _ => (hi k).centered, ?_, ?_⟩
  · intro k _
    filter_upwards [ht k] with x hx
    have hu : ‖increment H n χ B V k x‖ ≤ 1 / ((k:ℝ)+1) * (C * truncationLevel k) :=
      ((scaledInverse H n χ B k x).le_opNorm _).trans
        (mul_le_mul (h.scaled_bound k x) hx (norm_nonneg _) (by positivity))
    calc
      _ ≤ (1 / ((k:ℝ)+1) * (C * truncationLevel k))^2 :=
        pow_le_pow_left₀ (norm_nonneg _) hu _
      _ = C^2 / ((k:ℝ)+1) := by
        rw [mul_pow, mul_pow, truncationLevel_sq]
        field_simp
      _ ≤ _ := div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)
  · intro k _
    filter_upwards [(hi k).upper] with x hx
    refine le_trans hx ?_
    rw [div_pow, one_pow, div_mul_eq_mul_div, one_mul]
    exact div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)

end CQL.TransverseEscape
