module

public import CQL.TransverseEscape.Stopped
public import CQL.TransverseEscape.Truncation
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator

/-!
# Conditional moments and recursion at the stopping time

December 24, Appendix A, lines 2612–2625. Survival through date `k` is
known before the step ending at `k+1`. Its indicator can be pulled out
of each conditional expectation, even on a path that exits at `k+1`.
-/

@[expose] public section
noncomputable section

namespace CQL.TransverseEscape

open Set MeasureTheory Filter

variable {Ω U E : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {H : ℕ → Set Ω} {n k : ℕ} {V : ℕ → Ω → U}

/-- The exact identity holds on every path. The estimate for the actual
error term is given in `Chart.error_step` and `Chart.error_total`. -/
theorem stopped_recursion (χ : ℝ) (Y : E → U) (A : E → U →L[ℝ] U)
    (W : ℕ → Ω → E) (x : Ω) :
    stoppedValue H n Y W (k + 1) x =
      stepMatrix H n χ A W k x (stoppedValue H n Y W k x) +
        gain χ k • stoppedNoise H n V k x + errorStep H n χ Y A W V k x := by
  unfold errorStep
  abel

variable [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} [MeasurableSpace U]
    [FiniteDimensional ℝ U] {C c : ℝ}

/-- The stopped noise inherits the centered moment bounds globally and
the positive variance bound before exit. -/
theorem stopped_moments (hh : ∀ i, MeasurableSet[ℱ i] (H i)) (hnk : n ≤ k)
    (hC : 0 < C) (hv : MomentBounds P (ℱ k) (ℱ (k + 1)) (V k) C)
    (ht : ∀ᵐ x ∂P, ‖V k x‖ ≤ C * truncationLevel k)
    (hl : ∀ᵐ x ∂P, x ∈ H k → c ≤ P[fun y => ‖V k y‖ ^ 2 | ℱ k] x) :
    let Z := stoppedNoise H n V k
    MomentBounds P (ℱ k) (ℱ (k + 1)) Z C ∧
      (∀ᵐ x ∂P, ‖Z x‖ ≤ C * truncationLevel k) ∧
      ∀ᵐ x ∂P, x ∈ alive H n k → c ≤ P[fun y => ‖Z y‖ ^ 2 | ℱ k] x := by
  intro Z
  let S := alive H n k
  have hs : MeasurableSet[ℱ k] S := alive_known hh n k
  have hm : MeasurableSet S := ℱ.le k _ hs
  have he : (fun y => ‖Z y‖ ^ 2) = S.indicator (fun y => ‖V k y‖ ^ 2) := by
    funext y
    change ‖S.indicator (V k) y‖ ^ 2 = _
    by_cases hy : y ∈ S <;> simp [hy]
  have hsq := condExp_indicator hv.moment.norm.integrable_sq hs
  refine ⟨⟨hv.known.indicator (ℱ.mono (Nat.le_succ k) _ hs),
    hv.moment.indicator hm.nullMeasurableSet, ?_, ?_⟩, ?_, ?_⟩
  · refine (condExp_indicator (hv.moment.integrable one_le_two) hs).trans ?_
    filter_upwards [hv.centered] with x hx
    by_cases h : x ∈ S <;> simp [h, hx]
  · rw [he]
    filter_upwards [hsq, hv.upper] with x hx hu
    rw [hx]
    by_cases h : x ∈ S
    · rw [indicator_of_mem h]
      exact hu
    · rw [indicator_of_notMem h]
      exact hC.le
  · filter_upwards [ht] with x hx
    exact (norm_indicator_le_norm_self (V k) x).trans hx
  · rw [he]
    filter_upwards [hsq, hl] with x hx hl' h
    rw [hx, indicator_of_mem h]
    exact hl' (alive_now h hnk)

end CQL.TransverseEscape
