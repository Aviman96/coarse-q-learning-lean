module

public import CQL.TransverseEscape.MomentFinite
public import CQL.TransverseEscape.SeriesFatou
public import CQL.TransverseEscape.SeriesConvergence

/-!
# The discounted transverse martingale and its terminal moments

December 24, Appendix A, physical p. 59, lines 2627–2652.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace CQL.TransverseEscape

variable {Ω E : Type*} [mΩ : MeasurableSpace Ω] [NormedAddCommGroup E]
variable {P : Measure Ω} {F : Filtration ℕ mΩ} {n k j : ℕ} {D : ℕ → Ω → E} {K : ℝ}

open MomentProof

variable [InnerProductSpace ℝ E] [IsProbabilityMeasure P] {M : Ω → E}

section Complete

variable [CompleteSpace E]

/-- At each later date the remaining tail has the corresponding conditional
variance bound. In particular its unconditional L² norm tends to zero. -/
theorem DiscountedSteps.limit_tail (h : DiscountedSteps P F n D K)
    (ht : ∀ᵐ x ∂P, Tendsto (fun j => discountedPartial n D j x) atTop (𝓝 (M x)))
    (hk : n ≤ k) :
    MemLp (M - discountedPartial n D k) 2 P ∧ ∀ᵐ x ∂P,
      P[fun y => ‖M y - discountedPartial n D k y‖ ^ 2 | F k] x ≤ K / (k : ℝ) := by
  have ha : ∀ᵐ x ∂P, Tendsto (fun j => discountedPartial k D j x) atTop
      (𝓝 ((M - discountedPartial n D k) x)) := by
    filter_upwards [ht] with x hx
    refine (hx.sub_const (discountedPartial n D k x)).congr' ?_
    filter_upwards [eventually_ge_atTop k] with j hj
    unfold discountedPartial
    rw [← Finset.sum_Ico_consecutive (fun i => D i x) hk hj, add_sub_cancel_left]
  have h' := h.tail hk
  simpa only [Nat.cast_ofNat, Pi.sub_apply] using
    conditional_power (F.le k) (p := 2) (by decide)
      (fun j => h'.partial_memLp j (↑(2 : ℕ))) ha h'.partial_second

/-- Almost sure convergence of the partial sums implies mean-square convergence
by the explicit L² tail estimate. -/
theorem DiscountedSteps.tendsto_lp (h : DiscountedSteps P F n D K)
    (ht : ∀ᵐ x ∂P, Tendsto (fun j => discountedPartial n D j x) atTop (𝓝 (M x))) :
    Tendsto (fun j => eLpNorm (discountedPartial n D j - M) 2 P) atTop (𝓝 0) := by
  have h0 : Tendsto (fun k : ℕ => K / (k : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hb : Tendsto (fun k : ℕ => ENNReal.ofReal (Real.sqrt (K / (k : ℝ)))) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal h0.sqrt
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
    (.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_ge_atTop n] with k hk
  rw [eLpNorm_sub_comm]
  exact lp_two_bound (F.le k) (h.limit_tail ht hk).1 (h.limit_tail ht hk).2

/-- For any version of the almost sure sum, the conditional moment estimates
hold simultaneously with centering and L² convergence. -/
theorem DiscountedSteps.limit_of_ae (h : DiscountedSteps P F n D K)
    (ht : ∀ᵐ x ∂P, Tendsto (fun j => discountedPartial n D j x) atTop (𝓝 (M x))) :
    DiscountedLimit P F n D K M := by
  have hs : MemLp M 2 P ∧ ∀ᵐ x ∂P, P[fun y => ‖M y‖ ^ 2 | F n] x ≤ K / (n : ℝ) := by
    simpa only [Nat.cast_ofNat] using
      conditional_power (F.le n) (p := 2) (by decide)
        (fun j => h.partial_memLp j (↑(2 : ℕ))) ht h.partial_second
  have hf : MemLp M 4 P ∧ ∀ᵐ x ∂P,
      P[fun y => ‖M y‖ ^ 4 | F n] x ≤ 11 * K ^ 2 / (n : ℝ) ^ 2 := by
    simpa only [Nat.cast_ofNat] using
      conditional_power (F.le n) (p := 4) (by decide)
        (fun j => h.partial_memLp j (↑(4 : ℕ))) ht h.partial_fourth
  have hl := h.tendsto_lp ht
  have he := conditional_limit h.partial_martingale hs.1 hl
  refine ⟨ht, hl, hs.1, hf.1, ?_, hs.2, hf.2, ?_⟩
  · simpa only [discountedPartial_eq_zero le_rfl] using he n
  · intro G c _ hb
    have hm := second_mono hs.1 (show n ≤ 2 * n by omega)
      (h.partial_memLp (2 * n) 2) (he (2 * n))
    filter_upwards [h.partial_second_lower hb, hm] with x hx hy hG using (hx hG).trans hy

end Complete

/-- The ordered series of discounted martingale differences converges almost
surely and in L². Its conditional moments have constants independent of both
the history and the starting date. -/
theorem DiscountedSteps.exists_limit [FiniteDimensional ℝ E] (h : DiscountedSteps P F n D K) :
    ∃ M : Ω → E, DiscountedLimit P F n D K M := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨M, ht⟩ := vector_limit h.partial_martingale
    (b := ENNReal.ofReal (Real.sqrt (K / (n : ℝ)))) ENNReal.ofReal_lt_top
    (fun j => lp_two_bound (F.le n) (h.partial_memLp j 2) (h.partial_second j))
  exact ⟨M, h.limit_of_ae ht⟩

end CQL.TransverseEscape
