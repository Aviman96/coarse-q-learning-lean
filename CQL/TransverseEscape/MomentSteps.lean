module

public import CQL.TransverseEscape.MomentData
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Bounded discounted partial sums and conditional orthogonality

December 24, Appendix A, physical p. 59, lines 2627–2652.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace CQL.TransverseEscape

variable {Ω E : Type*} [mΩ : MeasurableSpace Ω] [NormedAddCommGroup E]
variable {P : Measure Ω} {F : Filtration ℕ mΩ} {n k j : ℕ} {D : ℕ → Ω → E} {K : ℝ}

omit mΩ in
theorem discountedPartial_eq_zero (hj : j ≤ n) :
    discountedPartial n D j = 0 := by
  ext x
  simp [discountedPartial, Finset.Ico_eq_empty_of_le hj]

omit mΩ in
theorem discountedPartial_succ (hj : n ≤ j) :
    discountedPartial n D (j + 1) = discountedPartial n D j + D j :=
  funext fun _ => Finset.sum_Ico_succ_top hj _

section NormedSpace

variable [NormedSpace ℝ E]

/-- At each later date the same estimates apply to the remaining increments. -/
theorem DiscountedSteps.tail (h : DiscountedSteps P F n D K) (hj : n ≤ j) :
    DiscountedSteps P F j D K :=
  ⟨h.start.trans hj, h.nonneg, fun i hi => h.adapted i (hj.trans hi),
    fun i hi => h.memLp i (hj.trans hi), fun i hi => h.center i (hj.trans hi),
    fun i hi => h.jump i (hj.trans hi), fun i hi => h.variance i (hj.trans hi)⟩

theorem DiscountedSteps.partial_adapted (h : DiscountedSteps P F n D K) :
    StronglyAdapted F (discountedPartial n D) := by
  intro j
  refine Finset.stronglyMeasurable_fun_sum (f := D) (Finset.Ico n j) ?_
  intro k hk
  obtain ⟨hnk, hkj⟩ := Finset.mem_Ico.mp hk
  exact (h.adapted k hnk).mono (F.mono hkj)

variable [IsProbabilityMeasure P]

theorem DiscountedSteps.step_memLp (h : DiscountedSteps P F n D K) (hk : n ≤ k)
    (p : ℝ≥0∞) : MemLp (D k) p P := by
  refine MemLp.of_bound (h.memLp k hk).aestronglyMeasurable
    (Real.sqrt (K / ((k : ℝ) + 1))) ?_
  filter_upwards [h.jump k hk] with x hx using Real.le_sqrt_of_sq_le hx

/-- Each finite sum is essentially bounded. This does not impose a deterministic
bound on the untruncated innovation or a common bound for all partial sums. -/
theorem DiscountedSteps.partial_memLp (h : DiscountedSteps P F n D K) (j : ℕ)
    (p : ℝ≥0∞) : MemLp (discountedPartial n D j) p P :=
  memLp_finsetSum (f := D) (Finset.Ico n j) fun _ hk =>
    h.step_memLp (Finset.mem_Ico.mp hk).1 p

theorem DiscountedSteps.partial_martingale [CompleteSpace E] (h : DiscountedSteps P F n D K) :
    Martingale (discountedPartial n D) F P := by
  refine martingale_of_condExp_sub_eq_zero_nat h.partial_adapted
    (fun j => (h.partial_memLp j 2).integrable one_le_two) ?_
  intro k
  by_cases hk : n ≤ k
  · rw [discountedPartial_succ hk, add_sub_cancel_left]
    exact h.center k hk
  · have hkn := Nat.lt_of_not_ge hk
    rw [discountedPartial_eq_zero (Nat.succ_le_of_lt hkn), discountedPartial_eq_zero hkn.le,
      sub_self, condExp_zero]

namespace MomentProof

/-- Tower comparison which preserves the original, unnormalized measure. -/
theorem tower_le {f g : Ω → ℝ} (hk : n ≤ k)
    (hg : Integrable g P) (hfg : P[f | F k] ≤ᵐ[P] g) :
    P[f | F n] ≤ᵐ[P] P[g | F n] :=
  (condExp_condExp_of_le (F.mono hk) (F.le k)).symm.le.trans
    (condExp_mono integrable_condExp hg hfg)

theorem tower_bound {f : Ω → ℝ} {a : ℝ} (hk : n ≤ k)
    (hf : ∀ᵐ x ∂P, P[f | F k] x ≤ a) : ∀ᵐ x ∂P, P[f | F n] x ≤ a := by
  have hh := tower_le hk (P := P) (F := F) (f := f) (integrable_const a) hf
  rw [condExp_const (F.le n)] at hh
  exact hh

omit [NormedSpace ℝ E] [IsProbabilityMeasure P] in
theorem square_top {f : Ω → E} (hf : MemLp f ∞ P) :
    MemLp (fun x => ‖f x‖ ^ 2) ∞ P := by
  simp_rw [sq]
  exact hf.norm.fun_mul hf.norm

omit [IsProbabilityMeasure P] in
theorem condExp_mul_const_left (a : ℝ) (f : Ω → ℝ) (m : MeasurableSpace Ω) :
    ∀ᵐ x ∂P, P[fun y => a * f y | m] x = a * P[f | m] x :=
  condExp_smul a f m

end MomentProof

open MomentProof

/-- The extra moment comes from the jump bound and the conditional variance
bound on these same increments. -/
theorem DiscountedSteps.step_fourth (h : DiscountedSteps P F n D K) (hk : n ≤ k) :
    ∀ᵐ x ∂P, P[fun y => ‖D k y‖ ^ 4 | F k] x ≤ K ^ 2 / ((k : ℝ) + 1) ^ 3 := by
  let J := K / ((k : ℝ) + 1)
  have hJ : 0 ≤ J := div_nonneg h.nonneg (by positivity)
  have hb : (fun y => ‖D k y‖ ^ 4) ≤ᵐ[P] fun y => J * ‖D k y‖ ^ 2 := by
    filter_upwards [h.jump k hk] with y hy
    calc
      ‖D k y‖ ^ 4 = ‖D k y‖ ^ 2 * ‖D k y‖ ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hy (sq_nonneg _)
  have hi := (h.step_memLp hk (↑(4 : ℕ))).integrable_norm_pow (by decide)
  have hs := (h.memLp k hk).norm.integrable_sq
  filter_upwards [condExp_mono (m := F k) hi (hs.const_mul J) hb,
    condExp_mul_const_left (P := P) J (fun y => ‖D k y‖ ^ 2) (F k),
    h.variance k hk] with x hx he hv
  refine hx.trans (he.le.trans ((mul_le_mul_of_nonneg_left hv hJ).trans_eq ?_))
  unfold J
  rw [div_mul_div_comm]
  ring

end NormedSpace

namespace MomentProof

variable [InnerProductSpace ℝ E] [CompleteSpace E] [IsProbabilityMeasure P]

/-- Pairing with any square-integrable vector known before the step gives
zero conditional expectation at the initial date. -/
theorem orthogonal (h : DiscountedSteps P F n D K) (hk : n ≤ k)
    {Z : Ω → E} (hZ : StronglyMeasurable[F k] Z) (hi : MemLp Z 2 P) :
    Integrable (fun y => ⟪Z y, D k y⟫) P ∧ P[fun y => ⟪Z y, D k y⟫ | F n] =ᵐ[P] 0 := by
  have hi' : Integrable (fun y => ⟪Z y, D k y⟫) P :=
    (hi.norm.integrable_mul (h.memLp k hk).norm).mono'
      (hi.aestronglyMeasurable.inner (h.memLp k hk).aestronglyMeasurable)
      (.of_forall fun _ => norm_inner_le_norm _ _)
  have hz : P[fun y => ⟪Z y, D k y⟫ | F k] =ᵐ[P] 0 := by
    filter_upwards [condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ)
      hZ hi' ((h.memLp k hk).integrable one_le_two), h.center k hk] with x hx hc
    change P[fun y => ⟪Z y, D k y⟫ | F k] x = ⟪Z x, P[D k | F k] x⟫ at hx
    change P[D k | F k] x = 0 at hc
    rw [hx, hc, inner_zero_right]
    rfl
  refine ⟨hi', (condExp_condExp_of_le (F.mono hk) (F.le k)).symm.trans ?_⟩
  simpa only [condExp_zero] using condExp_congr_ae (m := F n) hz

end MomentProof

end CQL.TransverseEscape
