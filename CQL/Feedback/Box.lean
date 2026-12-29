module

public import CQL.Dynamics.CorrectiveAssessment

/-!
# The payoff box and the covariance hypothesis

24 December, Appendix D, lines 4112–4155 and 4488–4511, and §3.4, lines
767–809. The sign of the covariance itself extends to the closed payoff
box. The implication holds even when β = 0 and some or all axes are fixed.
-/

@[expose] public section
noncomputable section

open Set
namespace CQL.Feedback

variable {S : Type*} [Fintype S] [DecidableEq S]
variable (T : ReducedTree S) (β : Sensitivity) (v : Valuation S) (s r : S)

/-- The positive support, the focal support, and the two attained payoff endpoints. -/
theorem supportAndBox :
    (∀ a, 0 < mass0 T a ↔ a ∈ T.support.menus) ∧
    (∀ ω : Menu T.support, ω ∈ menusFor T.support s ↔ s ∈ ω.val) ∧
    (∃ ω ∈ menusFor T.support s, payoffMin T s = payoff0 T ω.val s) ∧
    (∃ ω ∈ menusFor T.support s, payoffMax T s = payoff0 T ω.val s) ∧
    (∀ ω ∈ menusFor T.support s, payoff0 T ω.val s ∈ Icc (payoffMin T s) (payoffMax T s)) ∧
    (v ∈ payoffBox T ↔ ∀ i, v i ∈ Icc (payoffMin T i) (payoffMax T i)) := by
  refine ⟨mass0_pos_iff T, fun _ => mem_menusFor, ?_, ?_,
    fun _ h => ⟨payoffMin_le T s h, le_payoffMax T s h⟩, ?_⟩
  · exact Finset.exists_mem_eq_inf' (menusFor_nonempty T.support s) (fun ω => payoff0 T ω.val s)
  · exact Finset.exists_mem_eq_sup' (menusFor_nonempty T.support s) (fun ω => payoff0 T ω.val s)
  · exact ⟨fun h i => ⟨h.1 i, h.2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩

/-- Focal selection, the conditional menu law and the two formulas for the assessment. -/
theorem conditionalAssessment :
    (menusFor T.support s).Nonempty ∧
    propensity T β v s = ∑ ω ∈ menusFor T.support s,
      T.parameters.mass ω * logit β v ω.val s ∧
    0 < propensity T β v s ∧
    (∀ ω : Menu T.support, conditionalWeight T β v s ω =
      T.parameters.mass ω * logit β v ω.val s / propensity T β v s) ∧
    (∀ ω : Menu T.support, 0 < conditionalWeight T β v s ω ↔ s ∈ ω.val) ∧
    (∑ ω ∈ menusFor T.support s, conditionalWeight T β v s ω) = 1 ∧
    assessment T β v s = (∑ ω ∈ menusFor T.support s,
      T.parameters.mass ω * logit β v ω.val s * payoff0 T ω.val s) / propensity T β v s ∧
    assessment T β v s = ∑ ω ∈ menusFor T.support s,
      conditionalWeight T β v s ω * payoff0 T ω.val s :=
  ⟨menusFor_nonempty T.support s, rfl, propensity_pos T β v s, fun _ => rfl,
    conditionalWeight_pos_iff T β v s, sum_conditionalWeight T β v s, rfl,
    assessment_eq_weightedSum T β v s⟩

/-- Equation (D.1) on the positive simplex, including positivity of the adjustment factor. -/
theorem fields {x : Valuation S} (hx : x ∈ positiveSimplex S) :
    (v, x) ∈ jointStateDomain S ∧
    normalizedDrift T β v = assessment T β v - v ∧
    0 < propensity T β v s / x s ∧
    (jointDrift T β (v, x)).1 s = propensity T β v s / x s * normalizedDrift T β v s ∧
    (jointDrift T β (v, x)).2 s = propensity T β v s - x s :=
  ⟨⟨mem_univ _, hx⟩, rfl, div_pos (propensity_pos T β v s) (hx.1 s), rfl, rfl⟩

/-- Proportional displacement where the focal class is available. If the
rival is absent the right side is zero. -/
theorem proportionalDisplacement {ω : Finset S} (hs : s ∈ ω) (hne : s ≠ r) :
    fderiv ℝ (fun u => logit β u ω s) v (Pi.single r 1) / logit β v ω s =
      -(β : ℝ) * logit β v ω r := by
  rw [logit_partial, ite_eq_right hne, zero_sub, div_eq_iff ((logit_pos_iff β v ω s).2 hs).ne']
  ring

/-- Both equalities of (9), in the order of the factors in the main text. -/
theorem derivative :
    fderiv ℝ (assessment T β) v (Pi.single r 1) s =
      -(β : ℝ) * ∑ ω ∈ menusFor T.support s,
        conditionalWeight T β v s ω * (payoff0 T ω.val s - assessment T β v s) *
          logit β v ω.val r ∧
    fderiv ℝ (assessment T β) v (Pi.single r 1) s =
      -(β : ℝ) * payoffCrowdingCovariance T β v s r := by
  refine ⟨?_, assessment_partial_eq_neg_cov T β v s r⟩
  rw [assessment_partial_eq_centered]
  exact congrArg (-(β : ℝ) * ·) (Finset.sum_congr rfl fun _ _ => mul_right_comm ..)

/-- The comparison of displaced payoffs only concerns co-occurring pairs. The
derivative is weakly positive under the covariance condition in either case. -/
theorem displacement (hc : payoffCrowdingCovariance T β v s r ≤ 0) :
    ((pairMenus T s r).Nonempty → displacedMean T β v s r ≤ assessment T β v s) ∧
    (¬ (pairMenus T s r).Nonempty → payoffCrowdingCovariance T β v s r = 0) ∧
    0 ≤ fderiv ℝ (assessment T β) v (Pi.single r 1) s := by
  refine ⟨fun h => (payoffCrowdingCovariance_nonpos_iff T β v s r h).mp hc,
    payoffCrowdingCovariance_of_not_cooccurring T β v s r, ?_⟩
  rw [(derivative T β v s r).2]
  exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr β.coe_nonneg) hc

/-- Use finite sums of continuous weights, without decoding the sign from a derivative. -/
theorem continuous_covariance :
    Continuous (fun u => payoffCrowdingCovariance T β u s r) := by
  have hp : Continuous (fun u => propensity T β u s) :=
    continuous_iff_continuousAt.mpr fun u => (hasFDerivAt_propensity_coord T β u s).continuousAt
  have hl (ω : Menu T.support) (i : S) : Continuous (fun u => logit β u ω.val i) :=
    continuous_iff_continuousAt.mpr fun u => (hasFDerivAt_logit β u ω.val i).continuousAt
  have hw (ω : Menu T.support) : Continuous (fun u => conditionalWeight T β u s ω) :=
    (continuous_const.mul (hl ω s)).div hp (fun u => (propensity_pos T β u s).ne')
  unfold payoffCrowdingCovariance finiteCovariance finiteExpectation
  exact (continuous_finsetSum _ fun ω _ => (hw ω).mul (continuous_const.mul (hl ω r))).sub
    ((continuous_finsetSum _ fun ω _ => (hw ω).mul continuous_const).mul
      (continuous_finsetSum _ fun ω _ => (hw ω).mul (hl ω r)))

/-- Approach every endpoint from a conditional assessment. The open segment
is taken in the affine span, so this also works when the whole box is one point. -/
theorem closure_relativeInterior :
    closure (intrinsicInterior ℝ (payoffBox T)) = payoffBox T := by
  refine Subset.antisymm (closure_minimal intrinsicInterior_subset isClosed_Icc) ?_
  intro u hu
  have hK : Convex ℝ (payoffBox T) := convex_Icc _ _
  have hx := assessment_mem_intrinsicInterior T 0 u
  exact closure_mono
    (hK.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior hx
      (subset_intrinsicClosure hu)) (segment_subset_closure_openSegment (right_mem_segment ..))

/-- The hypothesis immediately before Theorem 4 and its closed-box form (10)
are equivalent, including at zero sensitivity. -/
theorem covarianceOnBox_iff :
    CovarianceOnBox T β ↔ ∀ u ∈ intrinsicInterior ℝ (payoffBox T),
      ∀ i j : S, i ≠ j → payoffCrowdingCovariance T β u i j ≤ 0 := by
  refine ⟨fun h u hu => h u (intrinsicInterior_subset hu), ?_⟩
  intro h u hu i j hij
  rw [← closure_relativeInterior T] at hu
  exact closure_minimal (fun w hw => h w hw i j hij)
    (isClosed_le (continuous_covariance T β i j) continuous_const) hu

end CQL.Feedback
