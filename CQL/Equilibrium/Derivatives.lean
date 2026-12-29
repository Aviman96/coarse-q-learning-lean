module

public import CQL.Core.Dynamics
public import CQL.Math.FiniteCovariance
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Inv

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Valuation derivatives and payoff–crowding covariance

Appendix D, Lemma D.1, equations (D.2)–(D.3) (lines 1801–1851, PDF p. 70),
and the centering identity (B.12) (lines 1141–1155, PDF p. 61).
The ambient valuation space carries the finite product norm.
-/

@[expose] public section

noncomputable section

namespace CQL

private theorem hasFDerivAt_ratio {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {f' g' : E →L[ℝ] ℝ} {x : E}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) (hx : g x ≠ 0) :
    HasFDerivAt (fun y => f y / g y) ((g x)⁻¹ • (f' - (f x / g x) • g')) x := by
  simp only [div_eq_mul_inv]
  apply (hf.mul ((hasDerivAt_inv hx).comp_hasFDerivAt x hg)).congr_fderiv
  ext z
  simp only [add_apply, smul_apply,
    sub_apply, smul_eq_mul, Function.comp_apply]
  field_simp
  ring

section Logit

variable {S : Type*} [Fintype S] [DecidableEq S] (β : Sensitivity) (v : Valuation S)

/-- The derivative of the choice probability of class `s` on a fixed menu. -/
def logitDerivative (ω : Finset S) (s : S) : Valuation S →L[ℝ] ℝ :=
  ((β : ℝ) * logit β v ω s) • ((ContinuousLinearMap.proj s : Valuation S →L[ℝ] ℝ) -
    ∑ r : S, logit β v ω r • (ContinuousLinearMap.proj r : Valuation S →L[ℝ] ℝ))

theorem logitDerivative_apply (ω : Finset S) (s : S) (z : Valuation S) :
    logitDerivative β v ω s z = β * logit β v ω s * (z s - ∑ r, logit β v ω r * z r) := by
  simp [logitDerivative, sum_apply]

omit [DecidableEq S] in
private theorem hasFDerivAt_logitScore (s : S) :
    HasFDerivAt (fun u : Valuation S => Real.exp (β * u s))
      ((Real.exp (β * v s) * β) • (ContinuousLinearMap.proj s : Valuation S →L[ℝ] ℝ)) v := by
  simpa only [smul_smul] using ((hasFDerivAt_apply (𝕜 := ℝ) s v).const_mul (β : ℝ)).exp

/-- The softmax Fréchet derivative, including unavailable classes and sensitivity zero. -/
theorem hasFDerivAt_logit (ω : Finset S) (s : S) :
    HasFDerivAt (fun u => logit β u ω s) (logitDerivative β v ω s) v := by
  by_cases hs : s ∈ ω
  · have hD := (denom_pos β v ⟨s, hs⟩).ne'
    have hdenom : HasFDerivAt (fun u => logitDenom β u ω)
        (∑ r ∈ ω, (Real.exp (β * v r) * β) • (ContinuousLinearMap.proj r : Valuation S →L[ℝ] ℝ)) v :=
      HasFDerivAt.fun_sum fun r _ => hasFDerivAt_logitScore β v r
    simp only [logit_of_mem _ _ hs]
    apply (hasFDerivAt_ratio (hasFDerivAt_logitScore β v s) hdenom hD).congr_fderiv
    ext z
    have hsum : ∑ r ∈ ω, Real.exp (β * v r) * β * z r =
        ((β : ℝ) * logitDenom β v ω) * ∑ r, logit β v ω r * z r := by
      have hrestrict : ∑ r ∈ ω, logit β v ω r * z r = ∑ r, logit β v ω r * z r :=
        Finset.sum_subset (Finset.subset_univ _) fun r _ hr => by simp [hr]
      rw [← hrestrict, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r hr
      rw [logit_of_mem β v hr]
      field_simp
    simp only [smul_apply, sub_apply, sum_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, logitDerivative_apply, hsum,
      logit_of_mem β v hs]
    field_simp
  · simpa [logitDerivative, hs] using (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) v)

/-- The probability vector on a menu has these coordinate Fréchet derivatives. -/
theorem hasFDerivAt_logit_vector (ω : Finset S) :
    HasFDerivAt (fun u i => logit β u ω i)
      (ContinuousLinearMap.pi fun i => logitDerivative β v ω i) v :=
  hasFDerivAt_pi.mpr (hasFDerivAt_logit β v ω)

/-- Output `s`, input `r` in the menu-wise logit Jacobian. -/
theorem logit_partial (ω : Finset S) (s r : S) :
    fderiv ℝ (fun u => logit β u ω s) v (Pi.single r 1) =
      β * logit β v ω s * ((if s = r then 1 else 0) - logit β v ω r) := by
  rw [(hasFDerivAt_logit β v ω s).fderiv, logitDerivative_apply]
  simp [Pi.single_apply, mul_ite]

end Logit

variable {S : Type*} [Fintype S] [DecidableEq S]
    (T : ReducedTree S) (β : Sensitivity) (v : Valuation S) (s : S)

theorem hasFDerivAt_propensity_coord :
    HasFDerivAt (fun u => propensity T β u s)
      (∑ ω ∈ menusFor T.support s, T.parameters.mass ω • logitDerivative β v ω.val s) v :=
  HasFDerivAt.fun_sum fun ω _ => (hasFDerivAt_logit β v ω.val s).const_mul _

theorem hasFDerivAt_rewardMass_coord :
    HasFDerivAt (fun u => rewardMass T β u s)
      (∑ ω ∈ menusFor T.support s,
        payoff0 T ω.val s • (T.parameters.mass ω • logitDerivative β v ω.val s)) v :=
  HasFDerivAt.fun_sum fun ω _ => ((hasFDerivAt_logit β v ω.val s).const_mul _).mul_const _

/-- The derivative of the conditional assessment. Each menu's change in choice probability
is weighted by its payoff relative to the focal class's current assessment. -/
def assessmentDerivative : Valuation S →L[ℝ] Valuation S :=
  ContinuousLinearMap.pi fun i => ∑ ω ∈ menusFor T.support i,
    (T.parameters.mass ω / propensity T β v i * (payoff0 T ω.val i - assessment T β v i)) •
      logitDerivative β v ω.val i

theorem assessmentDerivative_apply_logit (z : Valuation S) :
    assessmentDerivative T β v z s = ∑ ω ∈ menusFor T.support s,
      T.parameters.mass ω / propensity T β v s * (payoff0 T ω.val s - assessment T β v s) *
        logitDerivative β v ω.val s z := by
  simp [assessmentDerivative, sum_apply]

/-- Ambient Fréchet differentiability at every valuation, using the positive selection
probability of each class in the quotient rule. -/
theorem hasFDerivAt_assessment :
    HasFDerivAt (assessment T β) (assessmentDerivative T β v) v := by
  apply hasFDerivAt_pi.mpr
  intro i
  apply (hasFDerivAt_ratio (hasFDerivAt_rewardMass_coord T β v i)
    (hasFDerivAt_propensity_coord T β v i) (propensity_pos T β v i).ne').congr_fderiv
  ext z
  simp only [sum_apply, smul_apply, sub_apply, smul_eq_mul, assessment]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ω _
  ring

/-- Lemma D.1, common shifts of the ambient valuation vector. -/
theorem fderiv_assessment_one :
    fderiv ℝ (assessment T β) v (1 : Valuation S) = 0 := by
  rw [(hasFDerivAt_assessment T β v).fderiv]
  funext i
  rw [assessmentDerivative_apply_logit]
  apply Finset.sum_eq_zero
  intro ω _
  simp [logitDerivative_apply, sum_logit_univ β v (T.support.menu_ne ω.val ω.property)]

theorem hasFDerivAt_normalizedDrift :
    HasFDerivAt (normalizedDrift T β)
      (assessmentDerivative T β v - ContinuousLinearMap.id ℝ (Valuation S)) v :=
  (hasFDerivAt_assessment T β v).sub (hasFDerivAt_id v)

/-- Lemma D.1, the common-shift direction in the normalized drift. -/
theorem fderiv_normalizedDrift_one :
    fderiv ℝ (normalizedDrift T β) v (1 : Valuation S) = -(1 : Valuation S) := by
  rw [(hasFDerivAt_normalizedDrift T β v).fderiv, sub_apply,
    ← (hasFDerivAt_assessment T β v).fderiv, fderiv_assessment_one]
  simp

theorem conditionalExpectation_eq_sum_menusFor (f : Menu T.support → ℝ) :
    finiteExpectation (conditionalWeight T β v s) f =
      ∑ ω ∈ menusFor T.support s, conditionalWeight T β v s ω * f ω := by
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro ω _ hω
  rw [conditionalWeight_of_notMem T β v s (mt mem_menusFor.mpr hω), zero_mul]

theorem conditionalExpectation_payoff :
    finiteExpectation (conditionalWeight T β v s) (fun ω => payoff0 T ω.val s) =
      assessment T β v s := by
  rw [conditionalExpectation_eq_sum_menusFor, assessment_eq_weightedSum]

/-- Exact payoff centering under the focal class's conditional menu distribution. -/
theorem sum_conditionalWeight_payoff_sub_assessment :
    ∑ ω ∈ menusFor T.support s, conditionalWeight T β v s ω *
      (payoff0 T ω.val s - assessment T β v s) = 0 := by
  have h := finiteExpectation_centered (conditionalWeight T β v s)
    (fun ω => payoff0 T ω.val s) (sum_conditionalWeight_univ T β v s)
  rwa [conditionalExpectation_payoff, conditionalExpectation_eq_sum_menusFor] at h

/-- All input and output classes, including the diagonal: the indicator term in the
derivative of each logit cancels under the centered payoff average (B.12). -/
theorem assessment_partial_eq_centered (r : S) :
    fderiv ℝ (assessment T β) v (Pi.single r 1) s =
      -(β : ℝ) * ∑ ω ∈ menusFor T.support s, conditionalWeight T β v s ω *
        logit β v ω.val r * (payoff0 T ω.val s - assessment T β v s) := by
  rw [(hasFDerivAt_assessment T β v).fderiv, assessmentDerivative_apply_logit]
  calc
    _ = (β : ℝ) * ((∑ ω ∈ menusFor T.support s, conditionalWeight T β v s ω *
            (payoff0 T ω.val s - assessment T β v s)) * (if s = r then 1 else 0) -
          ∑ ω ∈ menusFor T.support s, conditionalWeight T β v s ω * logit β v ω.val r *
            (payoff0 T ω.val s - assessment T β v s)) := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ω _
      rw [← (hasFDerivAt_logit β v ω.val s).fderiv, logit_partial, conditionalWeight]
      ring
    _ = _ := by rw [sum_conditionalWeight_payoff_sub_assessment]; ring

/-- Equation (D.2), with no need to exclude the class's own coordinate. -/
theorem assessment_partial_eq_sum (r : S) :
    fderiv ℝ (assessment T β) v (Pi.single r 1) s =
      (β : ℝ) / propensity T β v s * ∑ ω ∈ menusFor T.support s,
        T.parameters.mass ω * logit β v ω.val s * logit β v ω.val r *
          (assessment T β v s - payoff0 T ω.val s) := by
  rw [assessment_partial_eq_centered, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ω _
  unfold conditionalWeight
  ring

/-- Equation (D.3) and main equation (9), with the manuscript's negative sign. -/
theorem assessment_partial_eq_neg_cov (r : S) :
    fderiv ℝ (assessment T β) v (Pi.single r 1) s =
      -(β : ℝ) * finiteCovariance (conditionalWeight T β v s)
        (fun ω => payoff0 T ω.val s) (fun ω => logit β v ω.val r) := by
  rw [assessment_partial_eq_centered, finiteCovariance_eq_centered,
    conditionalExpectation_payoff, conditionalExpectation_eq_sum_menusFor]
  congr 1
  apply Finset.sum_congr rfl
  intro ω _
  ring

/-- The subtracted number is constant across menus. Taking it to be a winner indicator
recovers the second line of (B.12). -/
theorem assessment_partial_eq_centered_sub (r : S) (c : ℝ) :
    fderiv ℝ (assessment T β) v (Pi.single r 1) s =
      -(β : ℝ) * ∑ ω ∈ menusFor T.support s, conditionalWeight T β v s ω *
        (logit β v ω.val r - c) * (payoff0 T ω.val s - assessment T β v s) := by
  rw [assessment_partial_eq_centered]
  congr 1
  calc
    _ = (∑ ω ∈ menusFor T.support s, conditionalWeight T β v s ω * logit β v ω.val r *
          (payoff0 T ω.val s - assessment T β v s)) -
        (∑ ω ∈ menusFor T.support s, conditionalWeight T β v s ω *
          (payoff0 T ω.val s - assessment T β v s)) * c := by
      rw [sum_conditionalWeight_payoff_sub_assessment, zero_mul, sub_zero]
    _ = _ := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun ω _ => by ring

private theorem apply_eq_sum_single (L : Valuation S →L[ℝ] Valuation S) (z : Valuation S) (i : S) :
    L z i = ∑ r, L (Pi.single r 1) i * z r := by
  have hz : (∑ r, z r • (Pi.single r 1 : Valuation S)) = z := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply, mul_ite]
  calc
    L z i = L (∑ r, z r • (Pi.single r 1 : Valuation S)) i := congrArg (fun y => L y i) hz.symm
    _ = _ := by simp [map_sum, Finset.sum_apply, mul_comm]

/-- Every ambient direction is acted on by the matrix of the conditional covariances. -/
theorem fderiv_assessment_apply_eq_sum_cov (z : Valuation S) :
    fderiv ℝ (assessment T β) v z s =
      ∑ r, (-(β : ℝ) * finiteCovariance (conditionalWeight T β v s)
        (fun ω => payoff0 T ω.val s) (fun ω => logit β v ω.val r)) * z r := by
  rw [apply_eq_sum_single]
  simp only [assessment_partial_eq_neg_cov]

/-- Coordinate row-sum version of the first common-shift identity. -/
theorem sum_assessment_partial :
    ∑ r : S, fderiv ℝ (assessment T β) v (Pi.single r 1) s = 0 := by
  simpa [fderiv_assessment_one] using
    (apply_eq_sum_single (fderiv ℝ (assessment T β) v) 1 s).symm

/-- Coordinate row-sum version of the second common-shift identity. -/
theorem sum_normalizedDrift_partial :
    ∑ r : S, fderiv ℝ (normalizedDrift T β) v (Pi.single r 1) s = -1 := by
  simpa [fderiv_normalizedDrift_one] using
    (apply_eq_sum_single (fderiv ℝ (normalizedDrift T β) v) 1 s).symm

/-- This bound uses only the payoff range of the focal class and holds at every valuation. -/
theorem sum_abs_assessment_partial_le :
    ∑ r : S, |fderiv ℝ (assessment T β) v (Pi.single r 1) s| ≤
      (β : ℝ) * (payoffMax T s - payoffMin T s) := by
  let w := conditionalWeight T β v s
  let d := fun ω : Menu T.support => payoff0 T ω.val s - assessment T β v s
  have hw (ω : Menu T.support) (hω : ω ∈ menusFor T.support s) : 0 ≤ w ω :=
    ((conditionalWeight_pos_iff T β v s ω).2 (mem_menusFor.mp hω)).le
  have hd (ω : Menu T.support) (hω : ω ∈ menusFor T.support s) :
      |d ω| ≤ payoffMax T s - payoffMin T s := by
    have hg := assessment_mem_payoffBox T β v
    exact abs_le.mpr ⟨by dsimp [d]; linarith [payoffMin_le T s hω, hg.2 s],
      sub_le_sub (le_payoffMax T s hω) (hg.1 s)⟩
  calc
    _ ≤ ∑ r, (β : ℝ) * ∑ ω ∈ menusFor T.support s, w ω * logit β v ω.val r * |d ω| := by
      apply Finset.sum_le_sum
      intro r _
      rw [assessment_partial_eq_centered, abs_mul, abs_neg, abs_of_nonneg β.coe_nonneg]
      apply mul_le_mul_of_nonneg_left _ β.coe_nonneg
      refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
      apply Finset.sum_congr rfl
      intro ω hω
      rw [abs_mul, abs_of_nonneg (mul_nonneg (hw ω hω) (logit_nonneg β v ω.val r))]
    _ = (β : ℝ) * ∑ ω ∈ menusFor T.support s, w ω * |d ω| := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro ω _
      rw [← Finset.sum_mul, ← Finset.mul_sum,
        sum_logit_univ β v (T.support.menu_ne ω.val ω.property), mul_one]
    _ ≤ (β : ℝ) * (payoffMax T s - payoffMin T s) := by
      apply mul_le_mul_of_nonneg_left _ β.coe_nonneg
      calc
        _ ≤ ∑ ω ∈ menusFor T.support s, w ω * (payoffMax T s - payoffMin T s) :=
          Finset.sum_le_sum fun ω hω => mul_le_mul_of_nonneg_left (hd ω hω) (hw ω hω)
        _ = _ := by rw [← Finset.sum_mul, show ∑ ω ∈ menusFor T.support s, w ω = 1 from
          sum_conditionalWeight T β v s, one_mul]

/-- At fixed sensitivity, each class has a uniform positive propensity on any compact set. -/
theorem exists_pos_le_propensity_on_isCompact {K : Set (Valuation S)} (hK : IsCompact K) :
    ∃ c : ℝ, 0 < c ∧ ∀ u ∈ K, c ≤ propensity T β u s := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, zero_lt_one, by simp⟩
  have hc : Continuous (fun u => propensity T β u s) :=
    continuous_iff_continuousAt.mpr fun u => (hasFDerivAt_propensity_coord T β u s).continuousAt
  obtain ⟨u, _, hu⟩ := hK.exists_isMinOn hne hc.continuousOn
  exact ⟨propensity T β u s, propensity_pos T β u s, fun y hy => hu hy⟩

theorem assessment_partial_of_never_cooccur (r : S)
    (h : ∀ ω ∈ menusFor T.support s, r ∉ ω.val) :
    fderiv ℝ (assessment T β) v (Pi.single r 1) s = 0 := by
  rw [assessment_partial_eq_centered, Finset.sum_eq_zero, mul_zero]
  intro ω hω
  simp [h ω hω]

theorem assessment_partial_of_payoffMin_eq_max (r : S) (h : payoffMin T s = payoffMax T s) :
    fderiv ℝ (assessment T β) v (Pi.single r 1) s = 0 := by
  rw [assessment_partial_eq_centered, Finset.sum_eq_zero, mul_zero]
  intro ω hω
  have hp := le_antisymm ((le_payoffMax T s hω).trans_eq h.symm) (payoffMin_le T s hω)
  rw [assessment_eq_of_payoffMin_eq_max T β v s h, hp, sub_self, mul_zero]

theorem fderiv_assessment_zeroSensitivity : fderiv ℝ (assessment T 0) v = 0 := by
  ext z i
  simp [fderiv_assessment_apply_eq_sum_cov]

theorem fderiv_normalizedDrift_zeroSensitivity :
    fderiv ℝ (normalizedDrift T 0) v = -ContinuousLinearMap.id ℝ (Valuation S) := by
  rw [(hasFDerivAt_normalizedDrift T 0 v).fderiv, ← (hasFDerivAt_assessment T 0 v).fderiv,
    fderiv_assessment_zeroSensitivity, zero_sub]

end CQL
