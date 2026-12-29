module

public import CQL.Feedback.Box
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith

/-!
# Signs and strict row dominance in §3.4

24 December, lines 811–822. The derivatives here are ambient derivatives,
also at a face of the box. Finite comparisons only use segments contained
in the box.
-/

@[expose] public section
noncomputable section

open Set
namespace CQL.Feedback

variable {S : Type*} [Fintype S] [DecidableEq S]
variable {T : ReducedTree S} {β : Sensitivity} {v w : Valuation S}

/-- A common translation has no effect, even when it leaves the box. -/
theorem translation (T : ReducedTree S) (β : Sensitivity) (v : Valuation S) (c : ℝ) :
    (∀ a i, logit β (fun r => v r + c) a i = logit β v a i) ∧
    assessment T β (fun r => v r + c) = assessment T β v ∧
    fderiv ℝ (assessment T β) v (1 : Valuation S) = 0 ∧
    fderiv ℝ (normalizedDrift T β) v (1 : Valuation S) = -(1 : Valuation S) :=
  ⟨logit_add_const β v c, assessment_add_const T β v c, fderiv_assessment_one T β v,
    fderiv_normalizedDrift_one T β v⟩

theorem rival_nonneg (hc : CovarianceOnBox T β) (hv : v ∈ payoffBox T)
    {s r : S} (hne : s ≠ r) :
    0 ≤ fderiv ℝ (assessment T β) v (Pi.single r 1) s :=
  (displacement T β v s r (hc v hv s r hne)).2.2

/-- The diagonal has exactly enough magnitude to offset the combined rival effects. -/
theorem own_partial (hc : CovarianceOnBox T β) (hv : v ∈ payoffBox T) (s : S) :
    fderiv ℝ (assessment T β) v (Pi.single s 1) s =
      -(∑ r ∈ Finset.univ.erase s, |fderiv ℝ (assessment T β) v (Pi.single r 1) s|) ∧
    fderiv ℝ (assessment T β) v (Pi.single s 1) s ≤ 0 := by
  have he := sum_assessment_partial T β v s
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s)] at he
  have ha : (∑ r ∈ Finset.univ.erase s, |fderiv ℝ (assessment T β) v (Pi.single r 1) s|) =
      ∑ r ∈ Finset.univ.erase s, fderiv ℝ (assessment T β) v (Pi.single r 1) s :=
    Finset.sum_congr rfl fun _ hr =>
      abs_of_nonneg (rival_nonneg hc hv (Finset.ne_of_mem_erase hr).symm)
  have h := eq_neg_of_add_eq_zero_left he
  rw [← ha] at h
  exact ⟨h, h.trans_le (neg_nonpos.mpr (Finset.sum_nonneg fun _ _ => abs_nonneg _))⟩

/-- Both displayed identities, the upper bound, and strict dominance with
margin one. The sums are empty for a one-class tree. -/
theorem rowDominance (hc : CovarianceOnBox T β) (hv : v ∈ payoffBox T) (s : S) :
    let a := fderiv ℝ (normalizedDrift T β) v (Pi.single s 1) s
    let b := ∑ r ∈ Finset.univ.erase s, |fderiv ℝ (assessment T β) v (Pi.single r 1) s|
    a = -1 - b ∧
    a = -1 + (β : ℝ) * ∑ r ∈ Finset.univ.erase s, payoffCrowdingCovariance T β v s r ∧
    a ≤ -1 ∧ |a| = b + 1 ∧ b < |a| := by
  intro a b
  have hd : a = fderiv ℝ (assessment T β) v (Pi.single s 1) s - 1 := by
    simp [a, (hasFDerivAt_normalizedDrift T β v).fderiv,
      (hasFDerivAt_assessment T β v).fderiv]
  have ho : fderiv ℝ (assessment T β) v (Pi.single s 1) s = -b :=
    (own_partial hc hv s).1
  have hb : b = -(β : ℝ) * ∑ r ∈ Finset.univ.erase s, payoffCrowdingCovariance T β v s r := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun r hr =>
      (abs_of_nonneg (rival_nonneg hc hv (Finset.ne_of_mem_erase hr).symm)).trans
        (derivative T β v s r).2
  have hn : a ≤ -1 := by linarith only [hd, (own_partial hc hv s).2]
  refine ⟨by linarith only [hd, ho], ?_, hn, ?_, ?_⟩
  · rw [hd, ho, hb]
    ring
  · rw [abs_of_nonpos (by linarith only [hn] : a ≤ 0)]
    linarith only [hd, ho]
  · linarith only [hd, ho, neg_le_abs a]

/-- Raising any rivals and weakly lowering the focal coordinate improves the
focal assessment. This also covers finite unilateral changes, by holding all
but one coordinate fixed (and reversing the endpoints for an own increase). -/
theorem assessment_comparison (hc : CovarianceOnBox T β)
    (hv : v ∈ payoffBox T) (hw : w ∈ payoffBox T) (s : S)
    (hown : w s ≤ v s) (hrival : ∀ r, s ≠ r → v r ≤ w r) :
    assessment T β v s ≤ assessment T β w s := by
  let L : ℝ → Valuation S := AffineMap.lineMap v w
  let f := fun t => assessment T β (L t) s
  let d := fun t => fderiv ℝ (assessment T β) (L t) (w - v) s
  have hd (t : ℝ) : HasDerivAt f (d t) t := by
    have hg := hasFDerivAt_assessment T β (L t)
    have h := ((hasFDerivAt_apply (𝕜 := ℝ) s _).comp (L t) hg).comp_hasDerivAt t
      (AffineMap.hasDerivAt_lineMap (a := v) (b := w))
    simpa only [f, d, L, hg.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      Function.comp_def] using h
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope f d zero_lt_one
    (continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt).continuousOn (fun t _ => hd t)
  have hK : Convex ℝ (payoffBox T) := convex_Icc _ _
  have hx : L t ∈ payoffBox T := hK.segment_subset hv hw (lineMap_mem_segment ℝ v w (Ioo_subset_Icc_self ht))
  have hn : 0 ≤ d t := by
    dsimp only [d]
    rw [fderiv_assessment_apply_eq_sum_cov]
    apply Finset.sum_nonneg
    intro r _
    rw [← assessment_partial_eq_neg_cov, Pi.sub_apply]
    by_cases h : s = r
    · subst r
      exact mul_nonneg_of_nonpos_of_nonpos (own_partial hc hx s).2 (sub_nonpos.mpr hown)
    · exact mul_nonneg (rival_nonneg hc hx h) (sub_nonneg.mpr (hrival r h))
  rw [he] at hn
  simpa [f, L] using hn

end CQL.Feedback
