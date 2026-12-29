module

public import CQL.Equilibrium.PrimitiveCovariance
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Damping the assessment on the payoff box

Appendix D, Theorem D.2, lines 1853–1892 (physical PDF p. 70).
The global row bound of D.1 controls the diagonal. On the payoff box the
signed covariance condition makes all off-diagonal partials nonnegative.
The shifted derivative is therefore nonnegative with a known row sum.
-/

@[expose] public section

noncomputable section

open Set

namespace CQL

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- The off-diagonal covariance hypothesis is required only on the closed payoff box. -/
def CovarianceOnBox (T : ReducedTree S) (β : Sensitivity) : Prop :=
  ∀ v ∈ payoffBox T, ∀ s r : S, s ≠ r → payoffCrowdingCovariance T β v s r ≤ 0

/-- One finite bound on every absolute derivative row sum, including zero payoff ranges. -/
def assessmentDamping (T : ReducedTree S) (β : Sensitivity) : ℝ :=
  ∑ s, (β : ℝ) * (payoffMax T s - payoffMin T s)

theorem assessmentDamping_nonneg (T : ReducedTree S) (β : Sensitivity) :
    0 ≤ assessmentDamping T β := Finset.sum_nonneg fun s _ =>
  mul_nonneg β.coe_nonneg (sub_nonneg.mpr (payoffMin_le_max T s))

/-- Shifting the assessment by this multiple of the identity yields a positive derivative
on the payoff box. Dividing by one plus the shift gives the damped self-map. -/
def shiftedAssessment (T : ReducedTree S) (β : Sensitivity) (v : Valuation S) : Valuation S :=
  assessmentDamping T β • v + assessment T β v

private theorem opNorm_le_of_rowBound (L : Valuation S →L[ℝ] Valuation S) {k : ℝ} (hk : 0 ≤ k)
    (hrow : ∀ i, (∑ j, |L (Pi.single j 1) i|) ≤ k) : ‖L‖ ≤ k := by
  apply L.opNorm_le_bound hk
  intro v
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hk (norm_nonneg _))).mpr
  intro i
  have he : (∑ j, v j • (Pi.single j 1 : Valuation S)) = v := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply, mul_ite]
  have hs : L v i = ∑ j, v j * L (Pi.single j 1) i := by
    calc
      _ = L (∑ j, v j • Pi.single j 1) i := congrArg (fun z => L z i) he.symm
      _ = _ := by simp [map_sum,Finset.sum_apply]
  rw [Real.norm_eq_abs,hs]
  calc
    _ ≤ ∑ j, |v j * L (Pi.single j 1) i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |L (Pi.single j 1) i| * ‖v‖ := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul,mul_comm]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v j) (abs_nonneg _)
    _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (hrow i) (norm_nonneg _)

private theorem rowBound (T : ReducedTree S) (β : Sensitivity) (v : Valuation S) (i : S) :
    (∑ j : S, |fderiv ℝ (assessment T β) v (Pi.single j 1) i|) ≤ assessmentDamping T β :=
  (sum_abs_assessment_partial_le T β v i).trans (Finset.single_le_sum
    (fun s _ => mul_nonneg β.coe_nonneg (sub_nonneg.mpr (payoffMin_le_max T s))) (Finset.mem_univ i))

theorem assessment_norm_sub_le (T : ReducedTree S) (β : Sensitivity) (u v : Valuation S) :
    ‖assessment T β u - assessment T β v‖ ≤ assessmentDamping T β * ‖u-v‖ := by
  apply (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z _ => (hasFDerivAt_assessment T β z).differentiableAt.hasFDerivAt.hasFDerivWithinAt)
    (fun z _ => opNorm_le_of_rowBound _ (assessmentDamping_nonneg T β) (rowBound T β z))
    (mem_univ v) (mem_univ u)

theorem CovarianceOnBox.shifted_norm_sub_le {T : ReducedTree S} {β : Sensitivity}
    (hcov : CovarianceOnBox T β) {u v : Valuation S} (hu : u ∈ payoffBox T) (hv : v ∈ payoffBox T) :
    ‖shiftedAssessment T β u - shiftedAssessment T β v‖ ≤ assessmentDamping T β * ‖u-v‖ := by
  let k := assessmentDamping T β
  let L (z : Valuation S) := k • ContinuousLinearMap.id ℝ (Valuation S) + fderiv ℝ (assessment T β) z
  have hd (z : Valuation S) : HasFDerivAt (shiftedAssessment T β) (L z) z :=
    ((hasFDerivAt_id z).const_smul k).add (hasFDerivAt_assessment T β z).differentiableAt.hasFDerivAt
  apply (convex_Icc (𝕜 := ℝ) _ _).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z _ => (hd z).hasFDerivWithinAt) _ hv hu
  intro z hz
  apply opNorm_le_of_rowBound _ (assessmentDamping_nonneg T β)
  intro i
  have hpos (j : S) : 0 ≤ L z (Pi.single j 1) i := by
    change 0 ≤ k * (Pi.single j 1 : Valuation S) i + fderiv ℝ (assessment T β) z (Pi.single j 1) i
    by_cases h : i = j
    · subst j
      rw [Pi.single_eq_same,mul_one]
      have hi := (Finset.single_le_sum (f := fun r : S => |fderiv ℝ (assessment T β) z (Pi.single r 1) i|)
        (fun r _ => abs_nonneg _) (Finset.mem_univ i)).trans (rowBound T β z i)
      change |fderiv ℝ (assessment T β) z (Pi.single i 1) i| ≤ k at hi
      linarith [neg_abs_le (fderiv ℝ (assessment T β) z (Pi.single i 1) i)]
    · rw [Pi.single_eq_of_ne h,mul_zero,zero_add,assessment_partial_eq_neg_cov]
      exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr β.coe_nonneg) (hcov z hz i j h)
  simp_rw [abs_of_nonneg (hpos _)]
  change ∑ j, (k * (Pi.single j 1 : Valuation S) i + fderiv ℝ (assessment T β) z (Pi.single j 1) i) ≤ k
  rw [Finset.sum_add_distrib,sum_assessment_partial,add_zero,← Finset.mul_sum]
  simp [Pi.single_apply]

theorem shiftedAssessment_global_norm_sub_le (T : ReducedTree S) (β : Sensitivity) (u v : Valuation S) :
    ‖shiftedAssessment T β u-shiftedAssessment T β v‖ ≤
      (2*assessmentDamping T β)*‖u-v‖ := by
  let k := assessmentDamping T β
  have h : shiftedAssessment T β u - shiftedAssessment T β v =
      k • (u-v) + (assessment T β u-assessment T β v) := by
    change k • u + _ - (k • v + _) = _
    rw [smul_sub]
    abel
  rw [h]
  calc
    _ ≤ ‖k • (u-v)‖ + ‖assessment T β u-assessment T β v‖ := norm_add_le _ _
    _ ≤ k * ‖u-v‖ + k * ‖u-v‖ := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (assessmentDamping_nonneg T β)]
      exact add_le_add le_rfl (assessment_norm_sub_le T β u v)
    _ = _ := by dsimp [k]; ring

end CQL
