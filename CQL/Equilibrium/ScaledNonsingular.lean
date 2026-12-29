module

public import CQL.Equilibrium.ScaledBranch
public import CQL.Equilibrium.PrimitiveCovariance

/-!
# Nonsingularity of the anchored equation at strict negative covariances

At a nonconstant direction the minimum coordinate has strictly positive
directional derivative and the maximum has strictly negative derivative.
The common derivative required by the anchored kernel is impossible.
-/

@[expose] public section
noncomputable section
namespace CQL.Scaled
variable {S : Type*} [Fintype S] [DecidableEq S] {H : MenuSupport S}

theorem regular_of_kernel (p : Parameters H) (i : S) (y : Valuation S)
    (h : ∀ v, fderiv ℝ (assessment (plant p) 1) y v = intercept i v → v = 0) :
    Regular p i y := by
  let A := fderiv ℝ (assessment (plant p) 1) y - intercept i
  have ha : Function.Injective A.toLinearMap := by
    rw [← LinearMap.ker_eq_bot]
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    exact h v (sub_eq_zero.mp hv)
  exact ⟨(LinearEquiv.ofBijective A.toLinearMap
    ⟨ha,LinearMap.injective_iff_surjective.mp ha⟩).toContinuousLinearEquiv,rfl⟩

theorem positive_at_min (T : ReducedTree S) (y : Valuation S)
    (hc : ∀ s r, s ≠ r → payoffCrowdingCovariance T 1 y s r < 0)
    (v : Valuation S) {s j : S} (hs : ∀ r, v s ≤ v r) (hj : v s < v j) :
    0 < fderiv ℝ (assessment T 1) y v s := by
  have he : fderiv ℝ (assessment T 1) y (v - v s • (1 : Valuation S)) =
      fderiv ℝ (assessment T 1) y v := by
    rw [map_sub,map_smul,fderiv_assessment_one,smul_zero,sub_zero]
  rw [← he,fderiv_assessment_apply_eq_sum_cov]
  apply Finset.sum_pos'
  · intro r _
    simp only [Pi.sub_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one]
    by_cases h : s = r
    · simp [h]
    exact mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (by simp))
      (hc s r h).le) (sub_nonneg.mpr (hs r))
  · have hn : s ≠ j := fun h => hj.ne (congrArg v h)
    refine ⟨j,Finset.mem_univ _,?_⟩
    simp only [Pi.sub_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one]
    exact mul_pos (mul_pos_of_neg_of_neg (by simp) (hc s j hn)) (sub_pos.mpr hj)

theorem regular_of_strict (p : Parameters H) (i : S) (y : Valuation S)
    (hc : ∀ s r, s ≠ r → payoffCrowdingCovariance (plant p) 1 y s r < 0) :
    Regular p i y := by
  apply regular_of_kernel
  intro v hv
  have : Nonempty S := ⟨i⟩
  obtain ⟨s,_,hs⟩ := Finset.univ.exists_min_image v Finset.univ_nonempty
  obtain ⟨j,_,hj⟩ := Finset.univ.exists_max_image v Finset.univ_nonempty
  have h : v s = v j := by
    refine le_antisymm (hs _ (Finset.mem_univ _)) (le_of_not_gt ?_)
    intro hsj
    have hu := positive_at_min _ _ hc v (fun r => hs r (Finset.mem_univ _)) hsj
    have hl := positive_at_min _ _ hc (-v)
      (fun r => neg_le_neg (hj r (Finset.mem_univ _))) (neg_lt_neg hsj)
    rw [map_neg,hv,Pi.neg_apply] at hl
    rw [hv] at hu
    exact (not_lt.mpr (le_of_lt hu)) (neg_pos.mp hl)
  have he : v = v i • (1 : Valuation S) := by
    have heq (r : S) : v r = v j := le_antisymm (hj r (Finset.mem_univ _))
      (h ▸ hs r (Finset.mem_univ _))
    funext r
    simp [heq r,heq i]
  have hz : fderiv ℝ (assessment (plant p) 1) y v = 0 := by
    rw [he,map_smul,fderiv_assessment_one,smul_zero]
  have hi : v i = 0 := congrFun (hv.symm.trans hz) i
  exact he.trans (by rw [hi,zero_smul])

end CQL.Scaled
