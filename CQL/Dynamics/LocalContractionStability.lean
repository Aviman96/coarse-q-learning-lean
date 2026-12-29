module

public import CQL.Dynamics.LocalContractionEstimate
public import CQL.Dynamics.ForwardExistence
public import CQL.Dynamics.JointRateBounds
public import CQL.Dynamics.Stability
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Local exponential stability at a contracting assessment

Theorem B.6 and Corollary B.7, Appendix B, physical p. 62. At any fixed
sensitivity, the neighborhood and constants control every actual solution
from every admissible nearby starting point, including the frequency state.
-/

@[expose] public section
noncomputable section
open Set Metric
open scoped NNReal
namespace CQL

/-- A unit relaxation filter preserves an exponential bound with rate at most one half. -/
theorem norm_filter_le_exp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x f : ℝ → E} {α K t : ℝ} (hα : α ≤ 1/2) (hK : 0 ≤ K) (ht : 0 ≤ t)
    (hx : ∀ s ≥ 0, HasDerivWithinAt x (f s-x s) (Ici 0) s)
    (hf : ∀ s ≥ 0, ‖f s‖ ≤ K*Real.exp (-(α*s))) :
    ‖x t‖ ≤ Real.exp (-(α*t))*(‖x 0‖+2*K) := by
  let B := ‖x 0‖+2*K
  let W (s : ℝ) := Real.exp s • x s
  have hd (s : ℝ) (hs : 0 ≤ s) : HasDerivWithinAt W (Real.exp s • f s) (Ici 0) s := by
    apply ((Real.hasDerivAt_exp s).hasDerivWithinAt.fun_smul (hx s hs)).congr_deriv
    simp [smul_sub]
  have hn : 0 ≤ B := by dsimp [B]; positivity
  have hK' : K ≤ (1-α)*B := by
    have hu : (1/2:ℝ) ≤ 1-α := by linarith
    have := mul_le_mul_of_nonneg_right hu hn
    dsimp [B] at this
    linarith [norm_nonneg (x 0)]
  have hbound := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := t)
    (f := W) (f' := fun s => Real.exp s • f s) (B := fun s : ℝ => Real.exp ((1-α)*s)*B)
    (HasDerivWithinAt.continuousOn (fun s (hs : s ∈ Icc 0 t) => (hd s hs.1).mono Icc_subset_Ici_self))
    (fun s hs => (hd s hs.1).mono (Ici_subset_Ici.mpr hs.1))
    (by simpa [W,B] using show ‖x 0‖ ≤ ‖x 0‖+2*K by linarith)
    (fun s => (((hasDerivAt_id s).const_mul (1-α)).exp.mul_const B))
    (fun s hs => ?_) (x := t) ⟨ht,le_rfl⟩
  · simp only [W, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hbound
    apply le_of_mul_le_mul_left (a := Real.exp t) _ (Real.exp_pos _)
    rw [← mul_assoc,← Real.exp_add,show t + -(α*t) = (1-α)*t by ring]
    exact hbound
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ Real.exp s*(K*Real.exp (-(α*s))) := mul_le_mul_of_nonneg_left (hf s hs.1) (Real.exp_pos _).le
      _ = Real.exp ((1-α)*s)*K := by
        rw [show (1-α)*s = s + -(α*s) by ring, Real.exp_add]
        ring
      _ ≤ Real.exp ((1-α)*s)*((1-α)*B) := mul_le_mul_of_nonneg_left hK' (Real.exp_pos _).le
      _ = _ := by simp; ring

variable {S : Type*} [Fintype S] [DecidableEq S] {T : ReducedTree S} {β : Sensitivity}
  {p : Valuation S} {r : ℝ} {q : ℝ≥0}

/-- In normalized calendar time the contraction margin itself is a uniform
exponential rate, with prefactor one on the full fixed-point ball. -/
theorem IsSVE.normalized_localExponential_of_contraction (hp : IsSVE T β p)
    (hr : 0 < r) (hq : q < 1) (hLip : LipschitzOnWith q (assessment T β) (closedBall p r)) :
    LocallyExponentiallyStable univ (IsNormalizedTrajectoryOn T β) p := by
  refine ⟨r,hr,1,one_pos,1-(q:ℝ), sub_pos.mpr (show (q:ℝ) < 1 from hq), fun y _ hy => ?_⟩
  obtain ⟨v,hv,hsol,_⟩ := exists_unique_normalized_forward T β y
  refine ⟨⟨v,hv,hsol⟩,fun γ hγ hs t ht => ?_⟩
  have h₀ : γ 0 ∈ closedBall p r := by rw [hγ]; exact mem_closedBall.mpr hy.le
  have h := hp.dist_le_exp_of_localContraction hr hq hLip h₀ (a := 1) (b := 1) one_pos
    (gain := fun _ _ => 1) (fun _ _ _ => ⟨le_rfl, le_rfl⟩)
    (fun s hu i => by rw [one_mul]; exact hasDerivWithinAt_pi.mp (hs s hu) i) ht
  simpa only [one_mul, hγ] using h

/-- For the joint dynamics one neighborhood supplies positive gain bounds,
a uniform valuation decay rate, and a common response bound for the frequency
filter. The neighborhood is relative to the positive sampling simplex. -/
theorem IsSVE.joint_localExponential_of_contraction (hp : IsSVE T β p)
    (hr : 0 < r) (hq : q < 1) (hLip : LipschitzOnWith q (assessment T β) (closedBall p r)) :
    LocallyExponentiallyStable (jointStateDomain S) (IsJointTrajectoryOn T β) (p,propensity T β p) := by
  let pₓ := propensity T β p
  have heq : (p,pₓ) ∈ jointStateDomain S := ⟨mem_univ _,propensity_mem_positiveSimplex T β p⟩
  obtain ⟨ρ,hρ,a,ha,b,_,rates⟩ := exists_jointRate_bounds_near T β (p,pₓ) heq
  obtain ⟨L,hL⟩ := (contDiff_propensity T β).contDiffOn.exists_lipschitzOnWith (by simp)
    (convex_closedBall p r) (isCompact_closedBall p r)
  let A := a*(1-(q:ℝ))
  let α := min A (1/2)
  let C := 1+2*(L:ℝ)
  have hA : 0 < A := mul_pos ha (sub_pos.mpr (show (q:ℝ) < 1 from hq))
  have hα : 0 < α := lt_min hA (by norm_num)
  have hC : 1 ≤ C := by dsimp [C]; linarith [L.coe_nonneg]
  refine ⟨min ρ r, lt_min hρ hr, C, zero_lt_one.trans_le hC, α, hα, fun y hy hnear => ?_⟩
  obtain ⟨z,hz,hsol,_⟩ := exists_unique_joint_forward T β y.1 ⟨y.2,hy.2⟩
  refine ⟨⟨z,hz,hsol⟩,fun γ hγ hs t ht => ?_⟩
  let D := dist y (p,pₓ)
  have hD : 0 ≤ D := dist_nonneg
  have hv0 : dist y.1 p ≤ D := le_max_left _ _
  have hx0 : dist y.2 pₓ ≤ D := le_max_right _ _
  have h₀ : (γ 0).1 ∈ closedBall p r := by
    rw [hγ]
    exact mem_closedBall.mpr (hv0.trans (hnear.le.trans (min_le_right _ _)))
  have hnear' : dist (γ 0) (p,pₓ) < ρ := hγ ▸ hnear.trans_le (min_le_left _ _)
  have hval (s : ℝ) (hu : 0 ≤ s) : dist (γ s).1 p ≤ Real.exp (-(A*s))*D := by
    have h := hp.dist_le_exp_of_localContraction hr hq hLip h₀ ha (rates γ hs hnear')
      (fun j hj i => (jointTrajectory_deriv_coords hs.2 hj i).1) hu
    rw [hγ] at h
    exact h.trans (mul_le_mul_of_nonneg_left hv0 (Real.exp_pos _).le)
  have he_small (s : ℝ) (hu : 0 ≤ s) : Real.exp (-(A*s)) ≤ Real.exp (-(α*s)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) hu))
  have inBall (s : ℝ) (hu : 0 ≤ s) : (γ s).1 ∈ closedBall p r := by
    apply mem_closedBall.mpr
    exact (hval s hu).trans <| (mul_le_of_le_one_left hD
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hA.le hu)))).trans
      (hnear.le.trans (min_le_right _ _))
  let e (s : ℝ) := (γ s).2-pₓ
  let f (s : ℝ) := propensity T β (γ s).1-pₓ
  have hx (s : ℝ) (hu : 0 ≤ s) : HasDerivWithinAt e (f s-e s) (Ici 0) s := by
    have hder : HasDerivWithinAt (fun j => (γ j).2) (propensity T β (γ s).1-(γ s).2) (Ici 0) s :=
      hasDerivWithinAt_pi.mpr fun i => (jointTrajectory_deriv_coords hs.2 hu i).2
    apply (hder.sub_const pₓ).congr_deriv
    dsimp [e,f]
    abel
  have hf (s : ℝ) (hu : 0 ≤ s) : ‖f s‖ ≤ ((L:ℝ)*D)*Real.exp (-(α*s)) := by
    have h := hL.dist_le_mul (γ s).1 (inBall s hu) p (mem_closedBall_self hr.le)
    rw [dist_eq_norm (propensity T β (γ s).1) (propensity T β p)] at h
    calc
      _ ≤ (L:ℝ)*dist (γ s).1 p := h
      _ ≤ (L:ℝ)*(Real.exp (-(α*s))*D) := mul_le_mul_of_nonneg_left
        ((hval s hu).trans (mul_le_mul_of_nonneg_right (he_small s hu) hD)) L.coe_nonneg
      _ = _ := by ring
  have hxBound := norm_filter_le_exp (min_le_right A (1/2)) (mul_nonneg L.coe_nonneg hD) ht hx hf
  have hE := (Real.exp_pos (-(α*t))).le
  rw [Prod.dist_eq]
  apply max_le
  · calc
      _ ≤ Real.exp (-(α*t))*D := (hval t ht).trans (mul_le_mul_of_nonneg_right (he_small t ht) hD)
      _ ≤ C*Real.exp (-(α*t))*D := mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hE hC) hD
  · change dist (γ t).2 pₓ ≤ C * Real.exp (-(α*t))*D
    rw [dist_eq_norm]
    calc
      _ ≤ Real.exp (-(α*t))*(‖e 0‖+2*((L:ℝ)*D)) := hxBound
      _ ≤ Real.exp (-(α*t))*(D+2*((L:ℝ)*D)) := mul_le_mul_of_nonneg_left
        (add_le_add (by simpa [e,hγ,dist_eq_norm] using hx0) le_rfl) hE
      _ = _ := by dsimp [C]; ring

end CQL
