module

public import CQL.Dynamics.DiagonalDecay
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Local exponential stability in the original coordinates

December B.6. For fixed sensitivity the two norm comparison constants
may depend on it. The valuation bound applies with all the relative gains
of the original joint process. Frequencies are controlled by their own
unit relaxation equation in the original time variable.
-/

@[expose] public section
noncomputable section
open Set Metric
open scoped NNReal
namespace CQL.PositiveDiagonal

variable {S : Type*} [Fintype S] [DecidableEq S] (d : PositiveDiagonal S)
  {T : ReducedTree S} {β : Sensitivity} {p : Valuation S} {r : ℝ} {q : ℝ≥0}

theorem normalized (hp : IsSVE T β p) (hr : 0 < r) (hq : q < 1)
    (hLip : LipschitzOnWith q (d.conjugate (assessment T β)) (closedBall (d.scale p) r)) :
    LocallyExponentiallyStable univ (IsNormalizedTrajectoryOn T β) p := by
  refine ⟨r / d.bound, div_pos hr d.bound_pos, d.bound, d.bound_pos,
    1 - (q : ℝ), sub_pos.mpr (show (q : ℝ) < 1 from hq), fun y _ hy => ?_⟩
  obtain ⟨v,hv,hsol,_⟩ := exists_unique_normalized_forward T β y
  refine ⟨⟨v,hv,hsol⟩,fun γ hγ hs t ht => ?_⟩
  have h₀ : d.bound * dist (γ 0) p ≤ r := by
    rw [hγ, mul_comm]
    exact (le_div_iff₀ d.bound_pos).mp hy.le
  have h := d.decay hp hr hq hLip h₀ (a := 1) (b := 1) one_pos
    (gain := fun _ _ => 1) (fun _ _ _ => ⟨le_rfl, le_rfl⟩)
    (fun s hu i => by rw [one_mul]; exact hasDerivWithinAt_pi.mp (hs s hu) i) ht
  rw [hγ, one_mul, ← mul_assoc, mul_comm _ d.bound] at h
  exact h

theorem joint (hp : IsSVE T β p) (hr : 0 < r) (hq : q < 1)
    (hLip : LipschitzOnWith q (d.conjugate (assessment T β)) (closedBall (d.scale p) r)) :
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
  refine ⟨min ρ (r / d.bound), lt_min hρ (div_pos hr d.bound_pos), C * d.bound,
    mul_pos (zero_lt_one.trans_le hC) d.bound_pos, α, hα, fun y hy hnear => ?_⟩
  obtain ⟨z,hz,hsol,_⟩ := exists_unique_joint_forward T β y.1 ⟨y.2,hy.2⟩
  refine ⟨⟨z,hz,hsol⟩,fun γ hγ hs t ht => ?_⟩
  let D := d.bound * dist y (p,pₓ)
  have hD : 0 ≤ D := mul_nonneg d.bound_pos.le dist_nonneg
  have hD' : D ≤ r := by
    rw [show D = dist y (p,pₓ) * d.bound from mul_comm _ _]
    exact (le_div_iff₀ d.bound_pos).mp (hnear.le.trans (min_le_right _ _))
  have hv0 : d.bound * dist y.1 p ≤ D := mul_le_mul_of_nonneg_left (le_max_left _ _) d.bound_pos.le
  have hx0 : dist y.2 pₓ ≤ D := (show dist y.2 pₓ ≤ dist y (p,pₓ) from le_max_right _ _).trans
    (le_mul_of_one_le_left dist_nonneg d.one_le_bound)
  have h₀ : d.bound * dist (γ 0).1 p ≤ r := by rw [hγ]; exact hv0.trans hD'
  have hnear' : dist (γ 0) (p,pₓ) < ρ := hγ ▸ hnear.trans_le (min_le_left _ _)
  have hval (s : ℝ) (hu : 0 ≤ s) : dist (γ s).1 p ≤ Real.exp (-(A*s))*D := by
    have h := d.decay (v := fun t => (γ t).1) hp hr hq hLip h₀ ha (rates γ hs hnear')
      (fun j hj i => (jointTrajectory_deriv_coords hs.2 hj i).1) hu
    rw [hγ] at h
    exact h.trans (mul_le_mul_of_nonneg_left hv0 (Real.exp_pos _).le)
  have he_small (s : ℝ) (hu : 0 ≤ s) : Real.exp (-(A*s)) ≤ Real.exp (-(α*s)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) hu))
  have inBall (s : ℝ) (hu : 0 ≤ s) : (γ s).1 ∈ closedBall p r := by
    apply mem_closedBall.mpr
    exact (hval s hu).trans <| (mul_le_of_le_one_left hD
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hA.le hu)))).trans hD'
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
  have adjust : C*d.bound*Real.exp (-(α*t))*dist y (p,pₓ) =
      C*Real.exp (-(α*t))*D := by unfold D; ring
  rw [adjust, Prod.dist_eq]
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

end CQL.PositiveDiagonal
