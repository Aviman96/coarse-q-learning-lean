module

public import CQL.Dynamics.OneClassEstimate
public import CQL.Dynamics.LocalContractionStability
import Mathlib.Tactic.Linarith

/-! Uniform local exponential stability for the one-class applications F.10
and G.1, including historical frequencies. An isolated trajectory's convergence
is strengthened using the scalar derivative strictly below zero at its root. -/

@[expose] public section
noncomputable section
open Filter Set Metric
open scoped Topology
namespace CQL
variable {S : Type*} [Fintype S] [DecidableEq S] {T : ReducedTree S} {β : Sensitivity} {p : Valuation S}

private theorem limit_initial_bound {d δ M E : ℝ} (hd : 0 ≤ d) (hδ : d < δ)
    (bound : ∀ D > 0, d ≤ D → D < δ → E ≤ M*D) : E ≤ M*d := by
  apply le_of_tendsto_of_tendsto (b := 𝓝[>] d) (f := fun _ => E) (g := fun D => M*D) tendsto_const_nhds
    ((continuous_const.mul continuous_id).continuousWithinAt)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)] with D hD hsmall
  exact bound D (hd.trans_lt hD) hD.le hsmall

theorem IsSVE.oneClass_localExponential (hp : IsSVE T β p) (j : S)
    (constant : ∀ i ≠ j, ∀ v, assessment T β v i = p i) {d : ℝ}
    (hd : HasDerivAt (oneClassField T β j p) d (p j)) (hdneg : d < 0) :
    LocallyExponentiallyStable univ (IsNormalizedTrajectoryOn T β) p ∧
      LocallyExponentiallyStable (jointStateDomain S) (IsJointTrajectoryOn T β) (p,propensity T β p) := by
  constructor
  · obtain ⟨δ,hδ,C,hC,α,hα,_,bound⟩ := oneClass_exp_estimate hp j constant hd hdneg one_pos
    refine ⟨δ,hδ,C,zero_lt_one.trans_le hC,α,hα,fun q _ hnear => ?_⟩
    obtain ⟨v,h0,hv,_⟩ := exists_unique_normalized_forward T β q
    refine ⟨⟨v,h0,hv⟩,fun w hw0 hw t ht => ?_⟩
    apply limit_initial_bound dist_nonneg hnear
    intro D hD hinit hsmall
    apply bound w (fun _ _ => 1) _ (fun _ _ _ => le_rfl) D hD (hw0 ▸ hinit) hsmall t ht
    intro s hs i
    simpa only [one_mul,normalizedDrift,Pi.sub_apply] using hasDerivWithinAt_pi.mp (hw s hs) i
  · let pf := propensity T β p
    have heq : (p,pf) ∈ jointStateDomain S := ⟨trivial, propensity_mem_positiveSimplex T β p⟩
    obtain ⟨ρ,hρ,a,ha,A,_,rates⟩ := exists_jointRate_bounds_near T β (p,pf) heq
    obtain ⟨δ,hδ,C,hC,α,hα,hαlow,bound⟩ := oneClass_exp_estimate hp j constant hd hdneg ha
    obtain ⟨L,hL⟩ := (contDiff_propensity T β).contDiffOn.exists_lipschitzOnWith (by simp)
      (convex_closedBall p 1) (isCompact_closedBall p 1)
    have Cpos : 0 < C := zero_lt_one.trans_le hC
    let B := C+1+2*(L:ℝ)*C
    have C_le : C ≤ B := by dsimp [B]; nlinarith [mul_nonneg L.coe_nonneg Cpos.le]
    refine ⟨min (min ρ δ) (1/C), lt_min (lt_min hρ hδ) (one_div_pos.mpr Cpos),B,Cpos.trans_le C_le,α,hα,fun q hq hnear => ?_⟩
    obtain ⟨z,h0,hz,_⟩ := exists_unique_joint_forward T β q.1 ⟨q.2,hq.2⟩
    refine ⟨⟨z,h0,hz⟩,fun w hw0 hw t ht => ?_⟩
    let D := dist q (p,pf)
    have Dpos : 0 ≤ D := dist_nonneg
    have ns : D < min ρ δ := hnear.trans_le (min_le_left _ _)
    have small : C*D < 1 := by
      rw [mul_comm]; exact (lt_div_iff₀ Cpos).mp (hnear.trans_le (min_le_right _ _))
    let r (s : ℝ) (i : S) := propensity T β (w s).1 i / (w s).2 i
    have rat (s : ℝ) (hs : 0 ≤ s) (i : S) : a ≤ r s i := (rates w hw (hw0 ▸ ns.trans_le (min_le_left _ _)) s hs i).1
    have hval (s : ℝ) (hs : 0 ≤ s) : dist (w s).1 p ≤ C*Real.exp (-(α*s))*D := by
      apply limit_initial_bound Dpos (ns.trans_le (min_le_right _ _))
      intro d hd hD hδ
      exact bound (fun s => (w s).1) r (fun _ ht i => (jointTrajectory_deriv_coords hw.2 ht i).1) rat
        d hd (hw0 ▸ (le_max_left _ _).trans hD) hδ s hs
    have inBall (s : ℝ) (hs : 0 ≤ s) : (w s).1 ∈ closedBall p 1 := by
      apply mem_closedBall.mpr
      calc
        _ ≤ _ := hval s hs
        _ ≤ C*1*D := by gcongr; exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hα.le hs))
        _ ≤ _ := by simpa using small.le
    let e (s : ℝ) := (w s).2-pf
    let f (s : ℝ) := propensity T β (w s).1-pf
    have de (s : ℝ) (hs : 0 ≤ s) : HasDerivWithinAt e (f s-e s) (Ici 0) s := by
      have hx : HasDerivWithinAt (fun t => (w t).2) (propensity T β (w s).1-(w s).2) (Ici 0) s :=
        hasDerivWithinAt_pi.mpr fun i => (jointTrajectory_deriv_coords hw.2 hs i).2
      apply (hx.sub_const pf).congr_deriv
      dsimp [e,f]; abel
    have hf (s : ℝ) (hs : 0 ≤ s) : ‖f s‖ ≤ ((L:ℝ)*C*D)*Real.exp (-(α*s)) := by
      calc
        ‖f s‖ ≤ (L:ℝ)*dist (w s).1 p := hL.dist_le_mul (w s).1 (inBall s hs) p (mem_closedBall_self zero_le_one)
        _ ≤ (L:ℝ)*(C*Real.exp (-(α*s))*D) := mul_le_mul_of_nonneg_left (hval s hs) L.coe_nonneg
        _ = _ := by ring
    have hx := norm_filter_le_exp hαlow (mul_nonneg (mul_nonneg L.coe_nonneg Cpos.le) Dpos) ht de hf
    have Epos := (Real.exp_pos (-(α*t))).le
    rw [Prod.dist_eq]
    apply max_le
    · exact (hval t ht).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right C_le Epos) Dpos)
    · change ‖e t‖ ≤ B*Real.exp (-(α*t))*D
      have hx0 : ‖e 0‖ ≤ D := by
        change dist (w 0).2 pf ≤ D
        rw [hw0]; exact le_max_right _ _
      calc
        _ ≤ _ := hx
        _ ≤ Real.exp (-(α*t))*(D+2*((L:ℝ)*C*D)) := mul_le_mul_of_nonneg_left (add_le_add hx0 le_rfl) Epos
        _ ≤ _ := by dsimp [B]; nlinarith only [mul_nonneg (mul_nonneg Cpos.le Dpos) Epos]

/-- If the root is the only SVE, point convergence and local exponential
stability give global asymptotic stability for both actual model fields. -/
theorem IsSVE.oneClass_stability (hp : IsSVE T β p) (j : S)
    (constant : ∀ i ≠ j, ∀ v, assessment T β v i = p i) {d : ℝ}
    (hd : HasDerivAt (oneClassField T β j p) d (p j)) (hdneg : d < 0)
    (unique : ∀ w, IsSVE T β w → w = p) :
    (GloballyAsymptoticallyStable univ (IsNormalizedTrajectoryOn T β) p ∧
      LocallyExponentiallyStable univ (IsNormalizedTrajectoryOn T β) p) ∧
    (GloballyAsymptoticallyStable (jointStateDomain S) (IsJointTrajectoryOn T β) (p,propensity T β p) ∧
      LocallyExponentiallyStable (jointStateDomain S) (IsJointTrajectoryOn T β) (p,propensity T β p)) := by
  obtain ⟨hn,hj⟩ := hp.oneClass_localExponential j constant hd hdneg
  have conv := oneClass_pointConvergent T β ⟨j,fun i hi => ⟨p i,constant i hi⟩⟩
  refine ⟨⟨⟨hn.lyapunovStable,fun q _ => ⟨(conv.1 q).1,fun v eq hv => ?_⟩⟩,hn⟩,
    ⟨⟨hj.lyapunovStable,fun q hq => ⟨(conv.2 q hq).1,fun z eq hz => ?_⟩⟩,hj⟩⟩
  · obtain ⟨w,hw,hl⟩ := (conv.1 q).2 v eq hv
    rwa [unique w hw] at hl
  · obtain ⟨w,hw,hl⟩ := (conv.2 q hq).2 z eq hz
    rwa [unique w hw] at hl

end CQL
