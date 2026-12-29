module

public import CQL.Dynamics.ExponentialStability
public import CQL.Dynamics.ConstantTargetAttraction
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform local exponential stability and global asymptotic stability

Appendix A.8, lines 434–455 (physical PDF page 52). A compact ball around
the target has a common positive propensity floor and a finite Lipschitz
constant. Nearby valuations stay in this ball. The initial frequencies
and the forced frequency filter then have a common positive lower bound.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology

namespace CQL

/-- Lyapunov stability together with attraction of every admissible forward start. -/
def GloballyAsymptoticallyStable {E : Type*} [PseudoMetricSpace E] (D : Set E)
    (sol : (ℝ → E) → Set ℝ → Prop) (p : E) : Prop :=
  LyapunovStable D sol p ∧ ∀ q ∈ D, AllForwardFrom sol q (fun γ => Tendsto γ atTop (𝓝 p))

private theorem time_mul_exp_neg_le {t : ℝ} : t * Real.exp (-t) ≤ 2 * Real.exp (-(t/2)) := by
  have h1 := Real.add_one_le_exp (t/2)
  calc
    _ ≤ (2 * Real.exp (t/2)) * Real.exp (-t) := mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    _ = _ := by rw [mul_assoc,← Real.exp_add]; congr 2; ring

variable {S : Type*} [Fintype S] [DecidableEq S] {T : ReducedTree S} {β : Sensitivity}
variable {c : Valuation S}

theorem normalized_constantTarget_localExponential (hc : ∀ v, assessment T β v = c) :
    LocallyExponentiallyStable univ (IsNormalizedTrajectoryOn T β) c := by
  refine ⟨1,one_pos,1,one_pos,1,one_pos,fun v₀ _ _ => ?_⟩
  obtain ⟨v,hv,hs,_⟩ := exists_unique_normalized_forward T β v₀
  refine ⟨⟨v,hv,hs⟩,fun γ hγ hd t ht => ?_⟩
  have hw : IsNormalizedTrajectoryOn T β γ (Icc 0 t) := hd.mono Icc_subset_Ici_self
  rw [hw.constantTarget_formula hc (t := t) ⟨ht,le_rfl⟩,sub_zero,hγ,dist_eq_norm,add_sub_cancel_left,
    norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),dist_eq_norm,one_mul,one_mul]

theorem joint_constantTarget_localExponential (hc : ∀ v, assessment T β v = c) :
    LocallyExponentiallyStable (jointStateDomain S) (IsJointTrajectoryOn T β) (c,propensity T β c) := by
  let := T.support.nonempty_class
  let B := Metric.closedBall c 1
  have hB : IsCompact B := isCompact_closedBall c 1
  have hcB : c ∈ B := Metric.mem_closedBall_self zero_le_one
  obtain ⟨L,hL⟩ := (contDiff_propensity T β).contDiffOn.exists_lipschitzOnWith (by simp)
    (convex_closedBall c 1) hB
  choose f hpos hbound using fun s => exists_pos_le_propensity_on_isCompact T β s hB
  let d := Finset.univ.inf' Finset.univ_nonempty f / 2
  have hd : 0 < d := half_pos ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ => hpos i)
  have hfloor (s : S) (v : Valuation S) (hv : v ∈ B) : 2*d ≤ propensity T β v s := by
    have hi := Finset.inf'_le f (Finset.mem_univ s)
    dsimp [d]
    linarith [hbound s v hv]
  let A := 1/d
  have hA : 0 < A := one_div_pos.mpr hd
  let K := (L : ℝ)*A
  have hK : 0 ≤ K := mul_nonneg L.coe_nonneg hA.le
  let C := A + 1 + 2*K
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨min 1 d,lt_min one_pos hd,C,hC,1/2,by norm_num,fun q hq hqdist => ?_⟩
  obtain ⟨z,hz,hs,_⟩ := exists_unique_joint_forward T β q.1 ⟨q.2,hq.2⟩
  refine ⟨⟨z,hz,hs⟩,fun γ hstart hγ => ?_⟩
  let D₀ := dist q (c,propensity T β c)
  have hvq : dist q.1 c ≤ D₀ := le_max_left _ _
  have hxq : dist q.2 (propensity T β c) ≤ D₀ := le_max_right _ _
  have hq1 : D₀ < 1 := hqdist.trans_le (min_le_left _ _)
  have hqd : D₀ < d := hqdist.trans_le (min_le_right _ _)
  have hγw (u : ℝ) : IsJointTrajectoryOn T β γ (Icc 0 u) :=
    ⟨fun _ hj => hγ.1 hj.1,hγ.2.mono Icc_subset_Ici_self⟩
  have hvalB (u : ℝ) (hu : 0 ≤ u) : (γ u).1 ∈ B := by
    have hv := (hγw u).dist_constantTarget_le hc (t := u) ⟨hu,le_rfl⟩
    rw [hstart] at hv
    exact Metric.mem_closedBall.mpr (hv.trans (hvq.trans hq1.le))
  have hxf (u : ℝ) (hu : 0 ≤ u) (s : S) : d ≤ (γ u).2 s := by
    have herr : |q.2 s - propensity T β c s| ≤ D₀ := (dist_le_pi_dist _ _ s).trans hxq
    have hinit : d ≤ (γ 0).2 s := by
      rw [hstart]
      linarith [(abs_le.mp herr).1,hfloor s c hcB]
    have hforce (j : ℝ) (hj : j ∈ Icc 0 u) : d ≤ propensity T β (γ j).1 s := by
      linarith [hfloor s _ (hvalB j hj.1)]
    have hf : ContinuousOn (fun j => propensity T β (γ j).1 s) (Icc 0 u) :=
      (contDiff_pi.mp (contDiff_propensity T β) s).continuous.comp_continuousOn
        (continuous_fst.comp_continuousOn (hγw u).2.continuousOn)
    exact (le_min hinit le_rfl).trans (relaxation_lower_bounds
      (fun j hj => (jointTrajectory_deriv_coords (hγw u).2 hj s).2) hf hforce (t := u) ⟨hu,le_rfl⟩).2
  have hvbound (u : ℝ) (hu : 0 ≤ u) :
      dist (γ u).1 c ≤ A * D₀ * Real.exp (-u) := by
    apply (dist_pi_le_iff (mul_nonneg (mul_nonneg hA.le dist_nonneg) (Real.exp_pos _).le)).mpr
    intro s
    have he := hγ.constantTarget_coord_bound hc hu s hd (hxf u hu s)
    rw [hstart] at he
    exact he.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hvq hA.le) (Real.exp_pos _).le)
  intro t ht
  have hscale : Real.exp (-t) ≤ Real.exp (-(1/2*t)) := Real.exp_le_exp.mpr (by linarith)
  have htime : t * Real.exp (-t) ≤ 2 * Real.exp (-(1/2*t)) := by
    rw [show 1/2*t = t/2 by ring]
    exact time_mul_exp_neg_le
  rw [Prod.dist_eq]
  apply max_le
  · calc
      _ ≤ A * D₀ * Real.exp (-t) := hvbound t ht
      _ ≤ C * D₀ * Real.exp (-(1/2*t)) := by
        gcongr
        dsimp [C]
        linarith
      _ = _ := by ring
  · apply (dist_pi_le_iff (mul_nonneg (mul_nonneg hC.le (Real.exp_pos _).le) dist_nonneg)).mpr
    intro s
    have herr := relaxation_error_le_of_exp (x := fun u => (γ u).2 s)
      (f := fun u => propensity T β (γ u).1 s) (l := propensity T β c s) (K := K*D₀) ht
      (fun _ hu => (jointTrajectory_deriv_coords (hγw t).2 hu s).2)
      (fun u hu => ((dist_le_pi_dist _ _ s).trans (hL.dist_le_mul _ (hvalB u hu.1) c hcB)).trans
        (by dsimp [K]; calc
          _ ≤ (L : ℝ) * (A * D₀ * Real.exp (-u)) := mul_le_mul_of_nonneg_left (hvbound u hu.1) L.coe_nonneg
          _ = _ := by ring))
    rw [hstart] at herr
    have hx0 : |q.2 s - propensity T β c s| ≤ D₀ := (dist_le_pi_dist _ _ s).trans hxq
    change |(γ t).2 s - propensity T β c s| ≤ C * Real.exp (-(1/2*t))*D₀
    calc
      _ ≤ Real.exp (-t) * (|q.2 s - propensity T β c s| + K*D₀*t) := herr
      _ ≤ Real.exp (-t) * (D₀ + K*D₀*t) := by gcongr
      _ = Real.exp (-t)*D₀ + (t*Real.exp (-t))*(K*D₀) := by ring
      _ ≤ Real.exp (-(1/2*t))*D₀ + (2*Real.exp (-(1/2*t)))*(K*D₀) := by gcongr
      _ ≤ C*Real.exp (-(1/2*t))*D₀ := by
        dsimp [C]
        nlinarith only [mul_nonneg (mul_nonneg hA.le (Real.exp_pos (-(1/2*t))).le) (show 0 ≤ D₀ from dist_nonneg)]

end CQL
