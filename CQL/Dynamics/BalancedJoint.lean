module

public import CQL.Equilibrium.BalancedUnique
public import CQL.Dynamics.BalancedJointBound
public import CQL.Dynamics.ConstantTargets
import Mathlib.Tactic.Linarith

/-!
# Global asymptotic stability for the joint dynamics

December 24, Proposition I.1, physical pp. 148–149, lines 9427–9430
and 9459–9467. The local estimate uses one neighborhood in the relative
joint domain. Every admissible start has its own global error bound.
-/

@[expose] public section
noncomputable section
namespace CQL.Balanced

open Real Set Filter
open scoped Topology

variable {S : Type*} [Fintype S] [DecidableEq S] {T : ReducedTree S} {c : ℝ}

/-- The historical frequencies need only be positive and sum to one.
The neighborhood and constants are uniform for the fixed tree and β. -/
theorem joint_local (h : Balanced T c) (β : Sensitivity) :
    LocallyExponentiallyStable (jointStateDomain S) (IsJointTrajectoryOn T β)
      ((fun _ => c),propensity T β (fun _ => c)) := by
  by_cases hb : β = 0
  · subst β
    exact joint_constantTarget_localExponential h.zero_assessment
  have hβ : 0 < (β : ℝ) := lt_of_le_of_ne β.coe_nonneg
    (Ne.symm (by exact_mod_cast hb : (β : ℝ) ≠ 0))
  let := T.support.nonempty_class
  let p := fun _ : S => c
  let x := propensity T β p
  let d := Finset.univ.inf' Finset.univ_nonempty x / 2
  have hd : 0 < d := half_pos ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr
    fun s _ => propensity_pos T β p s)
  obtain ⟨C,hC,hbnd⟩ := h.joint_exponential_bound hβ 1 hd
  refine ⟨min 1 d,lt_min one_pos hd,C,hC,1/2,by norm_num,?_⟩
  intro q hq hdist
  obtain ⟨z,hz,hsol,_⟩ := exists_unique_joint_forward T β q.1 ⟨q.2,hq.2⟩
  refine ⟨⟨z,hz,hsol⟩,fun γ hγ htraj t ht => ?_⟩
  have hv : dist q.1 p ≤ 1 := (le_max_left _ _).trans (hdist.le.trans (min_le_left _ _))
  have hx : dist q.2 x ≤ d := (le_max_right _ _).trans (hdist.le.trans (min_le_right _ _))
  have hf (s : S) : d ≤ q.2 s := by
    have hs : |q.2 s - x s| ≤ d := (dist_le_pi_dist _ _ s).trans hx
    have hl := (abs_le.mp hs).1
    dsimp only [d] at hl ⊢
    linarith [Finset.inf'_le x (Finset.mem_univ s)]
  rw [← hγ]
  exact hbnd γ htraj (by rwa [hγ]) (by rwa [hγ]) t ht

/-- At every positive sensitivity the entire pair has the rate from
Appendix I, for each fixed admissible initial pair. -/
theorem joint_rate (h : Balanced T c) {β : Sensitivity} (hβ : 0 < (β : ℝ))
    (q : Valuation S × Valuation S) (hq : q ∈ jointStateDomain S) :
    ∃ C > (0 : ℝ), AllForwardFrom (IsJointTrajectoryOn T β) q (fun z =>
      ∀ t ≥ 0, dist (z t) ((fun _ => c), (fun s => availability T s / 2)) ≤
        C * exp (-(1/2*t)) * dist q ((fun _ => c), (fun s => availability T s / 2))) := by
  let := T.support.nonempty_class
  let d := Finset.univ.inf' Finset.univ_nonempty q.2
  have hd : 0 < d := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun s _ => hq.2.1 s
  obtain ⟨C,hC,hbnd⟩ := h.joint_exponential_bound hβ (dist q.1 (fun _ => c)) hd
  obtain ⟨z,hz,hsol,_⟩ := exists_unique_joint_forward T β q.1 ⟨q.2,hq.2⟩
  refine ⟨C,hC,⟨z,hz,hsol⟩,fun γ hγ htraj t ht => ?_⟩
  rw [← h.propensity_eq β c,hγ.symm]
  exact hbnd γ htraj (by rw [hγ]) (by rw [hγ]; exact fun s => Finset.inf'_le _ (Finset.mem_univ s))
    t ht

/-- Proposition I.1, global attraction and Lyapunov stability of the
equilibrium relative to the strictly positive joint simplex. -/
theorem joint_global (h : Balanced T c) (β : Sensitivity) :
    GloballyAsymptoticallyStable (jointStateDomain S) (IsJointTrajectoryOn T β)
      ((fun _ => c),(fun s => availability T s / 2)) := by
  by_cases hb : β = 0
  · subst β
    rw [← h.propensity_eq 0 c]
    exact (constantTarget_dynamics T 0 _ h.zero_assessment).2.2.2.2
  have hβ : 0 < (β : ℝ) := lt_of_le_of_ne β.coe_nonneg
    (Ne.symm (by exact_mod_cast hb : (β : ℝ) ≠ 0))
  have hl := (h.joint_local β).lyapunovStable
  rw [h.propensity_eq β c] at hl
  refine ⟨hl,fun q hq => ?_⟩
  obtain ⟨C,_,hex,hbnd⟩ := h.joint_rate hβ q hq
  refine ⟨hex,fun z hz htraj => ?_⟩
  let p : Valuation S × Valuation S := ((fun _ => c),(fun s => availability T s / 2))
  have hs : Tendsto (fun t : ℝ => 1/2*t) atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num) tendsto_id
  have he : Tendsto (fun t : ℝ => exp (-(1/2*t))) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp hs
  have hzero : Tendsto (fun t : ℝ => C * exp (-(1/2*t)) * dist q p) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_mul] using (he.const_mul C).mul_const (dist q p)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [eventually_ge_atTop (0 : ℝ),hzero.eventually_lt_const hε] with t ht hu
  exact (hbnd z hz htraj t ht).trans_lt hu

end CQL.Balanced
