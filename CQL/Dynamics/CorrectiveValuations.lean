module

public import CQL.Dynamics.CorrectiveError
public import CQL.Dynamics.PayoffClipping
public import CQL.Dynamics.FrequencyStability
import Mathlib.Tactic.Linarith

/-!
# Corrective convergence from arbitrary valuations

Theorem D.2 (D.5)–(D.6), Appendix D, lines 1893–1958, physical pp. 70–71.
The projection error decays even if the initial valuation never enters the
payoff box in finite time. Positive coordinate rates may vary with the path.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology

namespace CQL

variable {S : Type*} [Fintype S] [DecidableEq S] {T : ReducedTree S} {β : Sensitivity}
variable {p : Valuation S} {v r : ℝ → Valuation S} {a b : ℝ}

/-- Equation (D.6), with a constant uniform over paths having the specified rate bounds. -/
theorem CovarianceOnBox.valuation_error_le (hc : CovarianceOnBox T β) (hp : IsSVE T β p)
    (ha : 0 < a)
    (hv : ∀ t ≥ 0, ∀ s, HasDerivWithinAt (fun u => v u s)
      (r t s*(assessment T β (v t) s-v t s)) (Ici 0) t)
    (hr : ∀ t ≥ 0, ∀ s, a ≤ r t s ∧ r t s ≤ b) {t : ℝ} (ht : 0 ≤ t) :
    ‖v t-p‖ ≤ Real.exp (-a*t)*(‖v 0-p‖ + 2*b*assessmentDamping T β*‖v 0-payoffClip T (v 0)‖*t) := by
  have hb := hr 0 le_rfl (Classical.choice T.support.nonempty_class)
  have hpK : p ∈ payoffBox T := (show p = assessment T β p from hp) ▸ assessment_mem_payoffBox T β p
  apply hc.error_le_of_box_approximation (w := fun t => payoffClip T (v t)) hp ht ha (hb.1.trans hb.2)
    (norm_nonneg _) (fun t hj => hr t hj.1) (fun t hj s => (hv t hj.1 s).mono Icc_subset_Ici_self)
  intro u hu
  refine ⟨payoffClip_mem T _,norm_payoffClip_sub_le hpK,?_⟩
  simpa only [neg_mul] using norm_sub_payoffClip_le_exp ha hv (fun s hs i => (hr s hs i).1) hu.1

theorem CovarianceOnBox.valuation_tendsto_of_rates (hc : CovarianceOnBox T β) (hp : IsSVE T β p)
    (ha : 0 < a)
    (hv : ∀ t ≥ 0, ∀ s, HasDerivWithinAt (fun u => v u s)
      (r t s*(assessment T β (v t) s-v t s)) (Ici 0) t)
    (hr : ∀ t ≥ 0, ∀ s, a ≤ r t s ∧ r t s ≤ b) :
    Tendsto v atTop (𝓝 p) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  simp only [dist_eq_norm]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (eventually_atTop.mpr ⟨0,fun _ ht => hc.valuation_error_le hp ha hv hr ht⟩)
  exact tendsto_exp_mul_affine_zero ha _ _

theorem CovarianceOnBox.uniform_valuation_bound (hc : CovarianceOnBox T β) (hp : IsSVE T β p)
    (ha : 0 < a)
    (hv : ∀ t ≥ 0, ∀ s, HasDerivWithinAt (fun u => v u s)
      (r t s*(assessment T β (v t) s-v t s)) (Ici 0) t)
    (hr : ∀ t ≥ 0, ∀ s, a ≤ r t s ∧ r t s ≤ b) {t : ℝ} (ht : 0 ≤ t) :
    ‖v t-p‖ ≤ (1+2*b*assessmentDamping T β/a)*‖v 0-p‖ := by
  have hb := hr 0 le_rfl (Classical.choice T.support.nonempty_class)
  have hC : 0 ≤ 2*b*assessmentDamping T β :=
    mul_nonneg (mul_nonneg (by norm_num) (ha.le.trans (hb.1.trans hb.2))) (assessmentDamping_nonneg T β)
  have hpK : p ∈ payoffBox T := (show p = assessment T β p from hp) ▸ assessment_mem_payoffBox T β p
  calc
    _ ≤ _ := hc.valuation_error_le hp ha hv hr ht
    _ ≤ Real.exp (-a*t)*(‖v 0-p‖+2*b*assessmentDamping T β*‖v 0-p‖*t) := by
      gcongr
      exact norm_sub_payoffClip_le hpK
    _ ≤ _ := exp_mul_affine_le ha hC ht (norm_nonneg _)

private theorem normalized_coords (hv : IsNormalizedTrajectoryOn T β v (Ici 0)) :
    ∀ t ≥ 0, ∀ s, HasDerivWithinAt (fun u => v u s) (1*(assessment T β (v t) s-v t s)) (Ici 0) t := by
  intro t ht s
  simpa only [one_mul,normalizedDrift,Pi.sub_apply] using hasDerivWithinAt_pi.mp (hv t ht) s

theorem CovarianceOnBox.normalized_stable (hc : CovarianceOnBox T β) (hp : IsSVE T β p) :
    normalizedDrift T β p = 0 ∧
    GloballyAsymptoticallyStable univ (IsNormalizedTrajectoryOn T β) p := by
  have hr : ∀ t ≥ (0 : ℝ), ∀ _i : S, (1 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1 := fun _ _ _ => ⟨le_rfl,le_rfl⟩
  have hk := assessmentDamping_nonneg T β
  let C := 1+2*1*assessmentDamping T β/1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨(normalizedDrift_eq_zero_iff T β p).mpr hp,?_,?_⟩
  · intro ε hε
    refine ⟨ε/C,div_pos hε hC,fun q _ hdist => ?_⟩
    obtain ⟨v,hv,hs,_⟩ := exists_unique_normalized_forward T β q
    refine ⟨⟨v,hv,hs⟩,fun γ hinit hγ t ht => ?_⟩
    have h := hc.uniform_valuation_bound hp one_pos (normalized_coords hγ) hr ht
    rw [hinit] at h
    rw [dist_eq_norm] at hdist ⊢
    apply h.trans_lt
    change C*‖q-p‖ < ε
    rw [mul_comm C]
    exact (lt_div_iff₀ hC).mp hdist
  · intro q _
    obtain ⟨v,hv,hs,_⟩ := exists_unique_normalized_forward T β q
    exact ⟨⟨v,hv,hs⟩,fun γ _ hγ => hc.valuation_tendsto_of_rates hp one_pos (normalized_coords hγ) hr⟩

end CQL
