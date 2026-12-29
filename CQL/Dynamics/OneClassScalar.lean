module

public import CQL.Math.ScalarCrossings
public import CQL.Equilibrium.Elementary
public import CQL.Dynamics.ForwardDomain
public import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Tactic.Linarith

/-!
# The scalar equation for one possibly nonconstant assessment

Appendix C.5, lines 1771–1784, physical PDF p. 69. Fix the limiting
values of the remaining coordinates and vary the indicated class score.
-/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology

namespace CQL
variable {S : Type*} [Fintype S] [DecidableEq S]

def oneClassField (T : ReducedTree S) (β : Sensitivity) (j : S) (c : Valuation S) (y : ℝ) : ℝ :=
  assessment T β (Function.update c j y) j - y

theorem analytic_oneClassField (T : ReducedTree S) (β : Sensitivity) (j : S) (c : Valuation S) :
    AnalyticOnNhd ℝ (oneClassField T β j c) univ := by
  obtain ⟨G, hG, he⟩ := exists_analyticOnNhd_assessment_extension T
  intro y _
  have hv : AnalyticAt ℝ (fun t => Function.update c j t) y := by
    apply analyticAt_pi_iff.mpr
    intro s
    by_cases h : s = j
    · subst s
      simp only [Function.update_self]
      exact analyticAt_id
    · simpa only [Function.update_of_ne h] using (analyticAt_const (𝕜 := ℝ) (v := c s) (x := y))
  have hcomp := (hG (Function.update c j y, (β : ℝ)) trivial).comp
    (f := fun t => (Function.update c j t, (β : ℝ))) (x := y)
    (hv.prod (analyticAt_const (v := (β : ℝ))))
  have hcoord := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S => ℝ) j).analyticAt _).comp hcomp
  change AnalyticAt ℝ (fun t => assessment T β (Function.update c j t) j - t) y
  simpa only [Function.comp_def, ContinuousLinearMap.proj_apply, he, id_eq] using
    hcoord.fun_sub (analyticAt_id (𝕜 := ℝ) (z := y))

theorem oneClassField_ne_zero (T : ReducedTree S) (β : Sensitivity) (j : S) (c : Valuation S) :
    oneClassField T β j c ≠ 0 := by
  intro he
  let t := payoffMax T j + 1
  have h := congrFun he t
  change assessment T β (Function.update c j t) j - t = 0 at h
  have hb := (assessment_mem_payoffBox T β (Function.update c j t)).2 j
  dsimp [t] at h hb
  linarith

/-- Every scalar zero lies in the class's payoff interval. The whole zero set,
including multiple roots, is finite for each fixed sensitivity. -/
theorem finite_oneClassField_zeros (T : ReducedTree S) (β : Sensitivity) (j : S) (c : Valuation S) :
    Set.Finite {y | oneClassField T β j c y = 0} := by
  let f := oneClassField T β j c
  have hf : AnalyticOnNhd ℝ f univ := analytic_oneClassField T β j c
  have hne : f ≠ 0 := oneClassField_ne_zero T β j c
  have hc : Continuous f := continuousOn_univ.mp hf.continuousOn
  have hb : {y | f y = 0} ⊆ Icc (payoffMin T j) (payoffMax T j) := by
    intro y hy
    have he : assessment T β (Function.update c j y) j = y := sub_eq_zero.mp hy
    have h := assessment_mem_payoffBox T β (Function.update c j y)
    exact he ▸ ⟨h.1 j,h.2 j⟩
  apply (isCompact_Icc.of_isClosed_subset (isClosed_eq hc continuous_const) hb).finite
  apply isDiscrete_iff_nhdsNE.mpr
  intro x _
  rw [inf_principal_eq_bot]
  exact ((hf x trivial).eventually_eq_zero_or_eventually_ne_zero).resolve_left
    (fun h => hne (hf.eq_of_eventuallyEq analyticOnNhd_const h))

/-- Once all the other coordinates converge, contact with any nonzero level
of the limiting scalar drift eventually has its prescribed sign. Positive
state-dependent coordinate rates preserve that sign, however small they are. -/
theorem tendsto_oneClass_valuation (T : ReducedTree S) (β : Sensitivity)
    (v : ℝ → Valuation S) (j : S) (c : Valuation S)
    (others : ∀ s ≠ j, Tendsto (fun t => v t s) atTop (𝓝 (c s)))
    (rate : ℝ → ℝ) (hr : ∀ t ≥ 0, 0 < rate t)
    (hd : ∀ t ≥ 0, HasDerivWithinAt (fun t => v t j)
      (rate t * (assessment T β (v t) j - v t j)) (Ici 0) t)
    (trapped : ∀ t ≥ 0, v t ∈ valuationTrappingBox T (v 0)) :
    ∃ p : Valuation S, Tendsto v atTop (𝓝 p) := by
  let f := oneClassField T β j c
  have dense : Dense {y | f y ≠ 0} :=
    dense_ne_zero_of_analytic (analytic_oneClassField T β j c) (oneClassField_ne_zero T β j c)
  have fixed (y : ℝ) : Tendsto (fun t => Function.update (v t) j y) atTop
      (𝓝 (Function.update c j y)) := by
    apply tendsto_pi_nhds.mpr
    intro s
    by_cases h : s = j
    · subst s; simp
    · simpa only [Function.update_of_ne h] using others s h
  have hg (y : ℝ) : Tendsto (fun t => assessment T β (Function.update (v t) j y) j - y)
      atTop (𝓝 (f y)) := by
    have cont : Continuous (fun w : Valuation S => assessment T β w j) :=
      (continuous_apply j).comp ((continuous_assessment_joint T).comp
        (continuous_id.prodMk continuous_const))
    exact ((cont.tendsto _).comp (fixed y)).sub_const y
  have hup : atTop.IsBoundedUnder (· ≤ ·) (fun t => v t j) :=
    ⟨max (v 0 j) (payoffMax T j), (eventually_ge_atTop (0 : ℝ)).mono fun t ht => (trapped t ht).2 j⟩
  have hlo : atTop.IsBoundedUnder (· ≥ ·) (fun t => v t j) :=
    ⟨min (v 0 j) (payoffMin T j), (eventually_ge_atTop (0 : ℝ)).mono fun t ht => (trapped t ht).1 j⟩
  obtain ⟨q,hq⟩ := scalar_tendsto_of_contact dense hd (fun y hy => by
    rcases lt_or_gt_of_ne hy with hn | hp
    · left
      filter_upwards [(hg y).eventually_lt_const hn, eventually_ge_atTop (0 : ℝ)] with t ht ht0 he
      rw [← he, Function.update_eq_self] at ht
      exact mul_neg_of_pos_of_neg (hr t ht0) ht
    · right
      filter_upwards [(hg y).eventually_const_lt hp, eventually_ge_atTop (0 : ℝ)] with t ht ht0 he
      rw [← he, Function.update_eq_self] at ht
      exact mul_pos (hr t ht0) ht) hup hlo
  refine ⟨Function.update c j q, tendsto_pi_nhds.mpr fun s => ?_⟩
  by_cases h : s = j
  · subst s; simpa using hq
  · simpa only [Function.update_of_ne h] using others s h

end CQL
