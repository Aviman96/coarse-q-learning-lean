module

public import CQL.Dynamics.OneClassConvergence
import Mathlib.Tactic.Linarith

/-! Appendix C.4, physical p. 68. Quotient the two scores by their common
translation. The scalar logit gap has a finite zero set at each sensitivity. -/

@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace CQL
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- The two distinct labels exhaust the active type. -/
structure TwoClasses (S : Type*) where
  first : S
  second : S
  distinct : first ≠ second
  covers : ∀ i, i = first ∨ i = second

namespace TwoClasses
variable (h : TwoClasses S) (T : ReducedTree S) (β : Sensitivity)

def gap (v : Valuation S) : ℝ := v h.first - v h.second

def representative (y : ℝ) : Valuation S := Function.update 0 h.first y

def target (y : ℝ) : Valuation S := assessment T β (h.representative y)

def field (y : ℝ) : ℝ := h.gap (h.target T β y) - y

theorem assessment_eq_gapTarget (v : Valuation S) : assessment T β v = h.target T β (h.gap v) := by
  have he : v = fun i => h.representative (h.gap v) i + v h.second := by
    funext i
    rcases h.covers i with rfl | rfl
    · simp [representative,gap]
    · simp [representative,h.distinct.symm]
  exact (congrArg (assessment T β) he).trans (assessment_add_const T β _ _)

theorem analytic_target (y : ℝ) : AnalyticAt ℝ (h.target T β) y := by
  obtain ⟨G,hG,e⟩ := exists_analyticOnNhd_assessment_extension T
  have hr : AnalyticAt ℝ h.representative y := by
    apply analyticAt_pi_iff.mpr
    intro i
    by_cases hi : i = h.first
    · subst i
      simp only [representative,Function.update_self]
      exact analyticAt_id
    · simpa only [representative,Function.update_of_ne hi] using (analyticAt_const (𝕜 := ℝ) (v := (0 : Valuation S) i) (x := y))
  change AnalyticAt ℝ (fun t => assessment T β (h.representative t)) y
  simpa only [Function.comp_def,e] using ((hG (h.representative y,β) trivial).comp
    (f := fun t => (h.representative t,(β : ℝ))) (x := y) (hr.prod (analyticAt_const (v := (β : ℝ)))))

theorem analytic_field : AnalyticOnNhd ℝ (h.field T β) univ := by
  intro y _
  have a := (analyticAt_pi_iff.mp (h.analytic_target T β y))
  exact ((a h.first).fun_sub (a h.second)).fun_sub analyticAt_id

theorem field_ne_zero : h.field T β ≠ 0 := by
  intro e
  let y := payoffMax T h.first - payoffMin T h.second + 1
  have eq := congrFun e y
  change assessment T β (h.representative y) h.first - assessment T β (h.representative y) h.second - y = 0 at eq
  have hb := assessment_mem_payoffBox T β (h.representative y)
  dsimp [y] at eq
  linarith [hb.2 h.first,hb.1 h.second]

theorem finite_field_zeros : Set.Finite {y | h.field T β y = 0} := by
  let f := h.field T β
  have a := h.analytic_field T β
  have hc : Continuous f := continuousOn_univ.mp a.continuousOn
  have hb : {y | f y = 0} ⊆ Icc (payoffMin T h.first - payoffMax T h.second)
      (payoffMax T h.first - payoffMin T h.second) := by
    intro y hy
    change assessment T β (h.representative y) h.first - assessment T β (h.representative y) h.second - y = 0 at hy
    have bound := assessment_mem_payoffBox T β (h.representative y)
    exact ⟨by linarith [bound.1 h.first,bound.2 h.second], by linarith [bound.2 h.first,bound.1 h.second]⟩
  apply (isCompact_Icc.of_isClosed_subset (isClosed_eq hc continuous_const) hb).finite
  apply isDiscrete_iff_nhdsNE.mpr
  intro y _
  rw [inf_principal_eq_bot]
  exact ((a y trivial).eventually_eq_zero_or_eventually_ne_zero).resolve_left
    (fun e => h.field_ne_zero T β (a.eq_of_eventuallyEq analyticOnNhd_const e))

include h

theorem finite_equilibria : Set.Finite {p | IsSVE T β p} := by
  refine ((h.finite_field_zeros T β).image (h.target T β)).subset ?_
  intro p hp
  have he : p = h.target T β (h.gap p) := hp.trans (h.assessment_eq_gapTarget T β p)
  exact ⟨h.gap p, by change h.gap (h.target T β (h.gap p)) - h.gap p = 0; rw [← he, sub_self], he.symm⟩

/-- The normalized gap is an autonomous scalar equation. As it converges, all
coordinate assessments converge, and each actual valuation follows by the unit filter. -/
theorem normalized_tendsto {v : ℝ → Valuation S} (hv : IsNormalizedTrajectoryOn T β v (Ici 0)) :
    ∃ p, IsSVE T β p ∧ Tendsto v atTop (𝓝 p) := by
  let u := fun t => h.gap (v t)
  have hd (t : ℝ) (ht : 0 ≤ t) : HasDerivWithinAt u (h.field T β (u t)) (Ici 0) t := by
    have e := (hasDerivWithinAt_pi.mp (hv t ht) h.first).sub (hasDerivWithinAt_pi.mp (hv t ht) h.second)
    apply e.congr_deriv
    change (assessment T β (v t) h.first - v t h.first) -
      (assessment T β (v t) h.second - v t h.second) = h.gap (h.target T β (u t)) - u t
    rw [h.assessment_eq_gapTarget T β (v t)]
    dsimp [gap,u]
    ring
  have box (t : ℝ) (ht : 0 ≤ t) := (show IsNormalizedTrajectoryOn T β v (Icc 0 t) from
    hv.mono Icc_subset_Ici_self).mapsTo_valuationTrappingBox (show t ∈ Icc 0 t from ⟨ht,le_rfl⟩)
  obtain ⟨l,hl⟩ := scalar_tendsto_of_contact
    (dense_ne_zero_of_analytic (h.analytic_field T β) (h.field_ne_zero T β)) hd
    (fun c hc => (lt_or_gt_of_ne hc).imp (fun hn => .of_forall fun _ he => he ▸ hn)
      (fun hp => .of_forall fun _ he => he ▸ hp))
    ⟨max (v 0 h.first) (payoffMax T h.first) - min (v 0 h.second) (payoffMin T h.second),
      (eventually_ge_atTop (0 : ℝ)).mono fun t ht => sub_le_sub ((box t ht).2 h.first) ((box t ht).1 h.second)⟩
    ⟨min (v 0 h.first) (payoffMin T h.first) - max (v 0 h.second) (payoffMax T h.second),
      (eventually_ge_atTop (0 : ℝ)).mono fun t ht => sub_le_sub ((box t ht).1 h.first) ((box t ht).2 h.second)⟩
  have htend : Tendsto v atTop (𝓝 (h.target T β l)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have cont : Continuous (fun w : Valuation S => assessment T β w i) := (continuous_apply i).comp
      ((continuous_assessment_joint T).comp (continuous_id.prodMk continuous_const))
    apply tendsto_relaxation_of_tendsto (fun t => assessment T β (v t) i) _ _
      (cont.comp_continuousOn hv.continuousOn)
    · exact (((continuous_apply i).continuousAt.comp (h.analytic_target T β l).continuousAt).tendsto.comp hl).congr
        fun t => (congrFun (h.assessment_eq_gapTarget T β (v t)) i).symm
    · intro t ht
      exact hasDerivWithinAt_pi.mp (hv t ht) i
  exact ⟨_,hv.isSVE_of_tendsto htend,htend⟩

end TwoClasses
end CQL
