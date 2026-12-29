module

public import CQL.Repelling.Undamped
import Mathlib.Tactic.Positivity

/-! # The common analytic section near one full turn -/

@[expose] public section
noncomputable section
namespace CQL.Repelling
open Examples.BalancedExample PlanarReturn Real AnalyticFlow Set Filter
open scoped Topology

abbrev base : Plane := (0,r₀)

def sectionL : State →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    ((ContinuousLinearMap.fst ℝ Plane ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (Plane × ℝ)))

theorem transversal :
    fderiv ℝ sectionY (start base) (field (start base)) ≠ 0 := by
  have he : fderiv ℝ sectionY (start base) = sectionL := sectionL.hasFDerivAt.fderiv
  rw [he]
  change (scaled 0 (r₀,0)).2 ≠ 0
  rw [scaled_zero]
  exact mul_ne_zero (by norm_num) r₀_pos.ne'

def finish (τ : Plane → ℝ) (p : Plane) := flow univ field (start p,τ p)
def endpoint (τ : Plane → ℝ) (p : Plane) := (finish τ p).2.1.1
def drift (τ : Plane → ℝ) (p : Plane) := (finish τ p).2.2

structure Section (τ : Plane → ℝ) : Prop where
  initial : τ base = period
  regular : AnalyticAt ℝ τ base
  terminal : AnalyticAt ℝ (finish τ) base
  hits : ∀ᶠ p in 𝓝 base, Reaches univ field (start p) (τ p) (finish τ p) ∧
    sectionY (finish τ p) = 0
  undamped : ∀ᶠ r in 𝓝 r₀, τ (0,r) = period
  unique : ∀ᶠ z : Plane × ℝ in 𝓝 (base,period), (start z.1,z.2) ∈ domain univ field ∧
    (sectionY (flow univ field (start z.1,z.2)) = 0 ↔ τ z.1 = z.2)

theorem section_exists : ∃ τ, Section τ := by
  have hg : AnalyticAt ℝ sectionY (start base) := sectionL.analyticAt _
  obtain ⟨t,hi,ha,_,hb,ht,hu⟩ :=
    analytic_hit isOpen_univ analytic initial_return hg rfl transversal
  let τ := t ∘ start
  have hz : Tendsto (fun z : Plane × ℝ => (start z.1,z.2))
      (𝓝 (base,period)) (𝓝 (start base,period)) :=
    ((analytic_start base).continuousAt.tendsto.comp
      (show Tendsto Prod.fst (𝓝 (base,period)) (𝓝 base) from continuousAt_fst)).prodMk_nhds continuousAt_snd
  refine ⟨τ,hi,ha.comp (analytic_start base),hb.comp (analytic_start base),
    (analytic_start base).continuousAt.eventually ht,?_,hz.eventually hu⟩
  have hr : Tendsto (fun r : ℝ => (start (0,r),period)) (𝓝 r₀)
      (𝓝 (start base,period)) :=
    ((analytic_start base).continuousAt.tendsto.comp
      (tendsto_const_nhds.prodMk_nhds tendsto_id)).prodMk_nhds tendsto_const_nhds
  filter_upwards [hr.eventually hu] with r h
  apply h.2.mp
  rw [zero_period]
  rfl

namespace Section
variable {τ : Plane → ℝ} (h : Section τ)
include h

theorem endpoint_regular : AnalyticAt ℝ (endpoint τ) base :=
  analyticAt_fst.comp (analyticAt_fst.comp (analyticAt_snd.comp h.terminal))

theorem drift_regular : AnalyticAt ℝ (drift τ) base :=
  analyticAt_snd.comp (analyticAt_snd.comp h.terminal)

theorem on_axis : ∀ᶠ r in 𝓝 r₀,
    endpoint τ (0,r) = r ∧ drift τ (0,r) = period * radial r := by
  filter_upwards [h.undamped] with r hr
  simp only [endpoint,drift,finish,hr,zero_period,and_self]

theorem anchored : endpoint τ base = r₀ ∧ drift τ base = 0 := by
  simpa only [base,radial_zero,mul_zero] using h.on_axis.self_of_nhds

end Section
end CQL.Repelling
