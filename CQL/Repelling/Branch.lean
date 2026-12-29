module

public import CQL.Repelling.Axis
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # The real analytic family of closed gap trajectories -/

@[expose] public section
noncomputable section
namespace CQL.Repelling
open Examples.BalancedExample PlanarReturn Real AnalyticFlow Set Filter
open scoped Topology ContDiff

structure Family (τ : Plane → ℝ) (r : ℝ → ℝ) : Prop extends Section τ where
  center : r 0 = r₀
  regular_r : AnalyticAt ℝ r 0
  zero : ∀ᶠ s in 𝓝 (0:ℝ), drift τ (s,r s) = 0

theorem family_exists : ∃ τ r, Family τ r := by
  obtain ⟨τ,h⟩ := section_exists
  have ha : ContDiffAt ℝ ω (drift τ) base := h.drift_regular.contDiffAt
  have hn : (ω : ℕ∞ω) ≠ 0 := by simp
  have hi := invertible h.slope_positive.ne'
  let r := ha.implicitFunction hn hi
  refine ⟨τ,r,⟨h,ha.implicitFunction_apply_self hn hi,
    (ha.contDiffAt_implicitFunction hn hi).analyticAt,?_⟩⟩
  filter_upwards [ha.eventually_apply_implicitFunction hn hi] with s hs
  exact hs.trans h.anchored.2

namespace Family
variable {τ : Plane → ℝ} {r : ℝ → ℝ} (h : Family τ r)
include h

theorem param_limit : Tendsto (fun s => (s,r s)) (𝓝 0) (𝓝 base) := by
  have hr := h.regular_r.continuousAt.tendsto
  rw [h.center] at hr
  exact tendsto_id.prodMk_nhds hr

theorem period_limit : Tendsto (fun s => τ (s,r s)) (𝓝 0) (𝓝 period) := by
  have ht := h.regular.continuousAt.tendsto
  rw [h.initial] at ht
  exact ht.comp h.param_limit

theorem positive_axis : ∀ᶠ s in 𝓝 (0:ℝ), r s ∈ Ioo (0:ℝ) 101 ∧
    endpoint τ (s,r s) ∈ Ioo (0:ℝ) 101 := by
  have e := h.toSection.endpoint_regular.continuousAt.tendsto
  rw [h.toSection.anchored.1] at e
  have hr := h.regular_r.continuousAt.tendsto
  rw [h.center] at hr
  exact (hr.eventually (Ioo_mem_nhds r₀_mem.1 r₀_mem.2)).and
    ((e.comp h.param_limit).eventually (Ioo_mem_nhds r₀_mem.1 r₀_mem.2))

theorem fixed : ∀ᶠ s in 𝓝 (0:ℝ), endpoint τ (s,r s) = r s := by
  have ha : ∀ᶠ s in 𝓝 (0:ℝ), |s| < 1/100 :=
    (continuousAt_id (x := (0:ℝ))).abs.eventually (gt_mem_nhds (by norm_num : |(0:ℝ)| < 1/100))
  filter_upwards [ha,h.param_limit.eventually h.toSection.change_radius,h.positive_axis,h.zero]
    with s hs he hp hz
  rw [hz,mul_zero,sub_zero] at he
  exact ray hs hp.2 hp.1 he

theorem closed : ∀ᶠ s in 𝓝 (0:ℝ), 0 < τ (s,r s) ∧
    (start (s,r s),τ (s,r s)) ∈ domain univ field ∧
    arc (s,r s) (τ (s,r s)) = (r s,0) := by
  filter_upwards [h.param_limit.eventually h.toSection.domain_hits,h.fixed] with s hd he
  exact ⟨hd.1,hd.2.1,hd.2.2.trans (by rw [he])⟩

end Family
end CQL.Repelling
