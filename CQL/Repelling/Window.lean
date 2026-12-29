module

public import CQL.Repelling.Multiplier
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A genuine local return on a transverse line -/

@[expose] public section
noncomputable section
namespace CQL.Repelling
open Examples.BalancedExample PlanarReturn Real AnalyticFlow Set Filter
open scoped Topology

/-- A return near the given positive period. The period need not be minimal.
Transverse displacement grows by at least a uniform factor strictly above one
for each fixed damping. -/
structure Repels (ε x t : ℝ) (P T : ℝ → ℝ) : Prop where
  positive : 0 < t
  crossing : 0 < height (gap ε (line x))
  fixed : P x = x
  duration : T x = t
  time_regular : AnalyticAt ℝ T x
  map_regular : AnalyticAt ℝ P x
  hits : ∀ᶠ u in 𝓝 x, 0 < T u ∧ Reaches univ (gap ε) (line u) (T u) (line (P u))
  unique : ∀ᶠ z : ℝ × ℝ in 𝓝 (x,t), (line z.1,z.2) ∈ domain univ (gap ε) ∧
    (height (flow univ (gap ε) (line z.1,z.2)) = 0 ↔ T z.1 = z.2)
  multiplier : 1 < deriv P x
  expands : ∃ c > (1:ℝ), ∀ᶠ u in 𝓝 x, c*|u-x| ≤ |P u-x|

theorem expansion {P : ℝ → ℝ} {x d : ℝ} (hd : HasDerivAt P d x) (h : 1 < d)
    (hx : P x = x) : ∃ c > (1:ℝ), ∀ᶠ u in 𝓝 x, c*|u-x| ≤ |P u-x| := by
  obtain ⟨c,hc,hcd⟩ := exists_between h
  refine ⟨c,hc,?_⟩
  have he := hd.tendsto_slope.eventually (lt_mem_nhds hcd)
  filter_upwards [eventually_nhdsWithin_iff.mp he] with u hu
  by_cases heq : u = x
  · simp [heq,hx]
  have hl := hu (show u ∈ ({x}ᶜ : Set ℝ) from heq)
  rw [slope_def_field,hx] at hl
  have hn : 0 < |u-x| := abs_pos.mpr (sub_ne_zero.mpr heq)
  apply (le_div_iff₀ hn).mp
  rw [← abs_div]
  exact hl.le.trans (le_abs_self _)

def normal : Plane →L[ℝ] ℝ :=
  (-(1/3:ℝ)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    (16/21:ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ

theorem normal_height : height = ⇑normal := by
  funext z
  change -z.1/3+16*z.2/21 = -(1/3:ℝ)*z.1+(16/21:ℝ)*z.2
  ring

theorem uniqueness {ε x t : ℝ} {P T : ℝ → ℝ}
    (hc : 0 < height (gap ε (line x))) (hp : P x = x) (ht : T x = t)
    (htc : ContinuousAt T x)
    (hh : ∀ᶠ u in 𝓝 x, 0 < T u ∧ Reaches univ (gap ε) (line u) (T u) (line (P u))) :
    ∀ᶠ z : ℝ × ℝ in 𝓝 (x,t), (line z.1,z.2) ∈ domain univ (gap ε) ∧
      (height (flow univ (gap ε) (line z.1,z.2)) = 0 ↔ T z.1 = z.2) := by
  have h0 := hh.self_of_nhds.2
  rw [hp,ht] at h0
  have hg : AnalyticAt ℝ height (line x) := by rw [normal_height]; exact normal.analyticAt _
  have hn : fderiv ℝ height (line x) (gap ε (line x)) ≠ 0 := by
    rw [normal_height,normal.hasFDerivAt.fderiv,← normal_height]
    exact hc.ne'
  obtain ⟨τ,_,_,_,_,_,hu⟩ := analytic_hit isOpen_univ (analytic_gap ε) h0 hg
    ((line_iff _).mpr rfl) hn
  have hline : Continuous line := by unfold line; fun_prop
  have h₁ : Tendsto (fun u => (line u,T u)) (𝓝 x) (𝓝 (line x,t)) := by
    rw [← ht]
    exact (hline.tendsto x).prodMk_nhds htc.tendsto
  have h₂ : Tendsto (fun z : Plane => (line z.1,z.2)) (𝓝 (x,t)) (𝓝 (line x,t)) :=
    ((hline.tendsto x).comp (show Tendsto Prod.fst (𝓝 (x,t)) (𝓝 x) from continuousAt_fst)).prodMk_nhds
      continuousAt_snd
  have he : ∀ᶠ u in 𝓝 x, τ (line u) = T u := by
    filter_upwards [h₁.eventually hu,hh] with u h₃ h₄
    apply h₃.2.mp
    rw [h₄.2.flow_eq (analytic_gap ε)]
    exact (line_iff _).mpr rfl
  filter_upwards [h₂.eventually hu,(show Tendsto Prod.fst (𝓝 (x,t)) (𝓝 x) from
    continuousAt_fst).eventually he] with z h₃ h₄
  exact ⟨h₃.1,h₃.2.trans (by rw [h₄])⟩

end CQL.Repelling
