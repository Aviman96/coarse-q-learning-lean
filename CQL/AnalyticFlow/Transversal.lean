module

public import CQL.AnalyticFlow.Finite
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Real analytic section hits

An actual solution segment ends on the zero set of an analytic scalar
function. If the directional derivative of that function along the
vector field is nonzero there, nearby starts have a unique hit near
that time. This is the analytic dependence used for a local section
in December E.6, lines 5835–5847.
-/

@[expose] public section
noncomputable section

namespace CQL.AnalyticFlow

open Set Filter
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {D : Set E} {F : E → E} {x y : E} {t : ℝ} {g : E → ℝ}

/-- The right partial derivative of the section equation is multiplication
by the directional derivative at the actual endpoint. -/
theorem partial_section (hD : IsOpen D) (hF : AnalyticOnNhd ℝ F D)
    (h : Reaches D F x t y) (hg : AnalyticAt ℝ g y) :
    (fderiv ℝ (g ∘ flow D F) (x, t) ∘L .inr ℝ E ℝ) =
      ContinuousLinearMap.toSpanSingleton ℝ (fderiv ℝ g y (F y)) := by
  have ha := analyticOnNhd_flow hD hF _ h.mem_domain
  have he := h.flow_eq hF
  have h₁ := (hg.comp_of_eq ha he).differentiableAt.hasFDerivAt.comp t
    (hasFDerivAt_prodMk_right x t)
  have hd := hasDerivAt_flow hD hF h.mem_domain
  rw [he] at hd
  have h₂ := hg.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq t hd he.symm
  exact h₁.unique h₂.hasFDerivAt

private theorem invertible_section (hD : IsOpen D) (hF : AnalyticOnNhd ℝ F D)
    (h : Reaches D F x t y) (hg : AnalyticAt ℝ g y) (hne : fderiv ℝ g y (F y) ≠ 0) :
    (fderiv ℝ (g ∘ flow D F) (x, t) ∘L .inr ℝ E ℝ).IsInvertible := by
  rw [partial_section hD hF h hg]
  apply ContinuousLinearMap.IsInvertible.of_inverse
    (g := ContinuousLinearMap.toSpanSingleton ℝ (fderiv ℝ g y (F y))⁻¹)
  · ext
    simp [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, hne]
  · ext
    simp [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, hne]

/-- Analytic hitting time and hit point, locally unique in a joint
neighborhood of the given initial state and duration. The duration may
be zero, negative, or a nonminimal positive period. -/
theorem analytic_hit (hD : IsOpen D) (hF : AnalyticOnNhd ℝ F D)
    (h : Reaches D F x t y) (hg : AnalyticAt ℝ g y) (hz : g y = 0)
    (hne : fderiv ℝ g y (F y) ≠ 0) :
    ∃ τ : E → ℝ, τ x = t ∧ AnalyticAt ℝ τ x ∧
      flow D F (x, τ x) = y ∧ AnalyticAt ℝ (fun z => flow D F (z, τ z)) x ∧
      (∀ᶠ z in 𝓝 x, Reaches D F z (τ z) (flow D F (z, τ z)) ∧ g (flow D F (z, τ z)) = 0) ∧
      ∀ᶠ p in 𝓝 (x, t), p ∈ domain D F ∧ (g (flow D F p) = 0 ↔ τ p.1 = p.2) := by
  have hf := analyticOnNhd_flow hD hF _ h.mem_domain
  have ha : ContDiffAt ℝ ω (g ∘ flow D F) (x, t) :=
    (hg.comp_of_eq hf (h.flow_eq hF)).contDiffAt
  have hn : (ω : ℕ∞ω) ≠ 0 := by simp
  have hi := invertible_section hD hF h hg hne
  let τ := ha.implicitFunction hn hi
  have ht : τ x = t := ha.implicitFunction_apply_self hn hi
  have han : AnalyticAt ℝ τ x := (ha.contDiffAt_implicitFunction hn hi).analyticAt
  have hpair : AnalyticAt ℝ (fun z => (z, τ z)) x := analyticAt_id.prod han
  have he : (x, τ x) = (x, t) := by rw [ht]
  have hw : ∀ᶠ p in 𝓝 (x, t), p ∈ domain D F ∧ (g (flow D F p) = 0 ↔ τ p.1 = p.2) := by
    filter_upwards [(isOpen_domain hD hF).eventually_mem h.mem_domain,
      ha.eventually_apply_eq_iff_implicitFunction hn hi] with p hp hiff
    refine ⟨hp, ?_⟩
    rw [Function.comp_apply, Function.comp_apply, h.flow_eq hF, hz] at hiff
    exact hiff
  refine ⟨τ, ht, han, by rw [ht, h.flow_eq hF], hf.comp_of_eq hpair he, ?_, hw⟩
  have hm : Tendsto (fun z => (z, τ z)) (𝓝 x) (𝓝 (x, t)) := he ▸ hpair.continuousAt.tendsto
  filter_upwards [hm.eventually hw] with z hz
  exact ⟨reaches_flow hz.1, hz.2.mpr rfl⟩

/-- At a positive return the hit map fixes the base point. Both the time
window of uniqueness and the neighborhood of initial values are open,
and all selected times in that neighborhood are positive. -/
theorem analytic_return (hD : IsOpen D) (hF : AnalyticOnNhd ℝ F D)
    (h : Reaches D F x t x) (ht : 0 < t) (hg : AnalyticAt ℝ g x) (hz : g x = 0)
    (hne : fderiv ℝ g x (F x) ≠ 0) :
    ∃ (τ : E → ℝ) (U : Set E) (V : Set ℝ), IsOpen U ∧ x ∈ U ∧ IsOpen V ∧ t ∈ V ∧
      V ⊆ Ioi 0 ∧ τ x = t ∧ flow D F (x, τ x) = x ∧ AnalyticOnNhd ℝ τ U ∧
      AnalyticOnNhd ℝ (fun z => flow D F (z, τ z)) U ∧
      ∀ z ∈ U, τ z ∈ V ∧ Reaches D F z (τ z) (flow D F (z, τ z)) ∧
        g (flow D F (z, τ z)) = 0 ∧
        ∀ s ∈ V, (z, s) ∈ domain D F ∧ (g (flow D F (z, s)) = 0 ↔ τ z = s) := by
  obtain ⟨τ, hτ, ha, he, hb, hm, hw⟩ := analytic_hit hD hF h hg hz hne
  obtain ⟨A, B, ho, hx, hp, hy, hs⟩ := mem_nhds_prod_iff'.mp hw
  let V := B ∩ Ioi 0
  have hv : IsOpen V := hp.inter isOpen_Ioi
  have htv : t ∈ V := ⟨hy, ht⟩
  have hu : ∀ᶠ z in 𝓝 x, z ∈ A ∧ τ z ∈ V ∧ AnalyticAt ℝ τ z ∧
      AnalyticAt ℝ (fun z => flow D F (z, τ z)) z := by
    have hc : Tendsto τ (𝓝 x) (𝓝 t) := hτ ▸ ha.continuousAt.tendsto
    exact (ho.eventually_mem hx).and ((hc.eventually (hv.eventually_mem htv)).and
      (ha.eventually_analyticAt.and hb.eventually_analyticAt))
  obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.mp (hu.and hm)
  refine ⟨τ, U, V, hUo, hxU, hv, htv, inter_subset_right, hτ, he,
    fun z h => (hU z h).1.2.2.1, fun z h => (hU z h).1.2.2.2, ?_⟩
  intro z h
  obtain ⟨⟨ha, hv, _⟩, hr, hz⟩ := hU z h
  exact ⟨hv, hr, hz, fun s h => hs (show (z, s) ∈ A ×ˢ B from ⟨ha, h.1⟩)⟩

end CQL.AnalyticFlow
