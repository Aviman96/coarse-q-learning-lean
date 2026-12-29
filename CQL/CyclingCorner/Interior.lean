module

public import CQL.CyclingCorner.Focus
import Mathlib.Tactic.Linarith

/-! # A common instability tail for the continuing interior solution -/

@[expose] public section
noncomputable section
namespace CQL.Cycling.Robust

open Set Filter
open scoped Topology
variable {θ : Θ} {β : Sensitivity} {p q : ℝ × ℝ} {V : Valuation Classes} {u η r : ℝ}
namespace Figure

open Metric
open scoped NNReal


structure InteriorAt (θ : Θ) (β : Sensitivity) (p : ℝ × ℝ) : Prop where
  inside : InnerSquare p
  fixed : target θ β p = p
  unstable : SourceInstability θ β (θ.values p)

theorem Matched.interior (h : Matched (u,(β:ℝ)⁻¹) p)
    (hβ : (40:ℝ) ≤ β) (hf : FocusBounds ((table u).focusMatrix p)) :
    InteriorAt (table u) β p := by
  have hb : 0 < (β:ℝ) := by linarith
  have he : shares β ((table u).values p) = p := h.fixed hb
  refine ⟨h.inside,he,(table u).source_instability (h.equilibrium hb) hβ ?_⟩
  rwa [he]

theorem inv_tail :
    Tendsto (fun β : Sensitivity => (β:ℝ)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (NNReal.tendsto_coe_atTop.2 (tendsto_id (α := Sensitivity)))

/-- The inverse-sensitivity chart is C¹ at the limiting parameters as well.
The interior branch can use one common threshold for all small perturbations. -/
theorem interior_branch :
    ∃ (P : ℝ × ℝ → ℝ × ℝ) (ε : ℝ) (b : Sensitivity), P 0 = half ∧
      0 < ε ∧ 0 < b ∧ ∀ u : ℝ, |u| < ε →
        (ContDiffAt ℝ 1 P (u,0) ∧ Matched (u,0) (P (u,0))) ∧
        Tendsto (fun β : Sensitivity => P (u,(β:ℝ)⁻¹)) atTop (𝓝 (P (u,0))) ∧
        ∀ β ≥ b, ContDiffAt ℝ 1 P (u,(β:ℝ)⁻¹) ∧
          InteriorAt (table u) β (P (u,(β:ℝ)⁻¹)) := by
  obtain ⟨P,hP,hE⟩ := continuation
  have ht : Tendsto P (𝓝 0) (𝓝 half) := hP ▸ hE.self_of_nhds.1.continuousAt.tendsto
  obtain ⟨ε,hε,hr⟩ := Metric.mem_nhds_iff.mp (hE.and (ht.eventually near_focus))
  have hk : ∀ᶠ β : Sensitivity in atTop, (40:ℝ) ≤ β ∧ |(β:ℝ)⁻¹| < ε :=
    ((NNReal.tendsto_coe_atTop.2 (tendsto_id (α := Sensitivity))).eventually
      (eventually_ge_atTop (40:ℝ))).and
      (inv_tail.abs.eventually_lt_const (by simpa using hε))
  obtain ⟨b,hb⟩ := eventually_atTop.1 hk
  have hb' : (0:ℝ) < b := lt_of_lt_of_le (by norm_num) (hb b le_rfl).1
  refine ⟨P,ε,b,hP,hε,NNReal.coe_pos.mp hb',?_⟩
  intro u hu
  have hm (t : ℝ) (ht : |t| < ε) : (u,t) ∈ ball (0:ℝ × ℝ) ε := by
    simpa [mem_ball,dist_zero_right,Prod.norm_def,Real.norm_eq_abs] using And.intro hu ht
  have h0 := (hr (hm 0 (by simpa using hε))).1
  refine ⟨h0,h0.1.continuousAt.tendsto.comp
    (tendsto_const_nhds.prodMk_nhds inv_tail),?_⟩
  intro β hβ
  obtain ⟨hb₁,hb₂⟩ := hb β hβ
  obtain ⟨⟨hc,hm'⟩,hf⟩ := hr (hm _ hb₂)
  exact ⟨hc,hm'.interior hb₁ (hf u)⟩

end Figure
end CQL.Cycling.Robust
