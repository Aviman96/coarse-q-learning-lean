module

public import CQL.PeriodRegion.Invariant

/-!
# Nearby trajectories meet the same local section

This uses the original time of a given segment. Positive and negative
durations are both allowed. Only a neighborhood of its initial point
is considered.
-/

@[expose] public section
noncomputable section
namespace CQL.PeriodRegion
open Set Filter AnalyticFlow
open scoped Topology
variable {γ : ℝ → Plane} {F : Plane → Plane} {D : Set Plane}
  {x y : Plane} {t u : ℝ} {L : ℝ → Plane}

theorem axis_hit (hD : IsOpen D) (hF : AnalyticOnNhd ℝ F D)
    (h : Reaches D F x t y) (ha : TransverseAxis F y L u) :
    ∃ σ r : Plane → ℝ, σ x = t ∧ r x = u ∧ ContinuousAt σ x ∧ ContinuousAt r x ∧
      ∀ᶠ z in 𝓝 x, Reaches D F z (σ z) (L (r z)) := by
  rcases ha with ⟨rfl,rfl,hv⟩ | ⟨rfl,rfl,hv⟩
  · let g (z : Plane) := z.2 - y.2
    have hg : AnalyticAt ℝ g y := analyticAt_snd.fun_sub analyticAt_const
    have hd : fderiv ℝ g y = ContinuousLinearMap.snd ℝ ℝ ℝ :=
      (hasFDerivAt_snd.sub_const y.2).fderiv
    obtain ⟨σ,hs,hσ,he,hc,hr,_⟩ := analytic_hit hD hF h hg (sub_self _) (by rw [hd]; exact hv)
    refine ⟨σ,fun z => (flow D F (z,σ z)).1,hs,congrArg Prod.fst he,hσ.continuousAt,
      hc.continuousAt.fst,?_⟩
    filter_upwards [hr] with z hz
    have hh := hz.1
    have hy : (flow D F (z,σ z)).2 = y.2 := sub_eq_zero.mp hz.2
    exact (show flow D F (z,σ z) = ((flow D F (z,σ z)).1,y.2) from Prod.ext rfl hy) ▸ hh
  · let g (z : Plane) := z.1 - y.1
    have hg : AnalyticAt ℝ g y := analyticAt_fst.fun_sub analyticAt_const
    have hd : fderiv ℝ g y = ContinuousLinearMap.fst ℝ ℝ ℝ :=
      (hasFDerivAt_fst.sub_const y.1).fderiv
    obtain ⟨σ,hs,hσ,he,hc,hr,_⟩ := analytic_hit hD hF h hg (sub_self _) (by rw [hd]; exact hv)
    refine ⟨σ,fun z => (flow D F (z,σ z)).2,hs,congrArg Prod.snd he,hσ.continuousAt,
      hc.continuousAt.snd,?_⟩
    filter_upwards [hr] with z hz
    have hh := hz.1
    have hy : (flow D F (z,σ z)).1 = y.1 := sub_eq_zero.mp hz.2
    exact (show flow D F (z,σ z) = (y.1,(flow D F (z,σ z)).2) from Prod.ext hy rfl) ▸ hh

theorem Section.meet (S : Section D F γ)
    (hD : IsOpen D) (hF : AnalyticOnNhd ℝ F D) (h : Entire D F γ)
    (hx : x ∈ range γ) {Q : ℝ → Prop} (hq : ∀ᶠ r in 𝓝 S.u, Q r) :
    ∀ᶠ z in 𝓝 x, ∃ t r, Q r ∧ Reaches D F z t (S.line r) := by
  obtain ⟨s,rfl⟩ := hx
  obtain ⟨σ,r,_,hr,_,hc,he⟩ := axis_hit hD hF (h.segment s 0) S.axis
  have ht := hc.tendsto
  rw [hr] at ht
  filter_upwards [he,ht.eventually hq] with z hz hq'
  exact ⟨σ z,r z,hq',hz⟩

end CQL.PeriodRegion
