module

public import CQL.Quotient.Trajectories
public import CQL.Math.CompactPathLimits

/-!
# Exact identification of the normalized limit set

December 24, E.5, p. 102, lines 5768–5773. The A coordinate converges
to the fixed payoff along the entire trajectory. This identifies the
limit set with the lift of the two-gap limit set, preserving every
period and all phases of a periodic orbit.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology

namespace CQL.Cycling.Robust.Θ

variable (θ : Θ) {β : Sensitivity} {v : ℝ → Valuation Classes}

theorem gap_limit_iff (hv : IsNormalizedTrajectoryOn θ.tree β v (Ici 0)) (g : ℝ × ℝ) :
    g ∈ realTimeLimits (gaps ∘ v) ↔ fromGaps θ.u g ∈ realTimeLimits v := by
  constructor
  · rintro ⟨t,ht,hg⟩
    have hc := (continuous_fromGaps.tendsto (θ.u,g)).comp
      (((θ.first_tendsto hv).comp ht).prodMk_nhds hg)
    exact ⟨t,ht,by simpa only [Function.comp_def, fromGaps_gaps] using hc⟩
  · rintro ⟨t,ht,hg⟩
    have hc := (gaps.continuous.tendsto _).comp hg
    rw [gaps_fromGaps] at hc
    exact ⟨t,ht,hc⟩

theorem limit_eq_gap_image (hv : IsNormalizedTrajectoryOn θ.tree β v (Ici 0)) :
    realTimeLimits v = fromGaps θ.u '' realTimeLimits (gaps ∘ v) := by
  apply Subset.antisymm
  · rintro V ⟨t,ht,hV⟩
    have ha : V 0 = θ.u :=
      tendsto_nhds_unique (tendsto_pi_nhds.mp hV 0) ((θ.first_tendsto hv).comp ht)
    exact ⟨gaps V, ⟨t,ht,(gaps.continuous.tendsto V).comp hV⟩, by rw [← ha, fromGaps_gaps]⟩
  · rintro _ ⟨g,hg,rfl⟩
    exact (θ.gap_limit_iff hv g).mp hg

theorem gap_limit_history (hv : IsNormalizedTrajectoryOn θ.tree β v (Ici 0))
    {g : ℝ × ℝ} (hg : g ∈ realTimeLimits (gaps ∘ v)) :
    ∃ γ : ℝ → ℝ × ℝ, IsIntegralCurveOn γ (fun _ => θ.gapField β) (Ici 0) ∧
      γ 1 = g ∧ MapsTo γ (Ici 0) (realTimeLimits (gaps ∘ v)) := by
  have K := hv.isNormalizedChainSet
  obtain ⟨W,hW,he⟩ : fromGaps θ.u g ∈ normalizedFlow θ.tree β 1 '' realTimeLimits v := by
    rw [K.invariant 1 zero_le_one]
    exact (θ.gap_limit_iff hv g).mp hg
  refine ⟨_, ((θ.normalized_iff_gap β _ _).mp (normalizedFlow_trajectory θ.tree β W)).1,
    by simp only [Function.comp_apply, he, gaps_fromGaps], ?_⟩
  intro t ht
  obtain ⟨s,hs,h⟩ := K.flow_mem hW ht
  exact ⟨s,hs,(gaps.continuous.tendsto _).comp h⟩

theorem lift_gap_periodic_limit (hv : IsNormalizedTrajectoryOn θ.tree β v (Ici 0))
    {γ : ℝ → ℝ × ℝ} {T : ℝ}
    (hγ : IsIntegralCurveOn γ (fun _ => θ.gapField β) univ)
    (hp : Function.Periodic γ T) (hne : ∃ t s, γ t ≠ γ s)
    (he : realTimeLimits (gaps ∘ v) = range γ) :
    IsNormalizedTrajectoryOn θ.tree β (fromGaps θ.u ∘ γ) univ ∧
    Function.Periodic (fromGaps θ.u ∘ γ) T ∧
    (∃ t s, fromGaps θ.u (γ t) ≠ fromGaps θ.u (γ s)) ∧
    realTimeLimits v = range (fromGaps θ.u ∘ γ) := by
  obtain ⟨t,s,hts⟩ := hne
  refine ⟨θ.lift_gap_fixed hγ, fun x => congrArg (fromGaps θ.u) (hp x),
    ⟨t,s,fun h => hts (by simpa only [gaps_fromGaps] using congrArg gaps h)⟩, ?_⟩
  rw [θ.limit_eq_gap_image hv, he, range_comp]

end CQL.Cycling.Robust.Θ
