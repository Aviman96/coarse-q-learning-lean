module

public import CQL.ComponentGeometry.Degree

/-!
# Stability on an isolating ball

December 24, lines 2901–2906. Both the center and the nearby tree may
have singular equilibria. Use the local certificate at the center and
the open-set degree at the nearby tree with a common regular target.
-/

@[expose] public section
noncomputable section
namespace CQL.ComponentGeometry
open Set Filter Metric Degree Regularity Regularity.Continuation
open scoped Topology
variable {S : Type*} [Fintype S] [DecidableEq S]
  {T : ReducedTree S} {β : Sensitivity} {p : Valuation S} {r : ℝ}

/-- Positive lower bound on the boundary of each isolating ball.
The same bound works throughout its outer half. -/
theorem isolation_margin (hr : 0 < r) (ha : Alone (Regularity.residual T β) p r) :
    ∃ δ > 0, ∀ v, r / 2 ≤ dist v p → dist v p ≤ r →
      δ ≤ ‖Regularity.residual T β v‖ :=
  (ha.free (half_pos hr)).separation (admissible T β).smooth.continuous

/-- At every joint choice near the reference point the boundary stays
clear and the sum over all zeros in this fixed ball is unchanged. -/
theorem joint_ball_degree (hr : 0 < r) (ha : Alone (Regularity.residual T β) p r) :
    ∀ᶠ y : Point T.support in 𝓝 (T.parameters,β),
      Disjoint (sveSet (tree y) y.2) (frontier (ball p r)) ∧
        degreeOn (tree y) y.2 (ball p r) = equilibriumIndex T β p := by
  obtain ⟨δ,hδ,hd⟩ := isolation_margin hr ha
  obtain ⟨ε,hε,he⟩ := index_certificate (admissible T β) hr ha
  have hc := family_close (H := fun y : Point T.support => Regularity.residual (tree y) y.2)
    public_continuity (T.parameters,β) p r (lt_min hδ (half_pos hε))
  filter_upwards [hc] with y hy
  have hfree : Disjoint (sveSet (tree y) y.2) (frontier (ball p r)) := by
    refine disjoint_left.mpr fun v hv hf => ?_
    have hdist := mem_sphere.mp (frontier_ball_subset_sphere hf)
    have hzero : Regularity.residual (tree y) y.2 v = 0 := sub_eq_zero.mpr hv
    have hh := (lt_min_iff.mp (hy v (mem_closedBall.mpr hdist.le))).1
    rw [hzero,zero_sub,norm_neg] at hh
    exact hh.not_ge (hd v ((half_lt_self hr).le.trans hdist.ge) hdist.le)
  refine ⟨hfree,?_⟩
  have hdeg := degreeOn_correct (tree y) y.2 hfree
  obtain ⟨η,hη,ht⟩ := hdeg.2
  obtain ⟨b,hb,hg⟩ := hdeg.1 _ (lt_min hη (half_pos hε))
  obtain ⟨hb₁,hb₂⟩ := lt_min_iff.mp hb
  refine (ht b hb₁ hg).symm.trans (he hg ?_)
  intro v hv
  rw [shifted,sub_right_comm]
  exact (norm_sub_le _ _).trans_lt
    ((add_lt_add (lt_min_iff.mp (hy v hv)).2 hb₂).trans_eq (add_halves ε))

/-- On any isolating ball the finite sum and regular-target degree
agree with the original local index, including at a singular root. -/
theorem isolating_degree (hr : 0 < r) (ha : Alone (Regularity.residual T β) p r) :
    degreeOn T β (ball p r) = equilibriumIndex T β p ∧
    HasDegree (Regularity.residual T β) (ball p r) (equilibriumIndex T β p) := by
  obtain ⟨hf,he⟩ := (joint_ball_degree hr ha).self_of_nhds
  exact ⟨he,he ▸ degreeOn_correct T β hf⟩

theorem ball_degree (hr : 0 < r) (ha : Alone (Regularity.residual T β) p r) :
    ∀ᶠ γ in 𝓝 β, degreeOn T γ (ball p r) = equilibriumIndex T β p := by
  have hc : Continuous (fun γ : Sensitivity => (T.parameters,γ)) :=
    continuous_const.prodMk continuous_id
  exact ((hc.tendsto β).eventually (joint_ball_degree hr ha)).mono fun _ h => h.2

theorem of_degree_ne_zero {U : Set (Valuation S)} (hd : degreeOn T β U ≠ 0) :
    ∃ v ∈ U, IsSVE T β v := by
  by_contra! h
  exact hd (degreeOn_empty T β fun p hp hu => h p hu hp)

/-- Every sufficiently small ball has a positive boundary margin and
retains a zero under all small admissible changes of masses, payoffs and
sensitivity. The nearby root need not be regular or have a fixed label. -/
theorem joint_persistence (hi : equilibriumIndex T β p ≠ 0) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), Alone (Regularity.residual T β) p r ∧
      (∃ δ > 0, ∀ v ∈ sphere p r, δ ≤ ‖Regularity.residual T β v‖) ∧
      ∀ᶠ y : Point T.support in 𝓝 (T.parameters,β),
        degreeOn (tree y) y.2 (ball p r) = equilibriumIndex T β p ∧
        ∃ v ∈ ball p r, IsSVE (tree y) y.2 v := by
  filter_upwards [self_mem_nhdsWithin,
    index_small (admissible T β) (Degree.finite T β) p] with r hr h
  have hpos : 0 < r := hr
  obtain ⟨δ,hδ,hd⟩ := isolation_margin hpos h.1
  refine ⟨h.1,⟨δ,hδ,fun v hv => ?_⟩,?_⟩
  · have hh := mem_sphere.mp hv
    exact hd v ((half_lt_self hpos).le.trans hh.ge) hh.le
  filter_upwards [joint_ball_degree hpos h.1] with y hy
  exact ⟨hy.2,of_degree_ne_zero (hy.2.trans_ne hi)⟩

end CQL.ComponentGeometry
