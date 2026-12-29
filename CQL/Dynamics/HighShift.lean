module

public import CQL.Dynamics.CovarianceSelection
public import CQL.Equilibrium.HighShiftMixing
public import CQL.Equilibrium.SingletonPositiveLimits

/-!
# High singleton shifts at the revised cutoff

24 December, Main Theorem 5, Appendix D.4, and the monotone-menu
specialization in D.5. The common bound is computed from the baseline tree.
The stochastic statement is exported by CQL.Probability.HighShift.
-/

@[expose] public section
noncomputable section

open Set Filter Topology
namespace CQL.HighSingleton

variable {S : Type*} [Fintype S] [DecidableEq S] (T : ReducedTree S)

/-- D.4. The same branch supports the two stability statements and converges
in valuation and in the whole choice profile. Every member of a single
competitive menu has positive limiting share and minimum valuation. -/
theorem highShift_selection (h : Assumptions T) {z : ℝ} (hz : highShiftCutoff T h < z) :
    ∃ (path : Sensitivity → Valuation S) (v : Valuation S) (q : ChoiceProfile T.support),
      (∀ β, (∀ u, IsSVE (shift T z) β u ↔ u = path β) ∧
        GloballyAsymptoticallyStable univ (IsNormalizedTrajectoryOn (shift T z) β) (path β) ∧
        GloballyAsymptoticallyStable (jointStateDomain S) (IsJointTrajectoryOn (shift T z) β)
          (path β, propensity (shift T z) β (path β))) ∧
      Tendsto path atTop (𝓝 v) ∧ Tendsto (fun β => logitProfile T.support β (path β)) atTop (𝓝 q) ∧
      IsVE (shift T z) v q ∧ ∃ ω : Menu T.support, 2 ≤ ω.val.card ∧
        ∀ s ∈ ω.val, (∀ r, v s ≤ v r) ∧ 0 < q.val ω s := by
  have hc := (covarianceCutoff_le_highShiftCutoff T h).trans_lt hz
  obtain ⟨path, v, q, hu, hv, hq, hve, _⟩ := selected_of_covariance T h hc
  refine ⟨path, v, q, fun β => ?_, hv, hq, hve,
    minimum_menu_of_limit T h ((mixingCutoff_le_highShiftCutoff T h).trans_lt hz) hve hv hq⟩
  obtain ⟨⟨p, hp, _, ⟨_, hn⟩, _, _, hj⟩, _⟩ := (covarianceOnBox T h hc β).correctiveDynamics
  rw [(hu β p).mp hp] at hn hj
  exact ⟨hu β, hn, hj⟩

/-- Main Theorem 5 with one nonnegative threshold before both z and β. -/
theorem highShift_main (h : Assumptions T) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z > B,
      ∃ (path : Sensitivity → Valuation S) (v : Valuation S) (q : ChoiceProfile T.support),
        (∀ β, (∀ u, IsSVE (shift T z) β u ↔ u = path β) ∧
          GloballyAsymptoticallyStable (jointStateDomain S) (IsJointTrajectoryOn (shift T z) β)
            (path β, propensity (shift T z) β (path β))) ∧
        Tendsto path atTop (𝓝 v) ∧ Tendsto (fun β => logitProfile T.support β (path β)) atTop (𝓝 q) ∧
        IsVE (shift T z) v q ∧ ∃ ω : Menu T.support, 2 ≤ ω.val.card ∧
          ∀ s ∈ ω.val, (∀ r, v s ≤ v r) ∧ 0 < q.val ω s := by
  refine ⟨highShiftCutoff T h, le_max_left _ _, fun z hz => ?_⟩
  obtain ⟨path, v, q, hf, hl⟩ := highShift_selection T h hz
  exact ⟨path, v, q, fun β => ⟨(hf β).1, (hf β).2.2⟩, hl⟩

/-- D.5 under the inclusion-monotonicity and equal-singleton-mass assumptions.
This uses the revised threshold, without the November tie condition. -/
theorem highShift_monotone_limit (h : Assumptions T) {m z : ℝ} (full : MonotoneMenus T m)
    (hz : max (highShiftCutoff T h) (2 * magnitude T / m^2) < z) :
    ∃ (path : Sensitivity → Valuation S) (v : Valuation S) (q : ChoiceProfile T.support),
      (∀ β u, IsSVE (shift T z) β u ↔ u = path β) ∧ Tendsto path atTop (𝓝 v) ∧
      Tendsto (fun β => logitProfile T.support β (path β)) atTop (𝓝 q) ∧
      IsVE (shift T z) v q ∧ (∀ i j, v i = v j) ∧ ∀ ω s, s ∈ ω.val → 0 < q.val ω s := by
  obtain ⟨hc, hg⟩ := max_lt_iff.mp hz
  obtain ⟨path, v, q, hu, hv, hq, he, b, u, hb, hs, hv', hq'⟩ :=
    selected_of_covariance T h ((covarianceCutoff_le_highShiftCutoff T h).trans_lt hc)
  exact ⟨path, v, q, hu, hv, hq, he, all_equal T h full hg he,
    cluster_positive T h full hg hb hs hv' hq'⟩

end CQL.HighSingleton
