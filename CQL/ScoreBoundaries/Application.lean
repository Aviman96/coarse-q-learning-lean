module

public import CQL.ScoreBoundaries.Schedule
public import CQL.ScoreBoundaries.Realization
public import CQL.ScoreBoundaries.Selection
public import CQL.ScoreBoundaries.Robust
public import CQL.Welfare.MixedPhysical
public import CQL.Welfare.IllustrationPhysical
import Mathlib.Tactic.NormNum

/-!
# Two competitive menus and a distinct feedback experiment

The standard harmonic paths are covered by `Mixed.learning` and
`Illustration.learning`. The experiment below changes only the assessment
of C after observations have been obtained in both menus. Its almost-sure
limit is taken separately at each fixed sensitivity.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology
namespace CQL.ScoreBoundaries
open ConflictingMenus ConflictingMenus.Label OnlineWelfare

theorem standard_dynamics (β : Sensitivity) :
    ∀ T ∈ ({Mixed.tree, illustration.tree} : Set (ReducedTree Label)),
      (∃! v, IsSVE T β v) ∧ ∀ v, IsSVE T β v →
        GloballyAsymptoticallyStable univ (IsNormalizedTrajectoryOn T β) v ∧
        GloballyAsymptoticallyStable (jointStateDomain Label) (IsJointTrajectoryOn T β)
          (v, propensity T β v) := by
  rintro T (rfl | h)
  · obtain ⟨c,hc,_⟩ := Mixed.equilibrium β
    exact ⟨⟨Mixed.scores c,(hc _).2 rfl,fun y hy => (hc y).1 hy⟩,fun v hv =>
      ⟨(Mixed.stability β v hv).1,(Mixed.stability β v hv).2.2.1⟩⟩
  · rw [Set.mem_singleton_iff] at h
    subst T
    obtain ⟨c,hc,_⟩ := Illustration.equilibrium β
    exact ⟨⟨illustration.scores c,(hc _).2 rfl,fun y hy => (hc y).1 hy⟩,fun v hv =>
      ⟨(Illustration.stability β v hv).1,(Illustration.stability β v hv).2.2.1⟩⟩

theorem two_regimes (m l : Sensitivity → Valuation Label)
    (hm : ∀ β, IsSVE Mixed.tree β (m β)) (hl : ∀ β, IsSVE illustration.tree β (l β)) :
    (∀ β, 0 < payoffCrowdingCovariance Mixed.tree β (m β) C A) ∧
    Tendsto (fun β => m β C) atTop (𝓝 (2/3)) ∧
    Tendsto (fun β => logit β (m β) ac C) atTop (𝓝 1) ∧
    Tendsto (fun β => logit β (m β) bc C) atTop (𝓝 (1/2)) ∧
    Tendsto (fun β => welfare Mixed.tree (logitProfile support β (m β))) atTop (𝓝 (2/3)) ∧
    coarseWelfare Mixed.tree = 5/6 ∧
    Tendsto (fun β => l β C) atTop (𝓝 0) ∧
    IsStrictVE illustration.tree (illustration.scores 0) ∧
    Tendsto (fun β => logitProfile support β (l β)) atTop (𝓝 (pureProfile outsideSelector)) ∧
    Tendsto (fun β => welfare illustration.tree (logitProfile support β (l β)))
      atTop (𝓝 (1/2)) ∧ coarseWelfare illustration.tree = 7/10 := by
  obtain ⟨hc,ha,hb,hw,ho⟩ := Mixed.selected_limits hm
  obtain ⟨hv,hs,_,_,_,_,hp,hw',ho',_⟩ := Illustration.limiting_policy l hl
  exact ⟨fun β => Mixed.positive_covariance β _,hc,ha,hb,hw,ho,tendsto_pi_nhds.mp hv C,
    hs,hp,hw',ho'⟩

theorem reweighted_experiment (κ : Prior Label) (v : Valuation Label) :
    (∀ β : Sensitivity, ∃ X : Process Mixed.tree experiment, Reweights X β κ v ∧
      ∀ᵐ x ∂experiment,
        (∀ k, ‖X.score k x‖ ≤ ‖v‖ + 1) ∧
        (∀ w : Menu support, ∀ s ∈ w.val,
          Tendsto (fun n => ((dates X w s n x).card : ℝ)) atTop atTop) ∧
        Tendsto (fun k => X.score k x) atTop (𝓝 (Mixed.scores (5/8))) ∧
        Tendsto (fun k => X.profile k x) atTop (𝓝 (logitProfile support β (Mixed.scores (5/8)))) ∧
        Tendsto (prefixMean (fun j => X.reward j x)) atTop
          (𝓝 (welfare Mixed.tree (logitProfile support β (Mixed.scores (5/8)))))) ∧
    IsStrictSelector support (Mixed.scores (5/8)) oracleSelector ∧
    Tendsto (fun β => logitProfile support β (Mixed.scores (5/8))) atTop
      (𝓝 (pureProfile oracleSelector)) ∧
    Tendsto (fun β => welfare Mixed.tree (logitProfile support β (Mixed.scores (5/8)))) atTop
      (𝓝 (coarseWelfare Mixed.tree)) := by
  refine ⟨?_,?_,Mixed.weighted_policy.1,?_⟩
  · intro β
    obtain ⟨X,h⟩ := exists_process β κ v
    refine ⟨X,h,?_⟩
    filter_upwards [h.bounded,h.samples,h.scores,h.choice,h.realized] with x hb hs hv hp hw
    exact ⟨hb,hs,hv,hp,hw⟩
  · rw [efficient_iff]
    norm_num [Mixed.scores]
  · rw [Mixed.coarseWelfare_eq]
    exact Mixed.weighted_policy.2

end CQL.ScoreBoundaries
