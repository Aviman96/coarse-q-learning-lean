module

public import CQL.ScoreCompletion.Experiment
public import CQL.ScoreBoundaries.Robust
import Mathlib.Tactic.NormNum

/-!
# Equality of the endpoint bounds permits efficient learning

December 24, lines 6595–6604, physical page 112. In this example both
conditional welfare and the actual realized prefix mean tend almost surely
to the common benchmark. Thus no positive gap as in (F.12) is forced.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology
namespace CQL.ScoreCompletion
open ConflictingMenus ConflictingMenus.Label ScoreBoundaries OnlineWelfare

theorem interval_limits (s : Label) :
    Tendsto (fun k => Metric.infDist (schedule k s)
      (Icc (payoffMin boundary s) (payoffMax boundary s))) atTop (𝓝 0) := by
  have hz : (0 : ℝ) ∈ Icc (payoffMin boundary s) (payoffMax boundary s) := by
    rw [extrema.1, extrema.2]
    cases s <;> norm_num [heights]
  exact squeeze_zero (fun _ => Metric.infDist_nonneg)
    (fun _ => Metric.infDist_le_dist_of_mem hz)
    (tendsto_iff_dist_tendsto_zero.mp (tendsto_pi_nhds.mp scores_zero s))

theorem welfare_limit : Tendsto (fun k => welfare boundary (policy k)) atTop (𝓝 (1/2)) := by
  rw [← boundary_oracle.attained]
  exact ((continuous_welfare boundary).tendsto _).comp limit_policy

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The conditional welfare limit controls the realized calendar average
via the martingale difference law. Both conclusions use the same event. -/
theorem online_limits (X : Process boundary P) (h : ∀ k x, X.profile k x = policy k) :
    ∀ᵐ x ∂P,
      Tendsto (fun k => P[X.reward k | X.H k] x) atTop (𝓝 (1/2)) ∧
      Tendsto (prefixMean (fun j => X.reward j x)) atTop (𝓝 (1/2)) := by
  filter_upwards [ae_all_iff.mpr X.conditionalReward,
    Probability.onlineInnovation_strongLaw X.H X.reward X.rewardNext X.memLp X.second]
    with x hr hd
  have hm : Tendsto (fun k => P[X.reward k | X.H k] x) atTop (𝓝 (1/2)) :=
    welfare_limit.congr fun k => by rw [hr k, h]
  refine ⟨hm,?_⟩
  have ht := hm.cesaro.add hd.2
  rw [add_zero] at ht
  refine ht.congr' (.of_forall fun n => ?_)
  simp only [Pi.sub_apply, Finset.sum_sub_distrib, prefixMean, div_eq_inv_mul, mul_sub,
    add_sub_cancel]

/-- The example violates the proposed persistent-loss conclusion for
*every* positive candidate gap. The realized part alone suffices. -/
theorem no_persistent_loss (X : Process boundary P) (h : ∀ k x, X.profile k x = policy k)
    {c : ℝ} (hc : 0 < c) : ¬ X.Bounds (coarseWelfare boundary - c) := by
  intro hb
  obtain ⟨x, ⟨_, hx⟩, _, hu⟩ := ((online_limits X h).and hb).exists
  rw [upperLimit, (EReal.tendsto_coe.mpr hx).limsup_eq, EReal.coe_le_coe_iff,
    boundary_oracle.coarse] at hu
  exact (sub_lt_self _ hc).not_ge hu

/-- All claims about the path, the box and the online witness refer to
the same two-menu tree. The first draw uses the uniform policy. -/
structure EqualityExample : Prop where
  payoffs : payoff0 boundary ac A = 0 ∧ payoff0 boundary ac C = 1 ∧
    payoff0 boundary bc B = 0 ∧ payoff0 boundary bc C = -1
  oracle : Oracle boundary.parameters (1/2)
  graph : ∀ s t, EfficientEdge oracleSelector s t ↔ (s = B ∧ t = C) ∨ (s = C ∧ t = A)
  no_cycles : ComparisonAcyclic (EfficientEdge oracleSelector)
  intervals : payoffMin boundary = heights (-1) ∧ payoffMax boundary = heights 1
  touching : payoffMax boundary B = payoffMin boundary A
  box : ∀ v, v ∈ payoffBox boundary ↔ v A = 0 ∧ v B = 0 ∧ v C ∈ Icc (-1 : ℝ) 1
  infeasible : ¬ ∃ v ∈ payoffBox boundary, IsStrictSelector support v oracleSelector
  start : schedule 0 = 0 ∧ ((0 : ℕ) : Sensitivity)^2 = 0 ∧ policy 0 = logitProfile support 0 0
  scores : ∀ k : ℕ, 1 ≤ k → schedule k A = -1/k ∧ schedule k C = 0 ∧ schedule k B = 1/k
  approach : Tendsto (fun k => Metric.infDist (schedule k) (payoffBox boundary)) atTop (𝓝 0)
  probabilities : ∀ w : Menu support,
    Tendsto (fun k => (policy k).val w (oracleSelector w).val) atTop (𝓝 1)
  expected : Tendsto (fun k => welfare boundary (policy k)) atTop (𝓝 (1/2))
  trial : ∃ X : Process boundary experiment,
    X.H = Randomizers.filtration ∧ X.secondBound = 1 ∧ X.DeterministicRewards ∧
    (∀ k x, X.score k x = schedule k ∧
      X.profile k x = logitProfile support ((k : Sensitivity)^2) (X.score k x)) ∧
    X.UsesLogit ∧ (∀ s, X.IntervalCalibrated s) ∧
    (∀ᵐ x ∂experiment,
      Tendsto (fun k => experiment[X.reward k | X.H k] x) atTop (𝓝 (1/2)) ∧
      Tendsto (prefixMean (fun j => X.reward j x)) atTop (𝓝 (1/2))) ∧
    ∀ c : ℝ, 0 < c → ¬ X.Bounds (coarseWelfare boundary - c)

/-- Extra.F.boundary, with the two online welfare conclusions of F.7
tested on an explicitly realized counterexample at equality. -/
theorem extra_boundary : EqualityExample := by
  obtain ⟨X,hF,hM,hd,h⟩ := scheduled_process
  have hp : ∀ k x, X.profile k x = policy k := fun k x => (h k x).2
  have hq (k : ℕ) (x : Streams) :
      X.profile k x = logitProfile support ((k : Sensitivity)^2) (X.score k x) := by
    rw [(h k x).1]
    exact hp k x
  refine ⟨boundary_payoffs, boundary_oracle, edges, acyclic, extrema, ?_, boundary_box,
    no_efficient_boundary, initial, fun _ _ => ⟨rfl,rfl,rfl⟩, calibrated, efficient_probabilities,
    welfare_limit, X,hF,hM,hd,fun k x => ⟨(h k x).1,hq k x⟩,?_,?_,online_limits X hp,
    fun _ hc => no_persistent_loss X hp hc⟩
  · rw [extrema.1, extrema.2]
    rfl
  · exact ⟨fun k _ => (k : Sensitivity)^2, fun _ => measurable_const, .of_forall fun x k => hq k x⟩
  · intro s
    exact .of_forall fun x => (interval_limits s).congr fun k => by rw [(h k x).1]

end CQL.ScoreCompletion
