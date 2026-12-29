module

public import CQL.ScoreCompletion.Equality
public import CQL.ScoreCompletion.Obstruction
public import CQL.ScoreBoundaries.Application
import Mathlib.Tactic.NormNum

/-!
# The complete two-menu welfare comparison

December 24, lines 1253–1308, physical pages 31–32. The unrestricted
benchmark is followed by two distinct learning cases. Each almost-sure
harmonic limit is taken in calendar time at a fixed sensitivity. The
subsequent limits of the selected policies use the full sensitivity filter.
The equality example following F.7 is exported as `extra_boundary`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology
namespace CQL.ScoreCompletion
open ConflictingMenus ConflictingMenus.Label ScoreBoundaries OnlineWelfare Probability

universe u

local instance : MeasurableSpace Alternative := ⊤
local instance : MeasurableSpace Label := ⊤

/-- The two physical models are tested separately, with arbitrary positive
prior counts, initial valuations and admissible within-class implementation. -/
def HarmonicLimits : Prop :=
  ∀ (K : WithinClassKernel classOf) {Ω : Type u} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Draws Ω Alternative Label}
    {β : Sensitivity} {κ : Prior Label} {v₀ : Valuation Label},
    (ObjectiveSampling (Mixed.objective K) Mixed.laws X P β κ v₀ →
      ∃ c : ℝ, (∀ v, IsSVE Mixed.tree β v ↔ v = Mixed.scores c) ∧
        ∀ᵐ x ∂P,
          let D := Mixed.objective K
          let v := Mixed.scores c ∘ Mixed.labels K
          Tendsto (jointObservationState D X κ v₀ x) atTop (𝓝 (v, propensity D.reducedTree β v)) ∧
          Tendsto (CQL.realizedWelfare (fun k => reward X k x)) atTop
            (𝓝 (welfare Mixed.tree (logitProfile support β (Mixed.scores c))))) ∧
    (ObjectiveSampling (illustration.objective K) Illustration.laws X P β κ v₀ →
      ∃ c : ℝ, (∀ v, IsSVE illustration.tree β v ↔ v = illustration.scores c) ∧
        ∀ᵐ x ∂P,
          let D := illustration.objective K
          let v := illustration.scores c ∘ illustration.activeEquiv K
          Tendsto (jointObservationState D X κ v₀ x) atTop (𝓝 (v, propensity D.reducedTree β v)) ∧
          Tendsto (CQL.realizedWelfare (fun k => reward X k x)) atTop
            (𝓝 (welfare illustration.tree (logitProfile support β (illustration.scores c)))))

theorem harmonic_limits : HarmonicLimits.{u} := by
  intro K Ω _ P _ X β κ v₀
  exact ⟨Mixed.learning K, Illustration.learning K⟩

/-- The modified experiment learns from actual observations in both rows.
The inner almost-sure limit belongs to the fixed finite sensitivity. -/
def Reweighting : Prop :=
  ∀ (κ : Prior Label) (v : Valuation Label),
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
      (𝓝 (coarseWelfare Mixed.tree))

/-- The benchmark, the two CQL regimes, the feedback experiment and the
impossibility result for general common monotone rules. -/
structure WelfareFamily : Prop where
  payoffs : ∀ b : ℝ,
    payoff0 (table b) ac A = 3/5 ∧ payoff0 (table b) ac C = 1 ∧
    payoff0 (table b) bc B = b ∧ payoff0 (table b) bc C = 0
  benchmark : ∀ b : ℝ, 0 < b → Oracle (table b).parameters ((1+b)/2)
  cases : table (2/3) = Mixed.tree ∧ table (2/5) = illustration.tree
  dynamics : ∀ β : Sensitivity, ∀ T ∈ ({Mixed.tree, illustration.tree} : Set (ReducedTree Label)),
    (∃! v, IsSVE T β v) ∧ ∀ v, IsSVE T β v →
      GloballyAsymptoticallyStable univ (IsNormalizedTrajectoryOn T β) v ∧
      GloballyAsymptoticallyStable (jointStateDomain Label) (IsJointTrajectoryOn T β)
        (v, propensity T β v)
  learning : HarmonicLimits.{u}
  feedback : selectionMass Mixed.tree (pureProfile oracleSelector) C = 1/2 ∧
    profileRewardMass Mixed.tree (pureProfile oracleSelector) C /
      selectionMass Mixed.tree (pureProfile oracleSelector) C = 1 ∧
    ∀ w : Menu support, (oracleSelector w).val = C → payoff0 Mixed.tree w.val C = 1
  crowding : ∀ β v, 0 < payoffCrowdingCovariance Mixed.tree β v C A
  mixing : ∀ q : ℝ, 0 ≤ q → (1 / (1 + q) = 2/3 ↔ q = 1/2)
  mixed : ∀ {v : Sensitivity → Valuation Label}, (∀ β, IsSVE Mixed.tree β (v β)) →
    Tendsto (fun β => v β C) atTop (𝓝 (2/3)) ∧
    Tendsto (fun β => logit β (v β) ac C) atTop (𝓝 1) ∧
    Tendsto (fun β => logit β (v β) bc C) atTop (𝓝 (1/2)) ∧
    Tendsto (fun β => welfare Mixed.tree (logitProfile support β (v β))) atTop (𝓝 (2/3)) ∧
    coarseWelfare Mixed.tree = 5/6
  weights : (5/8 * 1 + 3/8 * 0 : ℝ) = 5/8 ∧ (3/5 : ℝ) < 5/8 ∧ (5/8 : ℝ) < 2/3
  recovery : Reweighting
  observations : ∀ {v : Sensitivity → Valuation Label}, (∀ β, IsSVE illustration.tree β (v β)) →
    (∀ β, 0 < propensity illustration.tree β (v β) C) ∧
    Tendsto (fun β => propensity illustration.tree β (v β) C) atTop (𝓝 0) ∧
    Tendsto (fun β => conditionalWeight illustration.tree β (v β) C menuAC) atTop (𝓝 0) ∧
    Tendsto (fun β => conditionalWeight illustration.tree β (v β) C menuBC) atTop (𝓝 1)
  strict : ∀ v : Sensitivity → Valuation Label, (∀ β, IsSVE illustration.tree β (v β)) →
    let p := illustration.scores 0
    let q := pureProfile outsideSelector
    Tendsto v atTop (𝓝 p) ∧ IsStrictVE illustration.tree p ∧ IsStrictSelector support p outsideSelector ∧
    IsVE illustration.tree p q ∧ (outsideSelector menuAC).val = A ∧ (outsideSelector menuBC).val = B ∧
    Tendsto (fun β => logitProfile support β (v β)) atTop (𝓝 q) ∧
    Tendsto (fun β => welfare illustration.tree (logitProfile support β (v β))) atTop (𝓝 (1/2)) ∧
    coarseWelfare illustration.tree = 7/10 ∧ (1/2 : ℝ) < 7/10
  conflict : ∀ c : ℝ, ¬ IsStrictSelector support (illustration.scores c) oracleSelector
  ceiling : ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : Process illustration.tree P), X.UsesCommonBinary ∨ X.UsesLogit → EndpointConditions X →
    (∀ᵐ x ∂P, ∀ᶠ k in atTop, X.score k x B < X.score k x A ∧
      (X.profile k x).val menuAC C ≤ (X.profile k x).val menuBC C) ∧
    X.Bounds (1/2) ∧ (1/2 : ℝ) < 7/10 ∧ coarseWelfare illustration.tree = 7/10
  impossible : ¬ ∃ R : LearningRule.{u}, R.TotalOnDeterministic ∧ R.Admissible ∧ R.GuaranteesCoarse
  robust : ∃ U : Set (Parameters support), IsOpen U ∧ illustration.tree.parameters ∈ U ∧
    ∀ p ∈ U, PositiveGap.{u} p

/-- Main.welfare_family, including Proposition 6 and the perturbation paragraph. -/
theorem welfare_family : WelfareFamily.{u} where
  payoffs := table_payoffs
  benchmark := family_oracle
  cases := table_cases
  dynamics := standard_dynamics
  learning := harmonic_limits
  feedback := oracle_observations
  crowding := Mixed.positive_covariance
  mixing := indifference
  mixed := Mixed.selected_limits
  weights := by norm_num
  recovery := reweighted_experiment
  observations := rare_observations
  strict := Illustration.limiting_policy
  conflict := Mixed.low_no_strict
  ceiling := calibrated_ceiling
  impossible := no_universal_calibrated_rule
  robust := open_obstruction

end CQL.ScoreCompletion
