module

public import CQL.Welfare.OnlineSetting

/-!
# Own-observation weights and total online learning rules

Appendix F, equations (F.16)–(F.17), and the all-trees guarantee in main
Proposition 4. Weights can be revised with the history at each new date.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace CQL.OnlineWelfare

variable {Ω S : Type*} [Fintype S] [DecidableEq S]

/-- The prior and observation weights are finite and nonnegative. The first date
in `weight s k j` is the current evaluation date; the second is the observation date. -/
structure OwnWeights (S Ω : Type*) where
  prior : S → ℕ → Ω → ℝ
  weight : S → ℕ → ℕ → Ω → ℝ
  prior_nonneg : ∀ s k x, 0 ≤ prior s k x
  weight_nonneg : ∀ s k j x, j < k → 0 ≤ weight s k j x

variable {mΩ : MeasurableSpace Ω} {T : ReducedTree S} {P : Measure Ω}

namespace OwnWeights

variable (W : OwnWeights S Ω) (X : Process T P)

/-- The prefix excludes the current observation and uses only actual choices of `s`. -/
def visits (s : S) (k : ℕ) (x : Ω) : Finset ℕ :=
  (Finset.range k).filter (fun j => X.choice j x = s)

def denominator (s : S) (k : ℕ) (x : Ω) : ℝ :=
  W.prior s k x + ∑ j ∈ visits X s k x, W.weight s k j x

def numerator (s : S) (k : ℕ) (x : Ω) : ℝ :=
  W.prior s k x * X.score 0 x s + ∑ j ∈ visits X s k x, W.weight s k j x * X.reward j x

def priorShare (s : S) (k : ℕ) (x : Ω) : ℝ := W.prior s k x / W.denominator X s k x

/-- No score equation is imposed on a date with zero denominator. -/
def Represents (s : S) : Prop :=
  ∀ᵐ x ∂P, ∀ k, 0 < W.denominator X s k x →
    X.score k x s = W.numerator X s k x / W.denominator X s k x

/-- Exactly the two asymptotic conditions in (F.17), at one class. -/
def VanishingPrior (s : S) : Prop :=
  ∀ᵐ x ∂P, (∀ᶠ k in atTop, 0 < W.denominator X s k x) ∧
    Tendsto (fun k => W.priorShare X s k x) atTop (𝓝 0)

/-- Combining the weight equation with the two eventual conditions introduces no conditions
on the weights at other classes. Adapted weights are included; the algebra is pathwise. -/
def Aggregates (s : S) : Prop := W.Represents X s ∧ W.VanishingPrior X s

end OwnWeights

/-- A class's available payoff is constant throughout the deterministic decision tree. -/
def Homogeneous (T : ReducedTree S) (s : S) (c : ℝ) : Prop :=
  ∀ w : Menu T.support, s ∈ w.val → payoff0 T w.val s = c

/-- Main-text calibration of any class whose observations always give `c`. -/
def Process.ConstantPayoffCalibrated (X : Process T P) : Prop :=
  ∀ s c, X.ConstantObservations s c → X.CalibratedAt s c

/-- The portion of calibration used by the impossibility proof, limited to
structurally homogeneous classes whose actual observations equal that payoff. -/
def Process.CalibratesHomogeneous (X : Process T P) : Prop :=
  ∀ s c, Homogeneous T s c → X.ConstantObservations s c → X.CalibratedAt s c

theorem Process.ConstantPayoffCalibrated.homogeneous {X : Process T P}
    (h : X.ConstantPayoffCalibrated) : X.CalibratesHomogeneous := fun s c _ => h s c

universe v

/-- A realization supplies an actual probability space and process for this tree.
Different trees (or reward environments on a tree) can use different sample spaces. -/
structure Realization (T : ReducedTree S) where
  Sample : Type v
  space : MeasurableSpace Sample
  law : @Measure Sample space
  probability : @IsProbabilityMeasure Sample space law
  process : @Process Sample S _ _ T space law

/-- Realized reward reaches the coarse value along a subsequence almost surely. -/
def Realization.ReachesCoarse (run : Realization T) : Prop :=
  letI := run.space
  ∀ᵐ x ∂run.law, (coarseWelfare T : EReal) ≤
    upperLimit (fun K => prefixMean (fun j => run.process.reward j x) K)

/-- A rule is represented extensionally by its realizations. It may also have
noisy realizations with the same menu masses and conditional payoff table. -/
abbrev LearningRule := (S : Type) → [Fintype S] → [DecidableEq S] →
  (T : ReducedTree S) → Realization.{v, 0} T → Prop

namespace LearningRule

/-- A learner claiming a guarantee on every decision tree must in particular run
on each actually deterministic decision tree. This prevents a vacuous guarantee. -/
def TotalOnDeterministic (R : LearningRule.{v}) : Prop :=
  ∀ (S : Type) [Fintype S] [DecidableEq S] (T : ReducedTree S),
    ∃ run : Realization.{v, 0} T, R S T run ∧ run.process.DeterministicRewards

/-- The paper's pre-menu, common binary choice restrictions and constant-payoff calibration. -/
def Admissible (R : LearningRule.{v}) : Prop :=
  ∀ (S : Type) [Fintype S] [DecidableEq S] (T : ReducedTree S) (run : Realization.{v, 0} T),
    R S T run → run.process.UsesCommonBinary ∧ run.process.ConstantPayoffCalibrated

/-- Even attaining the coarse oracle along a subsequence almost surely would be a guarantee. -/
def GuaranteesCoarse (R : LearningRule.{v}) : Prop :=
  ∀ (S : Type) [Fintype S] [DecidableEq S] (T : ReducedTree S) (run : Realization.{v, 0} T),
    R S T run → run.ReachesCoarse

end LearningRule
end CQL.OnlineWelfare
