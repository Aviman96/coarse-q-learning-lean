module

public import CQL.Welfare.PathBounds
public import CQL.Welfare.Sharpness
public import CQL.Probability.AdaptiveMoments
public import Mathlib.Probability.Process.Filtration
public import Mathlib.Data.EReal.Operations
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Pre-menu information and the online welfare experiment

Appendix F, lines 3972–4005 and 4165–4204, and main Proposition 4. Each period
starts after the learner's private randomization and before the independent menu.
The three conditional laws describe the individual menu, class and reward draws.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace CQL.OnlineWelfare

variable {Ω S : Type*} [Fintype S] [DecidableEq S]

/-- Indicator of a single outcome of a finite observation, as a real random variable. -/
def atom {I : Type*} [DecidableEq I] (Y : Ω → I) (i : I) (x : Ω) : ℝ :=
  if Y x = i then 1 else 0

/-- Add one observed finite label, with its discrete sigma algebra. -/
abbrev afterDraw {I : Type*} (F : MeasurableSpace Ω) (Y : Ω → I) : MeasurableSpace Ω :=
  F ⊔ MeasurableSpace.comap Y ⊤

/-- A genuinely sequential realization of a learner on a finite reduced tree. -/
structure Process (T : ReducedTree S) [mΩ : MeasurableSpace Ω] (P : Measure Ω) where
  H : Filtration ℕ mΩ
  menu : ℕ → Ω → Menu T.support
  choice : ℕ → Ω → S
  reward : ℕ → Ω → ℝ
  score : ℕ → Ω → Valuation S
  profile : ℕ → Ω → ChoiceProfile T.support
  scoreKnown : ∀ k s, Measurable[H k] (fun x => score k x s)
  profileKnown : ∀ k w s, Measurable[H k] (fun x => (profile k x).val w s)
  menuNext : ∀ k, @Measurable Ω _ (H (k + 1)) ⊤ (menu k)
  choiceNext : ∀ k, @Measurable Ω _ (H (k + 1)) ⊤ (choice k)
  rewardNext : ∀ k, Measurable[H (k + 1)] (reward k)
  menuLaw : ∀ k w, P[atom (menu k) w | H k] =ᵐ[P] fun _ => T.parameters.mass w
  choiceLaw : ∀ k s, P[atom (choice k) s | afterDraw (H k) (menu k)] =ᵐ[P]
    fun x => (profile k x).val (menu k x) s
  rewardMean : ∀ k, P[reward k | afterDraw (afterDraw (H k) (menu k)) (choice k)] =ᵐ[P]
    fun x => payoff0 T (menu k x).val (choice k x)
  memLp : ∀ k, MemLp (reward k) 2 P
  secondBound : ℝ
  second : ∀ k, ∀ᵐ x ∂P, P[fun y => reward k y ^ 2 | H k] x ≤ secondBound

/-- The first `K` periods have dates `0,...,K-1`. -/
def prefixMean (f : ℕ → ℝ) (K : ℕ) : ℝ := (∑ j ∈ Finset.range K, f j) / K

/-- The extended-real limsup gives the usual value on unbounded sequences as well. -/
def upperLimit (f : ℕ → ℝ) : EReal := limsup (fun n => (f n : EReal)) atTop

variable {mΩ : MeasurableSpace Ω} {T : ReducedTree S} {P : Measure Ω}

namespace Process

variable (X : Process T P)

/-- Both source inequalities hold on a single full-measure event. -/
def Bounds (c : ℝ) : Prop :=
  ∀ᵐ x ∂P, upperLimit (fun k => P[X.reward k | X.H k] x) ≤ c ∧
    upperLimit (fun K => prefixMean (fun j => X.reward j x) K) ≤ c

/-- Distance of one coordinate from its own feasible class payoff interval vanishes. -/
def IntervalCalibrated (s : S) : Prop :=
  ∀ᵐ x ∂P, Tendsto (fun k => Metric.infDist (X.score k x s)
    (Set.Icc (payoffMin T s) (payoffMax T s))) atTop (𝓝 0)

/-- One coordinate is calibrated to its stated constant payoff. -/
def CalibratedAt (s : S) (c : ℝ) : Prop :=
  ∀ᵐ x ∂P, Tendsto (fun k => X.score k x s) atTop (𝓝 c)

/-- A possibly different, privately randomized nonnegative real sensitivity in each period. -/
def UsesLogit : Prop :=
  ∃ β : ℕ → Ω → Sensitivity, (∀ k, Measurable[X.H k] (β k)) ∧
    ∀ᵐ x ∂P, ∀ k, X.profile k x = logitProfile T.support (β k x) (X.score k x)

/-- A random binary function is known before the menu in the point-evaluation sigma algebra.
The realized row probabilities are also known before the menu by `profileKnown`. -/
def RuleKnown (Q : ℕ → Ω → CommonMonotoneBinaryRule) : Prop :=
  ∀ k z, Measurable[X.H k] (fun x => (Q k x).prob z)

/-- One binary rule for every witnessing row in each period. Other rows are unrestricted. -/
def UsesPathBinary {b : Selector T.support} {d : ℕ} (p : EfficientPath b d) : Prop :=
  ∃ Q : ℕ → Ω → CommonMonotoneBinaryRule, X.RuleKnown Q ∧
    (∀ i, (p.menu i).val = {p.node i.castSucc, p.node i.succ}) ∧
    ∀ᵐ x ∂P, ∀ k i, (X.profile k x).val (p.menu i) (p.node i.succ) =
      (Q k x).prob (X.score k x (p.node i.succ), X.score k x (p.node i.castSucc))

/-- One binary rule across *all* two-class menus of this decision tree. -/
def UsesCommonBinary : Prop :=
  ∃ Q : ℕ → Ω → CommonMonotoneBinaryRule, X.RuleKnown Q ∧
    ∀ᵐ x ∂P, ∀ k (w : Menu T.support) (s t : S), s ≠ t → w.val = {s, t} →
      (X.profile k x).val w s = (Q k x).prob (X.score k x s, X.score k x t)

/-- Every actual observation of this particular class gives the stated reward. -/
def ConstantObservations (s : S) (c : ℝ) : Prop :=
  ∀ᵐ x ∂P, ∀ k, X.choice k x = s → X.reward k x = c

/-- On deterministic decision trees the realized reward is its actual available cell's payoff. -/
def DeterministicRewards : Prop :=
  ∀ᵐ x ∂P, ∀ k, X.reward k x = payoff0 T (X.menu k x).val (X.choice k x)

end Process
end CQL.OnlineWelfare
