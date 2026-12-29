module

public import CQL.Core.ObjectiveReduction
public import CQL.Core.HarmonicIdentities
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.Probability.HasCondDistrib
public import Mathlib.Probability.Independence.Basic

/-!
# Objective and observed sampling

Main text §2.1–2.2 and Appendix A, lines 125–160 and 217–227
(physical PDF pages 5–8 and 48–49). A period first reveals its physical
menu, then its chosen class and implemented alternative, and last its realized
reward. Alice observes only its class menu, class and reward.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology

namespace CQL.Probability

variable {A S Ω Ω' E : Type*}

abbrev Observation (S : Type*) := Finset S × S × ℝ
abbrev ObjectiveObservation (A S : Type*) [DecidableEq A] := PhysicalMenu A × S × A × ℝ

/-- Chronological observed history strictly before period `k`. -/
def past (Y : ℕ → Ω → E) (k : ℕ) (x : Ω) : Fin k → E := fun t => Y t.val x

abbrev information [MeasurableSpace E] (Y : Ω → E) : MeasurableSpace Ω :=
  MeasurableSpace.comap Y inferInstance

abbrev historyInfo [MeasurableSpace E] (Y : ℕ → Ω → E) (k : ℕ) : MeasurableSpace Ω :=
  information (past Y k)

/-- Set integral characterization of the conditional law at a sigma algebra. -/
def HasStepLaw [MeasurableSpace Ω] [MeasurableSpace E] (P : Measure Ω)
    (m : MeasurableSpace Ω) (Z : Ω → E) (L : Ω → Measure E) : Prop :=
  ∀ B : Set E, MeasurableSet B →
    Measurable[m] (fun x => L x B) ∧
    ∀ H : Set Ω, MeasurableSet[m] H → P (H ∩ Z ⁻¹' B) = ∫⁻ x in H, L x B ∂P

variable [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]

structure RewardLaws (A : Type*) where
  law : A → Measure ℝ
  probability : ∀ a, IsProbabilityMeasure (law a)

structure RewardMoments (D : ObjectiveModel A S) (R : RewardLaws A) (M₂ : ℝ) : Prop where
  squareIntegrable : ∀ a, Integrable (fun r : ℝ => r ^ 2) (R.law a)
  secondMoment : ∀ a, (∫ r, r ^ 2 ∂R.law a) ≤ M₂
  mean : ∀ a, (∫ r : ℝ, r ∂R.law a) = D.mean a

variable (D : ObjectiveModel A S) (R : RewardLaws A) (M₂ : ℝ)

def rawMenuMass (w : Finset S) : ℝ :=
  ∑ p : PhysicalMenu A with p.val.image D.classOf = w, D.mass p

/-- Fixed measure on rewards at each incidence, given explicitly on the original labels.
The total formula assigns zero measure off the positive available incidences. -/
def mixture (w : Finset S) (s : S) : Measure ℝ :=
  ∑ p : PhysicalMenu A with p.val.image D.classOf = w,
    ENNReal.ofReal (D.mass p / rawMenuMass D w) •
      ∑ a ∈ representatives D.classOf p s, ENNReal.ofReal (D.implementation.weight p s a) • R.law a

def rawMean (w : Finset S) (s : S) : ℝ :=
  (∑ p : PhysicalMenu A with p.val.image D.classOf = w,
    D.mass p * physicalMean D.implementation D.mean p s) / rawMenuMass D w

def observe (z : ObjectiveObservation A S) : Observation S :=
  (z.1.val.image D.classOf, z.2.1, z.2.2.2)

variable [MeasurableSpace A] [MeasurableSpace S]

def physicalMenuLaw : Measure (PhysicalMenu A) :=
  ∑ p : PhysicalMenu A, ENNReal.ofReal (D.mass p) • Measure.dirac p

def classLaw (β : Sensitivity) (v : Valuation S) (w : Finset S) : Measure S :=
  ∑ s : S, ENNReal.ofReal (logit β v w s) • Measure.dirac s

def representativeLaw (p : PhysicalMenu A) (s : S) : Measure A :=
  ∑ a ∈ representatives D.classOf p s,
    ENNReal.ofReal (D.implementation.weight p s a) • Measure.dirac a

def reducedMenuLaw : Measure (Finset S) :=
  ∑ w : Finset S, ENNReal.ofReal (rawMenuMass D w) • Measure.dirac w

/-- Separate formulas for one objective period and one reduced period. -/
def physicalStep (β : Sensitivity) (v : Valuation S) : Measure (ObjectiveObservation A S) :=
  ∑ p : PhysicalMenu A, ∑ s : S, ∑ a ∈ representatives D.classOf p s,
    ENNReal.ofReal (D.mass p * logit β v (p.val.image D.classOf) s *
      D.implementation.weight p s a) • (R.law a).map (fun r => (p, s, a, r))

def reducedStep (β : Sensitivity) (v : Valuation S) : Measure (Observation S) :=
  ∑ w : Finset S, ∑ s : S, ENNReal.ofReal (rawMenuMass D w * logit β v w s) •
    (mixture D R w s).map (fun r => (w, s, r))

/-- The core recursion reads only the finite prefix. The values placed after that prefix
cannot enter the first `k` updates. -/
def valueAtHistory (κ : Prior S) (v₀ : Valuation S) {k : ℕ}
    (h : Fin k → Observation S) (s : S) : ℝ :=
  learningValuation κ v₀
    (fun j => if hj : j < k then (h ⟨j, hj⟩).2.1 else s)
    (fun j => if hj : j < k then (h ⟨j, hj⟩).2.2 else 0) k s

omit [Fintype S] [MeasurableSpace S] in
/-- Taking the first `k` actual observations in the history input recovers the accepted
pathwise recursion on its original infinite choice and reward sequences. -/
theorem valueAtHistory_past (κ : Prior S) (v₀ : Valuation S) (Y : ℕ → Ω → Observation S)
    (k : ℕ) (x : Ω) :
    valueAtHistory κ v₀ (past Y k x) =
      learningValuation κ v₀ (fun j => (Y j x).2.1) (fun j => (Y j x).2.2) k := by
  funext s
  unfold valueAtHistory
  rw [learningValuation_eq_sampleAverage, learningValuation_eq_sampleAverage]
  refine congrArg₂ (fun (a : ℝ) (n : ℕ) => (κ.val s * v₀ s + a) / (κ.val s + n)) ?_ ?_
  · apply Finset.sum_congr rfl
    intro j hj
    simp [visitIndicator, Finset.mem_range.mp hj, past]
  · unfold visitsBefore
    apply congrArg Finset.card
    apply Finset.filter_congr
    intro j hj
    simp [Finset.mem_range.mp hj, past]

/-- Objective primitives, including potential rewards on every arm. -/
structure Draws (Ω A S : Type*) [DecidableEq A] where
  menu : ℕ → Ω → PhysicalMenu A
  choice : ℕ → Ω → S
  arm : ℕ → Ω → A
  potential : ℕ → A → Ω → ℝ

variable (X : Draws Ω A S)

def reward (k : ℕ) (x : Ω) := X.potential k (X.arm k x) x

def physical (k : ℕ) (x : Ω) : ObjectiveObservation A S :=
  (X.menu k x, X.choice k x, X.arm k x, reward X k x)

def observed (k : ℕ) (x : Ω) : Observation S := observe D (physical X k x)

abbrev beforeMenu (k : ℕ) := historyInfo (physical X) k
abbrev afterMenu (k : ℕ) := beforeMenu X k ⊔ information (X.menu k)
abbrev afterClass (k : ℕ) := afterMenu X k ⊔ information (X.choice k)
abbrev beforeReward (k : ℕ) := afterClass X k ⊔ information (X.arm k)

variable [mΩ : MeasurableSpace Ω] (P : Measure Ω)
variable (β : Sensitivity) (κ : Prior S) (v₀ : Valuation S)

/-- Exogenous primitive draws and fresh randomizations. The last condition expresses that
the random choices made before observing the reward reveal no current arm outcome. -/
structure ObjectiveSampling : Prop where
  classDiscrete : MeasurableSingletonClass S
  armDiscrete : MeasurableSingletonClass A
  menuMeasurable : ∀ k, Measurable (X.menu k)
  classMeasurable : ∀ k, Measurable (X.choice k)
  armMeasurable : ∀ k, Measurable (X.arm k)
  potentialMeasurable : ∀ k a, Measurable (X.potential k a)
  potentialLaw : ∀ k a, HasLaw (X.potential k a) (R.law a) P
  independentPotentials : iIndepFun (fun j : ℕ × A => X.potential j.1 j.2) P
  independentMenus : iIndepFun X.menu P
  menusIndependentOfPotentials : IndepFun (fun x k => X.menu k x)
    (fun x (j : ℕ × A) => X.potential j.1 j.2 x) P
  drawMenu : ∀ k, HasStepLaw P (beforeMenu X k) (X.menu k) (fun _ => physicalMenuLaw D)
  drawClass : ∀ k, HasStepLaw P (afterMenu X k) (X.choice k)
    (fun x => classLaw β (valueAtHistory κ v₀ (past (observed D X) k x))
      ((X.menu k x).val.image D.classOf))
  implement : ∀ k, HasStepLaw P (afterClass X k) (X.arm k)
    (fun x => representativeLaw D (X.menu k x) (X.choice k x))
  freshReward : ∀ k a, Indep (information (X.potential k a)) (beforeReward X k) P

variable (Y : ℕ → Ω → Observation S)

/-- The reduced mechanism draws a menu, a class conditional on it, and a reward from
the incidence mixture. Its state uses the same harmonic recursion. -/
structure ReducedSampling : Prop where
  measurable : ∀ k, Measurable (Y k)
  drawMenu : ∀ k, HasStepLaw P (historyInfo Y k) (fun x => (Y k x).1)
    (fun _ => reducedMenuLaw D)
  drawClass : ∀ k, HasStepLaw P (historyInfo Y k ⊔ information (fun x => (Y k x).1))
    (fun x => (Y k x).2.1)
    (fun x => classLaw β (valueAtHistory κ v₀ (past Y k x)) (Y k x).1)
  drawReward : ∀ k, HasStepLaw P
    (historyInfo Y k ⊔ information (fun x => ((Y k x).1, (Y k x).2.1)))
    (fun x => (Y k x).2.2) (fun x => mixture D R (Y k x).1 (Y k x).2.1)


end CQL.Probability
