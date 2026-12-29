module

public import CQL.PolicyLaws.Example
public import CQL.Prominence.PhysicalOutcomes
public import CQL.Probability.ObservedProcess
public import CQL.Examples.CycleAttainmentSampling
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Realizing both policies with identical consumer primitives

Take the same priors and valuation for each physical experiment, including
the rival and the outside option. Use deterministic arm rewards throughout.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
namespace CQL.Prominence.PolicyLaw
open Probability Cycling.Robust.Attainment.Sampling

abbrev ProductArm := Physical.Alternative 3
abbrev State := Fin 3

def weights : Prior State := ⟨fun _ => 1,fun _ => one_pos⟩
def start : Valuation State := fullVal market 0

def physical (p : Rule 3) : ObjectiveModel ProductArm State :=
  Physical.market market p (uniformKernel Physical.classOf)

def rewards : RewardLaws ProductArm where
  law a := Measure.dirac (Physical.utility market a)
  probability _ := by infer_instance

theorem moments (p : Rule 3) : RewardMoments (physical p) rewards 49 := by
  refine ⟨fun _ => integrable_dirac (by simp),fun a => ?_,fun _ => integral_dirac _ _⟩
  change (∫ r : ℝ, r^2 ∂Measure.dirac (Physical.utility market a)) ≤ 49
  rw [integral_dirac]
  rcases a with i | i <;> fin_cases i <;> norm_num [Physical.utility,market]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {X : Draws Ω ProductArm State} {p : Rule 3}

def Samples (p : Rule 3) (X : Draws Ω ProductArm State) (P : Measure Ω) : Prop :=
  ObjectiveSampling (physical p) rewards X P 0 weights start

theorem realize (p : Rule 3) :
    ∃ X : Draws (Space ProductArm) ProductArm State, Samples p X (law ProductArm) := by
  let : MeasurableSingletonClass ProductArm :=
    ⟨fun _ => measurableSet_sum_iff.mpr ⟨MeasurableSet.of_discrete,MeasurableSet.of_discrete⟩⟩
  exact exists_sampling (physical p) rewards 0 weights start

theorem first_observation (h : Samples p X P) :
    ∀ᵐ x ∂P, X.choice 0 x = Physical.classOf (X.arm 0 x) ∧
      reward X 0 x = Physical.utility market (X.arm 0 x) := by
  unfold Samples at h
  have hh (a : ProductArm) : X.potential 0 a =ᵐ[P] fun _ => Physical.utility market a :=
    HasLaw.ae_eq_of_dirac (h.potentialLaw 0 a)
  filter_upwards [h.supportedArm,ae_all_iff.mpr hh] with x hx he
  exact ⟨(Finset.mem_filter.mp (hx 0)).2.symm,he _⟩

end CQL.Prominence.PolicyLaw
