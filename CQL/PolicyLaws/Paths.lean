module

public import CQL.PolicyLaws.Update

/-!
# Measurable cylinders of the entire reward and valuation sequences
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
namespace CQL.Prominence.PolicyLaw
open Probability

def rewardAtom : Set (ℕ → ℝ) := {y | y 0 = 3}
def learningAtom : Set (ℕ → Valuation State) := {z | z 1 0 = 3/2}

theorem rewardAtom_measurable : MeasurableSet rewardAtom :=
  (measurable_pi_apply (X := fun _ : ℕ => ℝ) 0) (measurableSet_singleton 3)

theorem learningAtom_measurable : MeasurableSet learningAtom := by
  have h : Measurable (fun z : ℕ → Valuation State => z 1 0) :=
    (measurable_pi_apply (X := fun _ : State => ℝ) 0).comp
      (measurable_pi_apply (X := fun _ : ℕ => Valuation State) 1)
  exact h (measurableSet_singleton (3/2))

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {X : Draws Ω ProductArm State} {p : Rule 3}

def rewardLaw (X : Draws Ω ProductArm State) (P : Measure Ω) :=
  P.map (fun x k => reward X k x)

def learningLaw (X : Draws Ω ProductArm State) (P : Measure Ω) :=
  P.map (fun x k => pathValue X weights start k x)

theorem learningMeasurable (h : Samples p X P) :
    Measurable (fun x k => pathValue X weights start k x) := by
  unfold Samples at h
  refine measurable_pi_iff.mpr fun k => ?_
  have e : pathValue X weights start k =
      valueAtHistory weights start ∘ past (observed (physical p) X) k := by
    funext x
    rw [Function.comp_apply,valueAtHistory_past]
    rfl
  rw [e]
  exact (measurable_valueAtHistory weights start k).comp (measurable_past h.observedMeasurable k)

variable [IsProbabilityMeasure P]

/-- The one-dimensional marginals use the first observed reward and the
first updated brand valuation. The consumer need not see the product state. -/
theorem first_atoms (h : Samples p X P) :
    (P.map (reward X 0)).real {3} = brandProbability p 0 ∧
    (P.map (fun x => pathValue X weights start 1 x 0)).real {3/2} = brandProbability p 0 := by
  have hr : Measurable (reward X 0) := by
    unfold Samples at h
    exact h.rewardMeasurable 0
  have hv : Measurable (fun x => pathValue X weights start 1 x 0) :=
    (measurable_pi_apply (X := fun _ : State => ℝ) 0).comp
      (measurable_pi_iff.mp (learningMeasurable h) 1)
  rw [← first_probability h]
  constructor
  · rw [Measure.real, Measure.map_apply hr (measurableSet_singleton _)]
    exact congrArg ENNReal.toReal (measure_congr ((identifies h).mono fun _ e => e.1))
  · rw [Measure.real, Measure.map_apply hv (measurableSet_singleton _)]
    exact congrArg ENNReal.toReal (measure_congr ((identifies h).mono fun _ e => e.2))

theorem cylinder_probabilities (h : Samples p X P) :
    (rewardLaw X P).real rewardAtom = brandProbability p 0 ∧
    (learningLaw X P).real learningAtom = brandProbability p 0 := by
  have hm : Measurable (fun x k => reward X k x) := by
    unfold Samples at h
    exact measurable_pi_iff.mpr h.rewardMeasurable
  rw [← first_probability h]
  constructor
  · rw [rewardLaw,Measure.real,Measure.map_apply hm rewardAtom_measurable]
    exact congrArg ENNReal.toReal (measure_congr ((identifies h).mono fun _ e => e.1))
  · rw [learningLaw,Measure.real,Measure.map_apply (learningMeasurable h) learningAtom_measurable]
    exact congrArg ENNReal.toReal (measure_congr ((identifies h).mono fun _ e => e.2))

end CQL.Prominence.PolicyLaw
