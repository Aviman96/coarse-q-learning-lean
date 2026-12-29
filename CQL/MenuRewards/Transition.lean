module

public import CQL.MenuRewards.Mass
public import CQL.Probability.ObservedKernels

/-!
# The conditional experiment on the original labels

The formula sums only over representatives that can be drawn. Neither a
physical menu label nor the identity of the selected representative enters
the next observed history. No independence of counterfactual rewards occurs
in this conditional law.
-/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped ENNReal
namespace CQL.MenuRewards.Data
open Probability

variable {A S : Type*} [DecidableEq A] [Fintype A] [DecidableEq S] [Fintype S]
  [MeasurableSpace S] (D : Data A S)

/-- Draw the physical menu, choose the class, implement it uniformly and
draw its menu-specific reward conditional on those choices. -/
def experiment (β : Sensitivity) (v : Valuation S) : Measure (Observation S) :=
  ∑ p, ∑ s : S, ∑ a ∈ representatives D.label p s,
    ENNReal.ofReal (D.mass p * logit β v (p.val.image D.label) s *
      (1 / ((representatives D.label p s).card : ℝ))) •
      (D.law p a).map (fun r => (p.val.image D.label,s,r))

theorem experiment_apply (β : Sensitivity) (v : Valuation S)
    {B : Set (Observation S)} (hB : MeasurableSet B) :
    D.experiment β v B = ∑ p, ∑ s : S, ∑ a ∈ representatives D.label p s,
      ENNReal.ofReal (D.mass p * logit β v (p.val.image D.label) s *
        (1 / ((representatives D.label p s).card : ℝ))) *
        D.law p a ((fun r => (p.val.image D.label,s,r)) ⁻¹' B) := by
  have h (p : PhysicalMenu A) (s : S) :
      Measurable (fun r : ℝ => (p.val.image D.label,s,r)) := by fun_prop
  simp [experiment,sum_apply,smul_apply,smul_eq_mul,Measure.map_apply (h _ _) hB]

theorem experiment_eq (β : Sensitivity) (v : Valuation S) :
    D.experiment β v = reducedStep D.model D.rewards β v := by
  let : MeasurableSpace (Arm A) := ⊤
  symm
  rw [← map_physicalStep_observe]
  ext B hB
  rw [Measure.map_apply (measurable_observe D.model) hB,
    physicalStep_apply D.model D.rewards _ _ (measurable_observe D.model hB),
    D.experiment_apply _ _ hB]
  refine (D.sum_lift _ ?_).trans (Finset.sum_congr rfl fun p _ => ?_)
  · intro q hq
    simp [show D.model.mass q = 0 from hq]
  · refine Finset.sum_congr rfl fun s _ => ?_
    rw [D.sum_row]
    refine Finset.sum_congr rfl fun a ha => ?_
    change _ * D.rewards.law (p,a)
      ((fun r => ((liftMenu p).val.image D.model.classOf,s,r)) ⁻¹' B) = _
    rw [D.menu_eq,D.rewards_eq p (Finset.mem_filter.mp ha).1,D.uniform p s ha,
      show D.model.mass (liftMenu p) = D.mass p from D.weight_lift p]

theorem measurable_experiment (β : Sensitivity) : Measurable (D.experiment β) := by
  rw [show D.experiment β = reducedStep D.model D.rewards β from funext (D.experiment_eq β)]
  exact measurable_reducedStep D.model D.rewards β

end CQL.MenuRewards.Data
