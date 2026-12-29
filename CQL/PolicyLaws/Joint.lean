module

public import CQL.PolicyLaws.Paths
public import CQL.Probability.HarmonicInterpolation
public import CQL.Probability.VisitMartingale
import Mathlib.Tactic.NormNum

/-!
# Full histories and retained joint learning paths

Both rules have three active classes. The original H, C, O labels identify
the two retained state spaces. Each path includes all valuations and the
actual frequencies with the retained prior. Measurable projections recover
the reward sequence from observations and the valuations from joint states.
-/

@[expose] public section
noncomputable section

open MeasureTheory
namespace CQL.Prominence.PolicyLaw
open Probability

theorem interior : 0 < frequency initial ∧ frequency initial < 1 ∧
    0 < frequency sparse ∧ frequency sparse < 1 := by
  norm_num [frequency, initial, sparse, mean, Fin.sum_univ_three]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {X : Draws Ω ProductArm State} {p : Rule 3}

def observationLaw (p : Rule 3) (X : Draws Ω ProductArm State) (P : Measure Ω) :=
  P.map (fun x k => observed (physical p) X k x)

theorem reward_projection (h : Samples p X P) :
    (observationLaw p X P).map (fun z k => (z k).2.2) = rewardLaw X P := by
  unfold Samples at h
  have hm : Measurable (fun z : ℕ → Observation State => fun k => (z k).2.2) :=
    measurable_pi_iff.mpr fun k => (measurable_pi_apply k).snd.snd
  rw [observationLaw, Measure.map_map hm (measurable_pi_iff.mpr h.observedMeasurable)]
  rfl

def jointPath (p : Rule 3) (hp : frequency p < 1) (X : Draws Ω ProductArm State)
    (x : Ω) (k : ℕ) : Valuation State × Valuation State :=
  let e := (Physical.fullEquiv market p (uniformKernel Physical.classOf) hp).symm
  let z := jointObservationState (physical p) X weights start x k
  (z.1 ∘ e, z.2 ∘ e)

def jointLaw (p : Rule 3) (hp : frequency p < 1) (X : Draws Ω ProductArm State) (P : Measure Ω) :=
  P.map (jointPath p hp X)

theorem jointMeasurable (hp : frequency p < 1) (h : Samples p X P) :
    Measurable (jointPath p hp X) := by
  refine measurable_pi_iff.mpr fun k => ?_
  have hv := measurable_pi_iff.mp (learningMeasurable h) k
  unfold Samples at h
  refine hv.prodMk (measurable_pi_iff.mpr fun s => ?_)
  have hc := measurable_visitsBefore_of_past X.choice s k fun j _ => h.classMeasurable j
  exact (measurable_const.add ((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp hc)).div_const _

theorem learning_projection (hp : frequency p < 1) (h : Samples p X P) :
    (jointLaw p hp X P).map (fun z k => (z k).1) = learningLaw X P := by
  have hm : Measurable (fun z : ℕ → Valuation State × Valuation State => fun k => (z k).1) :=
    measurable_pi_iff.mpr fun k => (measurable_pi_apply k).fst
  rw [jointLaw, Measure.map_map hm (jointMeasurable hp h)]
  rfl

end CQL.Prominence.PolicyLaw
