module

public import CQL.Avoidance.Expanding
public import CQL.Probability.StableSelection
public import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# The physical sufficient process

This is the actual pre-menu state and its common-gain innovation.
Only active classes enter. The calendar maximal estimate is applied
on the full physical history before the first term.
-/

@[expose] public section
noncomputable section
namespace CQL.Avoidance
open Set Filter Isolation MeasureTheory ProbabilityTheory Probability Metric
open scoped Topology RealInnerProductSpace
variable {A S Ω : Type*} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
    [MeasurableSpace A] [MeasurableSpace S] [mΩ : MeasurableSpace Ω]
    {D : ObjectiveModel A S} {R : RewardLaws A} {X : Draws Ω A S} {P : Measure Ω}
    [IsProbabilityMeasure P] {β : Sensitivity} {κ : Prior S} {v₀ : Valuation S} {M₂ : ℝ}

abbrev Pair (I : Type*) := Valuation I × Valuation I

def physicalState (D : ObjectiveModel A S) (X : Draws Ω A S) (κ : Prior S)
    (v₀ : Valuation S) (n : ℕ) (ω : Ω) : Pair D.ActiveClass :=
  jointToSufficient (jointObservationState D X κ v₀ ω n)

def noise (D : ObjectiveModel A S) (X : Draws Ω A S) (β : Sensitivity) (κ : Prior S)
    (v₀ : Valuation S) (n : ℕ) (ω : Ω) : Pair D.ActiveClass :=
  (fun s => choiceInnovation D X β κ v₀ s n ω,fun s => rewardInnovation D X β κ v₀ s n ω)

variable (h : ObjectiveSampling D R X P β κ v₀) (hm : RewardMoments D R M₂)

omit [MeasurableSpace A] [MeasurableSpace S] mΩ in
theorem observed_step (L : Obs (Pair D.ActiveClass)) (ω : Ω) (n : ℕ) :
    L (cumulativeInnovation D X β κ v₀ ω (n+1) - cumulativeInnovation D X β κ v₀ ω n) =
      (commonGain (retainedPrior D κ) n : ℂ) * L (noise D X β κ v₀ n ω) := by
  rw [cumulativeInnovation, Finset.sum_range_succ,cumulativeInnovation,
    add_sub_cancel_left, map_smul]
  rfl

include h
omit [IsProbabilityMeasure P] in
theorem state_known (n : ℕ) :
    Measurable[h.filtration n] (physicalState D X κ v₀ n) :=
  contDiff_jointToSufficient.continuous.measurable.comp (h.jointState_measurable n)

include hm
theorem noise_known (n : ℕ) :
    Measurable[h.filtration (n+1)] (noise D X β κ v₀ n) :=
  Measurable.prodMk (@Measurable.of_eval Ω D.ActiveClass (fun _ => ℝ) (h.filtration (n+1)) _ _ fun i => (h.choiceInnovation_moments n i).1)
    (@Measurable.of_eval Ω D.ActiveClass (fun _ => ℝ) (h.filtration (n+1)) _ _ fun i => (h.rewardInnovation_moments hm n i).1)

theorem noise_moment (n : ℕ) : MemLp (noise D X β κ v₀ n) 2 P :=
  memLp_prod_iff.mpr ⟨memLp_pi_iff.mpr fun i => (h.choiceInnovation_moments n i).2.1,
    memLp_pi_iff.mpr fun i => (h.rewardInnovation_moments hm n i).2.1⟩

theorem physical_maximal : Maximal P h.filtration (retainedPrior D κ)
    (cumulativeInnovation D X β κ v₀) (1+M₂) :=
  fun n _ hU _ hε => h.cumulativeInnovation_tail_le hm n hU hε

end CQL.Avoidance
