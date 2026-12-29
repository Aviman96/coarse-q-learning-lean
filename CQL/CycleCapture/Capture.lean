module

public import CQL.CycleCapture.Relabel
public import CQL.CycleCapture.Hopf
public import CQL.CycleCapture.Entry

/-!
# Exact positive capture in the two physical descriptions

The cluster set in the active classes is transported to the three printed
labels. The second equality uses compact containment on a set of full
probability. The event of both equalities is measurable on the whole space.
-/

@[expose] public section
noncomputable section
namespace CQL.Capture
open Set Filter MeasureTheory Probability Metric
open scoped Topology
variable {A S Ω : Type*} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
  [MeasurableSpace A] [MeasurableSpace S] [mΩ : MeasurableSpace Ω]
  {D : ObjectiveModel A S} {R : RewardLaws A} {X : Draws Ω A S} {P : Measure Ω}
  [IsProbabilityMeasure P] {β : Sensitivity} {κ : Prior S} {v₀ : Valuation S} {M₂ : ℝ}
  {p : Valuation D.ActiveClass × Valuation D.ActiveClass}
  {γ : ℝ → Valuation D.ActiveClass × Valuation D.ActiveClass}
  {V : Set (Valuation D.ActiveClass × Valuation D.ActiveClass)} {τ : ℝ}
open TableRelabel Cycling Cycling.Hopf
variable {e : D.ActiveClass ≃ Classes} {q : ℝ → Pair}

theorem active_capture (rel : TableRelabel D.reducedTree baseTree e)
    (hc : AttractingCycle β q τ) (h : ObjectiveSampling D R X P β κ v₀)
    (hm : RewardMoments D R M₂) :
    0 < P {x | subsequentialLimits (jointObservationState D X κ v₀ x) =
      range (state e.symm ∘ sufficientToJoint ∘ planePoint ∘ q)} := by
  obtain ⟨W,hW⟩ := hopf_basin hc
  have hw := hW.relabel rel.symm
  rw [← range_comp] at hw
  obtain ⟨r,hr⟩ := phase_profile rel hc 0
  exact positive h hm hw (rel.symm.complete_trajectory hc.joint_curve)
    hc.cycle.positive (hc.joint_period.comp _) ⟨0,rfl⟩ r hr

/-- Equality in physical time with the specific cycle in both coordinates. -/
def hits (q : ℝ → Pair) (y : ℕ → State) : Prop :=
  subsequentialLimits y = range (sufficientToJoint ∘ planePoint ∘ q) ∧
  subsequentialLimits (jointToSufficient ∘ y) = range (planePoint ∘ q)

theorem exact_capture (rel : TableRelabel D.reducedTree baseTree e)
    (hc : AttractingCycle β q τ) (h : ObjectiveSampling D R X P β κ v₀)
    (hm : RewardMoments D R M₂) :
    let E := {x | hits q (state e ∘ jointObservationState D X κ v₀ x)}
    MeasurableSet E ∧ 0 < P E := by
  let z := jointObservationState D X κ v₀
  let y (x : Ω) := state e ∘ z x
  have hf := state_continuous e
  have hg := contDiff_jointToSufficient (S := Classes) |>.continuous
  have he : jointToSufficient '' range (sufficientToJoint ∘ planePoint ∘ q) =
      range (planePoint ∘ q) := by rw [← range_comp,orbit_statistic hc]
  constructor
  · have hy (n : ℕ) : Measurable fun x => y x n :=
      hf.measurable.comp ((h.jointState_measurable n).mono (h.beforeMenu_le n) le_rfl)
    obtain ⟨W,hW⟩ := hopf_basin hc
    have hs := hW.target.image hg
    rw [he] at hs
    exact (measurable_exact hW.target.isClosed hy).inter (measurable_exact
      (z := fun x => jointToSufficient ∘ y x) hs.isClosed
      (fun n => hg.measurable.comp (hy n)))
  · refine (active_capture rel hc h hm).trans_le (measure_mono_ae ?_)
    filter_upwards [h.compact_joint_path hm] with x hx
    obtain ⟨K,hK,_,_,hz⟩ := hx
    intro heq
    change subsequentialLimits (z x) = range _ at heq
    have hj : subsequentialLimits (y x) = range (sufficientToJoint ∘ planePoint ∘ q) := by
      unfold y
      rw [relabeled_subsequences,heq,← range_comp]
      apply congrArg range
      funext s
      exact state_left e.symm _
    refine ⟨hj,?_⟩
    have hy (n : ℕ) : y x n ∈ state e '' K := mem_image_of_mem _ (hz n)
    exact (Robust.continuous_grid_limits (hK.image hf) hy hg).trans
      ((congrArg (jointToSufficient '' ·) hj).trans he)

end CQL.Capture
