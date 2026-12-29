module

public import CQL.CycleCapture.Capture
public import CQL.Monodromy.Result
public import CQL.StochasticCycle.Persistent
public import CQL.JointCycle.Centered
public import CQL.Examples.CyclingUniqueness
public import CQL.Examples.CyclingJointSpectrum

/-!
# E.1 with the same Hopf family in the deterministic and stochastic assertions

Physical capture is quantified over all sampling laws on all realizations
of the reduced table. The periodic image in the almost sure conclusion
may depend on the sample path.
-/

@[expose] public section
noncomputable section
namespace CQL.Capture
open Set Filter Metric Cycling Cycling.Hopf
open scoped Topology
variable {β : Sensitivity} {q : ℝ → Pair} {τ : ℝ}
open MeasureTheory Probability Cycling.Robust Cycling.Monodromy
universe a i w

def PhysicalCapture (β : Sensitivity) (q : ℝ → Pair) : Prop :=
  ∀ {A : Type a} {I : Type i} [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
    [MeasurableSpace A] [MeasurableSpace I] {Ω : Type w} [MeasurableSpace Ω]
    {D : ObjectiveModel A I} {e : D.ActiveClass ≃ Classes} {R : RewardLaws A}
    {X : Draws Ω A I} {P : Measure Ω} [IsProbabilityMeasure P]
    {κ : Prior I} {v₀ : Valuation I} {M₂ : ℝ},
    TableRelabel D.reducedTree baseTree e →
    ObjectiveSampling D R X P β κ v₀ → RewardMoments D R M₂ →
    let E := {x | hits q (TableRelabel.state e ∘ jointObservationState D X κ v₀ x)}
    MeasurableSet E ∧ 0 < P E

theorem physical_capture (h : AttractingCycle β q τ) : PhysicalCapture.{a,i,w} β q := by
  intro A I _ _ _ _ _ _ Ω _ D e R X P _ κ v₀ M₂ rel hs hm
  exact exact_capture rel h hs hm

theorem centered_capture (h : AttractingCycle β q τ)
    {Ω : Type w} [MeasurableSpace Ω] (K : WithinClassKernel Objective.classOf)
    {R : RewardLaws Objective.Alternatives} {X : Draws Ω Objective.Alternatives Classes}
    {P : Measure Ω} [IsProbabilityMeasure P] {κ : Prior Classes} {v₀ : Valuation Classes}
    {M₂ : ℝ} (hs : ObjectiveSampling (Objective.model (3/2) K) R X P β κ v₀)
    (hm : RewardMoments (Objective.model (3/2) K) R M₂) :
    let E := {x | hits q (TableRelabel.state (Objective.activeEquiv (3/2) K) ∘
      jointObservationState (Objective.model (3/2) K) X κ v₀ x)}
    MeasurableSet E ∧ 0 < P E :=
  exact_capture (centeredTable_relabel K) h hs hm

def CapturedHopf : Prop :=
  Crossing ∧ CriticalForm ∧ RadialForm ∧
  Emerging (fun β q T => AttractingCycle β q T ∧
    (∀ s, PhysicalReturn β (q s,0) T) ∧ PhysicalCapture.{a,i,w} β q) ∧ LocalClassification

theorem captured_hopf : CapturedHopf.{a,i,w} := by
  obtain ⟨hc,hf,hr,⟨q,T,⟨δ,hδ,he⟩,ha⟩,hl⟩ := hopf_multipliers
  exact ⟨hc,hf,hr,⟨q,T,⟨δ,hδ,fun β hb =>
    ⟨(he β hb).1,(he β hb).2,physical_capture (he β hb).1⟩⟩,ha⟩,hl⟩

theorem exact_construction :
    (∀ β, (∀ v, IsSVE baseTree β v ↔ v = 0) ∧
      propensity baseTree β 0 = ![1/6,1/3,1/2]) ∧
    (∀ β z, IsSufficientTrajectoryOn baseTree β z (Ici 0) →
      (z 0 ∈ plane → MapsTo z (Ici 0) plane) ∧
      ∀ t ≥ (0:ℝ), ‖z t - planePoint (project (z t))‖ = Real.exp (-t) * ‖errors (z 0)‖ ∧
        infDist (z t) (plane ∩ sufficientStateDomain Classes) ≤
          Real.exp (-t) * ‖errors (z 0)‖) ∧
    (∀ β : Sensitivity, 8 < (β:ℝ) →
      (∀ z ∈ complexCharacteristicRoots (fderiv ℝ (planarDrift β) center).toLinearMap,
        0 < z.re) ∧
      (let roots := complexCharacteristicRoots
        (fderiv ℝ (relativeJointDrift baseTree β (0,frequencies)) 0).toLinearMap
       HyperbolicSpectrum roots ∧ unstableRootCount roots = 2 ∧
         roots.filter (fun z => z.re < 0) = Multiset.replicate 3 (-1)) ∧
      FullCycle centeredTable β 0 ∧ PhysicalSelection.{a,i,w} centeredTable β) ∧
    CapturedHopf.{a,i,w} := by
  refine ⟨base_equilibrium,fun _ _ hz => ⟨plane_invariant hz,fun _ ht =>
    ⟨norm_sub_planePoint_decay hz ht,infDist_plane_le hz ht⟩⟩,?_,captured_hopf⟩
  intro β hb
  exact ⟨(above_eight β hb).1,(above_eight β hb).2,
    (centered_full_cycle β hb).2,centered_selection hb⟩

end CQL.Capture
