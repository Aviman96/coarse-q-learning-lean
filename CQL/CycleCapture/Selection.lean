module

public import CQL.CycleCapture.Invariant
public import CQL.CycleCapture.Event
public import CQL.Probability.StableSelection

/-!
# The conditional estimate after entry

The target is the exact orbit image. The estimate applies to every
before-menu event forcing entry at any sufficiently late date.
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

theorem capture_half (h : ObjectiveSampling D R X P β κ v₀) (hm : RewardMoments D R M₂)
    (hb : Basin D.reducedTree β (range γ) V)
    (hγ : IsJointTrajectoryOn D.reducedTree β γ univ)
    (ht : 0 < τ) (hper : Function.Periodic γ τ) (hp : p ∈ range γ) :
    ∃ r > (0:ℝ), ∀ᶠ n in atTop, ∀ E : Set Ω, MeasurableSet[beforeMenu X n] E →
      (∀ x ∈ E, dist (jointObservationState D X κ v₀ x n) p < r) →
      P.real E / 2 ≤ P.real (E ∩ {x | subsequentialLimits
        (jointObservationState D X κ v₀ x) = range γ}) := by
  let := D.reducedSupport.nonempty_class
  let M := harmonicMesh (retainedPrior D κ)
  obtain ⟨r,hr,η,hη,N,trap⟩ := hb.trap hp M (harmonicMesh_step_tendsto _)
  refine ⟨r,hr,?_⟩
  filter_upwards [h.cumulativeInnovation_tail_half hm hη, eventually_ge_atTop N] with n hn hN
  intro E hE hin
  apply (hn E hE).trans
  apply ENNReal.toReal_mono (measure_ne_top P _)
  apply measure_mono_ae
  filter_upwards [h.activeChoices,h.jointLimitSet hm] with x hx hlim
  rintro ⟨hxe,hnoise⟩
  have he (k : ℕ) :
      jointToSufficient (jointObservationState D X κ v₀ x (k+1)) -
        jointToSufficient (jointObservationState D X κ v₀ x k) =
        M.step k • sufficientDrift D.reducedTree β
          (jointToSufficient (jointObservationState D X κ v₀ x k)) +
          (cumulativeInnovation D X β κ v₀ x (k+1) - cumulativeInnovation D X β κ v₀ x k) := by
    dsimp only [M]
    rw [harmonicMesh_step]
    exact calendarEuler D X β κ v₀ x k
  have hall := trap n hN (jointObservationState D X κ v₀ x) (cumulativeInnovation D X β κ v₀ x)
    (fun k => ⟨mem_univ _,retainedFrequency_mem_simplex (κ := κ) hx k⟩) he (hin x hxe) hnoise
  obtain ⟨hne,_,_,_,hi,_⟩ := hlim
  refine ⟨hxe,whole hγ ht hper hne hi (hb.subset ?_ hi)⟩
  rintro z ⟨j,hj,hz⟩
  exact hb.compact.isClosed.mem_of_tendsto hz
    ((hj.tendsto_atTop.eventually_ge_atTop n).mono fun _ hm => hall _ hm)

end CQL.Capture
