module

public import CQL.Probability.HarmonicInterpolation
public import CQL.Dynamics.SufficientCoordinates
public import CQL.Math.AffineLimits

/-! Appendix A.5, (A.10)–(A.11) as a vector-valued Euler recursion. The
chronological perturbation converges on the same event as all of its finite
class coordinates. -/

@[expose] public section
noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace CQL.Probability
variable {A S Ω : Type*} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
variable [MeasurableSpace A] [MeasurableSpace S] [mΩ : MeasurableSpace Ω]
variable {D : ObjectiveModel A S} {R : RewardLaws A} {X : Draws Ω A S} {P : Measure Ω}
variable [IsProbabilityMeasure P] {β : Sensitivity} {κ : Prior S} {v₀ : Valuation S} {M₂ : ℝ}

def cumulativeInnovation (D : ObjectiveModel A S) (X : Draws Ω A S) (β : Sensitivity) (κ : Prior S)
    (v₀ : Valuation S) (x : Ω) (n : ℕ) : Valuation D.ActiveClass × Valuation D.ActiveClass :=
  ∑ k ∈ Finset.range n, commonGain (retainedPrior D κ) k •
    (fun s => choiceInnovation D X β κ v₀ s k x, fun s => rewardInnovation D X β κ v₀ s k x)

omit [MeasurableSpace A] [MeasurableSpace S] mΩ in
theorem calendarEuler (D : ObjectiveModel A S) (X : Draws Ω A S) (β : Sensitivity) (κ : Prior S)
    (v₀ : Valuation S) (x : Ω) (n : ℕ) :
    let w := fun k => jointToSufficient (jointObservationState D X κ v₀ x k)
    let p := cumulativeInnovation D X β κ v₀ x
    w (n+1)-w n = commonGain (retainedPrior D κ) n • sufficientDrift D.reducedTree β (w n) + (p (n+1)-p n) := by
  dsimp only
  let w := fun k => jointToSufficient (jointObservationState D X κ v₀ x k)
  let u := (fun s => choiceInnovation D X β κ v₀ s n x, fun s => rewardInnovation D X β κ v₀ s n x)
  have h : w (n+1)-w n = commonGain (retainedPrior D κ) n • (sufficientDrift D.reducedTree β (w n) + u) :=
    calendarDecomposition D X β κ v₀ x n
  change w (n+1)-w n = _
  rw [h, smul_add]
  simp [cumulativeInnovation,Finset.sum_range_succ,u,w]

theorem ObjectiveSampling.cumulativeInnovation_converges (h : ObjectiveSampling D R X P β κ v₀)
    (hm : RewardMoments D R M₂) :
    ∀ᵐ x ∂P, ∃ p, Tendsto (cumulativeInnovation D X β κ v₀ x) atTop (𝓝 p) := by
  filter_upwards [(h.calendarMartingales hm).2] with x hx
  choose u hu using fun s => (hx s).1.1
  choose v hv using fun s => (hx s).2.1
  have hx1 : Tendsto (fun n => (cumulativeInnovation D X β κ v₀ x n).1) atTop (𝓝 u) := by
    apply tendsto_pi_nhds.mpr
    intro s
    simpa only [cumulativeInnovation, Prod.fst_sum, Prod.smul_fst, Finset.sum_apply,
      Pi.smul_apply,smul_eq_mul,commonGain,one_div,div_eq_inv_mul,mul_one] using hu s
  have hx2 : Tendsto (fun n => (cumulativeInnovation D X β κ v₀ x n).2) atTop (𝓝 v) := by
    apply tendsto_pi_nhds.mpr
    intro s
    simpa only [cumulativeInnovation, Prod.snd_sum, Prod.smul_snd, Finset.sum_apply,
      Pi.smul_apply,smul_eq_mul,commonGain,one_div,div_eq_inv_mul,mul_one] using hv s
  exact ⟨(u,v),hx1.prodMk_nhds hx2⟩

/-- Every complete chronological innovation tail, including its fractional
first and last cells, is uniformly small as its real starting time increases. -/
theorem ObjectiveSampling.affineInnovation_tails (h : ObjectiveSampling D R X P β κ v₀)
    (hm : RewardMoments D R M₂) :
    ∀ᵐ x ∂P, let M := @harmonicMesh D.ActiveClass _ D.reducedSupport.nonempty_class (retainedPrior D κ)
      let p := cumulativeInnovation D X β κ v₀ x
      ∀ ε > 0, ∀ᶠ t in atTop, ∀ u ≥ (0:ℝ), dist (M.affine p (t+u)) (M.affine p t) < ε := by
  let := D.reducedSupport.nonempty_class
  filter_upwards [h.cumulativeInnovation_converges hm] with x hx
  obtain ⟨l,hl⟩ := hx
  exact fun _ hε => (harmonicMesh (retainedPrior D κ)).affine_noise_tails _ hl hε

end CQL.Probability
