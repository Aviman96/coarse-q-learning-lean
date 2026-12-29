module

public import CQL.Probability.EscapeErrorTelescope
public import CQL.Probability.CalendarProcess

/-!
# Almost-sure attraction of the observed sufficient state to the affine plane

December 24, E.2(iii), step 5. The coordinatewise calendar strong laws
apply to the same chronological partial sums as the exact telescope.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace CQL.Cycling.Robust
open Probability

variable {A S Ω : Type*} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
  [MeasurableSpace A] [MeasurableSpace S] [MeasurableSpace Ω]
  {D : ObjectiveModel A S} {X : Draws Ω A S} {β : Sensitivity} {κ : Prior S}
  {v₀ : Valuation S} {R : RewardLaws A} {P : Measure Ω} [IsProbabilityMeasure P] {M₂ : ℝ}
  {θ : Θ} {e : D.ActiveClass ≃ Classes}

/-- All three signed affine discrepancies vanish together on one event.
This does not require the sufficient state to have any limit. -/
theorem ae_escapeDiscrepancy_tendsto (ht : TableRelabel D.reducedTree θ.tree e)
    (hs : ObjectiveSampling D R X P β κ v₀) (hm : RewardMoments D R M₂) :
    ∀ᵐ x ∂P, Tendsto (fun n => θ.escapeDiscrepancy (escapeState D e X κ v₀ n x))
      atTop (𝓝 0) := by
  let := D.reducedSupport.nonempty_class
  let χ := priorMass (retainedPrior D κ)
  filter_upwards [(hs.calendarMartingales hm).2] with x hx
  let N := fun n => ∑ k ∈ Finset.range n, escapeNoise D e X β κ v₀ k x
  let W := fun n : ℕ => (χ + (n : ℝ))⁻¹ • N n
  have hf : Tendsto (fun n => (W n).1) atTop (𝓝 0) := by
    apply tendsto_pi_nhds.mpr
    intro i
    simpa only [W, N, Prod.smul_fst, Prod.fst_sum, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, escapeNoise, div_eq_inv_mul, Pi.zero_apply] using (hx (e.symm i)).1.2.2.2
  have hg : Tendsto (fun n => (W n).2) atTop (𝓝 0) := by
    apply tendsto_pi_nhds.mpr
    intro i
    simpa only [W, N, Prod.smul_snd, Prod.snd_sum, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, escapeNoise, div_eq_inv_mul, Pi.zero_apply] using (hx (e.symm i)).2.2.2.2
  have hw : Tendsto W atTop (𝓝 0) := hf.prodMk_nhds hg
  have hL := (θ.escapeErrorLinear.continuous.tendsto 0).comp hw
  have hp := calendar_prior_denominator χ (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
  have hi := hp.smul_const (χ • θ.escapeDiscrepancy (escapeState D e X κ v₀ 0 x))
  have he := hi.add hL
  simp only [one_div, Function.comp_def, zero_smul, map_zero, zero_add] at he
  apply he.congr fun n => ?_
  have hn : χ + n ≠ 0 := (priorMass_add_time_pos (retainedPrior D κ) n).ne'
  change (χ+n)⁻¹ • (χ • θ.escapeDiscrepancy (escapeState D e X κ v₀ 0 x)) +
    θ.escapeErrorLinear ((χ+n)⁻¹ • N n) = _
  rw [map_smul, ← smul_add]
  have hid := escapeDiscrepancy_telescope ht X β κ v₀ n x
  dsimp only at hid
  exact (congrArg (fun t => (χ+n)⁻¹ • t) hid.symm).trans (inv_smul_smul₀ hn _)

/-- The sup norm of (E.16) also tends to zero almost surely. -/
theorem ae_escapeError_tendsto (ht : TableRelabel D.reducedTree θ.tree e)
    (hs : ObjectiveSampling D R X P β κ v₀) (hm : RewardMoments D R M₂) :
    ∀ᵐ x ∂P, Tendsto (fun n => θ.escapeError (escapeState D e X κ v₀ n x))
      atTop (𝓝 0) := by
  filter_upwards [ae_escapeDiscrepancy_tendsto ht hs hm] with x hx
  simpa only [norm_zero, Θ.escapeDiscrepancy, Θ.escapeError] using hx.norm

end CQL.Cycling.Robust
