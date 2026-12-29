module

public import CQL.Probability.EscapeAvoidance
public import CQL.Probability.RateExcitation
public import CQL.Probability.RateEscapeProcess
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Avoidance of an equilibrium at any positive projected growth rate

This is the rate-dependent version of EscapeBounds.physical_avoidance.
The unscaled position process and the rescaled conditional drift use
different linear maps. The algebra of the update cancels their scaling.
-/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped Topology
namespace CQL.Cycling.Robust
open Probability

variable {A S Ω : Type*} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
  [MeasurableSpace A] [MeasurableSpace S] [mΩ : MeasurableSpace Ω]
  {D : ObjectiveModel A S} {X : Draws Ω A S} {R : RewardLaws A}
  {P : Measure Ω} [IsProbabilityMeasure P] {e : D.ActiveClass ≃ Classes}
  {β : Sensitivity} {κ : Prior S} {v₀ : Valuation S} {M₂ : ℝ} {θ : Θ} {p : ℝ × ℝ}

theorem RateSource.physical_avoidance {s : ℝ} (h : RateSource θ β p s)
    (ht : TableRelabel D.reducedTree θ.tree e)
    (hs : ObjectiveSampling D R X P β κ v₀) (hm : RewardMoments D R M₂) :
    ∀ᵐ x ∂P, ¬ Tendsto (fun n => escapeState D e X κ v₀ n x) atTop (𝓝 (θ.escapePoint p)) := by
  let := D.reducedSupport.nonempty_class
  let Z := escapeState D e X κ v₀
  let L := θ.escapeMap β p
  let Ls := θ.rateMap β p s
  let z₀ := θ.escapePoint p
  let W := escapePosition D e X κ v₀ L z₀
  let J := escapeJump D e X κ v₀ Ls
  let χ := priorMass (retainedPrior D κ)
  have hz : ∀ n, Measurable[beforeMenu X n] (Z n) := escapeState_measurable hs e
  have hj : ∀ n, MemLp (J n) 2 P := escapeJump_memLp hs hm e Ls
  obtain ⟨b,hb,δ,hδ,hex⟩ := h.physical_excitation ht hs hm hz
    (fun n => (hj n).continuousLinearMap_comp (ContinuousLinearMap.fst ℝ ℝ ℝ))
  obtain ⟨K,hK,hvar⟩ := escapeJump_energy_local hs hm e Ls z₀ hj (escapeState_memLp hs hm e) hz
  obtain ⟨C,hC,ρ,hρ,hrad⟩ := h.radial
  obtain ⟨B,hB,herr⟩ := escapeError_moments ht hs hm
  let U (n : ℕ) (x : Ω) := C * θ.escapeError (Z n x) ^ 2
  let r := min 1 (min ρ δ)
  let G (n : ℕ) := {x | ‖Z n x - z₀‖ < r}
  have H : Escape.RateProcess P hs.filtration W J U G χ b K (C * B) s := by
    refine ⟨h.positive, h.small, priorMass_pos _, hb, hK, mul_nonneg hC.le hB, ?_, ?_,
      escapePosition_memLp hs hm e L z₀, hj, ?_, ?_, ?_⟩
    · exact fun n => L.continuous.measurable.comp ((hz n).sub measurable_const)
    · intro n
      let : MeasurableSpace Ω := beforeMenu X n
      exact measurableSet_lt ((hz n).sub measurable_const).norm measurable_const
    · intro n
      refine ⟨(herr n).1.const_mul C,
        .of_forall fun x => mul_nonneg hC.le (sq_nonneg _), ?_⟩
      unfold U
      rw [integral_const_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (herr n).2 hC.le
    · intro n
      refine .of_forall fun x => ?_
      let a := commonGain (retainedPrior D κ) n
      have hjump : J n x = s⁻¹ • escapeJump D e X κ v₀ L n x := rfl
      have hgain : s * a * s⁻¹ = a := by
        rw [mul_comm s a, mul_assoc, mul_inv_cancel₀ h.positive.ne', mul_one]
      change W (n+1) x = W n x + (s * a) • J n x
      rw [hjump, smul_smul, hgain]
      exact escapePosition_step D e X κ v₀ L z₀ n x
    · intro n
      filter_upwards [escapeJump_drift hs hm ht Ls n, hs.activeChoices, hex n, hvar n]
        with x hd hx h₁ h₂
      intro hg
      have hh : ‖Z n x - z₀‖ < 1 ∧ ‖Z n x - z₀‖ < ρ ∧ ‖Z n x - z₀‖ < δ := by
        simpa only [G, mem_ofPred_eq, r, lt_min_iff] using hg
      have hsum : (∑ i, (Z n x).1 i) = 1 :=
        (Equiv.sum_comp e.symm (retainedFrequency D κ X n x)).trans
          (retainedFrequency_mem_simplex (κ := κ) hx n).2
      refine ⟨?_, h₁ hh.2.2, h₂ hh.1⟩
      change Escape.energy (W n x) / 2 - ‖W n x‖ * U n x ≤
        Escape.pairing (W n x) (P[escapeJump D e X κ v₀ Ls n | hs.filtration n] x)
      rw [hd]
      have hlocal := hrad (Z n x) hsum hh.2.1
      change (1/2 : ℝ) * Escape.energy (W n x) -
        C * ‖W n x‖ * θ.escapeError (Z n x)^2 ≤
        Escape.pairing (W n x) (Ls (sufficientDrift θ.tree β (Z n x))) at hlocal
      change _ ≤ Escape.pairing (W n x) (Ls (sufficientDrift θ.tree β (Z n x)))
      unfold U
      linarith only [hlocal]
  filter_upwards [H.avoid_zero] with x hx
  intro hc
  have htend : Tendsto (fun n => Z n x - z₀) atTop (𝓝 0) := by
    simpa only [sub_self] using hc.sub_const (θ.escapePoint p)
  have he : ∀ᶠ n in atTop, x ∈ G n := by
    have hr : 0 < r := lt_min one_pos (lt_min hρ hδ)
    have hnorm : Tendsto (fun n => ‖Z n x - z₀‖) atTop (𝓝 0) := by
      simpa only [norm_zero] using htend.norm
    exact hnorm.eventually (gt_mem_nhds hr)
  apply hx he
  have hu := (L.continuous.tendsto 0).comp htend
  rw [map_zero] at hu
  exact hu

end CQL.Cycling.Robust
