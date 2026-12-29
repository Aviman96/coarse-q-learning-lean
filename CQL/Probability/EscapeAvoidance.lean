module

public import CQL.Probability.EscapeError
public import CQL.Probability.EscapeErrorLimit
public import CQL.Probability.EscapeExcitation
public import CQL.Probability.EscapeVariance
public import CQL.Probability.EscapePathDrift
public import CQL.Probability.EscapeProcess
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Almost sure avoidance of the three-menu source

December 24, E.2(iii) and Main Theorem 7(iii). This argument applies
to a fixed tree, sensitivity and equilibrium. The supporting interval of
sensitivities will subsequently be chosen uniformly over a neighborhood.
The proof conditions on the full physical history before each menu.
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

theorem EscapeBounds.physical_avoidance (h : EscapeBounds θ β p)
    (ht : TableRelabel D.reducedTree θ.tree e)
    (hs : ObjectiveSampling D R X P β κ v₀) (hm : RewardMoments D R M₂) :
    ∀ᵐ x ∂P, ¬ Tendsto (fun n => escapeState D e X κ v₀ n x) atTop (𝓝 (θ.escapePoint p)) := by
  let := D.reducedSupport.nonempty_class
  let Z := escapeState D e X κ v₀
  let L := θ.escapeMap β p
  let z₀ := θ.escapePoint p
  let W := escapePosition D e X κ v₀ L z₀
  let J := escapeJump D e X κ v₀ L
  let χ := priorMass (retainedPrior D κ)
  have hz : ∀ n, Measurable[beforeMenu X n] (Z n) := escapeState_measurable hs e
  have hj : ∀ n, MemLp (J n) 2 P := escapeJump_memLp hs hm e L
  obtain ⟨b,hb,δ,hδ,hex⟩ := h.physical_excitation ht hs hm hz
    (fun n => (hj n).continuousLinearMap_comp (ContinuousLinearMap.fst ℝ ℝ ℝ))
  obtain ⟨K,hK,hvar⟩ := escapeJump_energy_local hs hm e L z₀ hj (escapeState_memLp hs hm e) hz
  obtain ⟨C,hC,ρ,hρ,hrad⟩ := h.radial
  obtain ⟨B,hB,herr⟩ := escapeError_moments ht hs hm
  let U (n : ℕ) (x : Ω) := C * θ.escapeError (Z n x) ^ 2
  let r := min 1 (min ρ δ)
  let G (n : ℕ) := {x | ‖Z n x - z₀‖ < r}
  have H : Escape.Process P hs.filtration W J U G χ b K (C * B) := by
    refine ⟨priorMass_pos _, hb, hK, mul_nonneg hC.le hB, ?_, ?_,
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
    · exact fun n => .of_forall (escapePosition_step D e X κ v₀ L z₀ n)
    · intro n
      filter_upwards [escapeJump_drift hs hm ht L n, hs.activeChoices, hex n, hvar n]
        with x hd hx h₁ h₂
      intro hg
      have hh : ‖Z n x - z₀‖ < 1 ∧ ‖Z n x - z₀‖ < ρ ∧ ‖Z n x - z₀‖ < δ := by
        simpa only [G, mem_ofPred_eq, r, lt_min_iff] using hg
      have hsum : (∑ i, (Z n x).1 i) = 1 :=
        (Equiv.sum_comp e.symm (retainedFrequency D κ X n x)).trans
          (retainedFrequency_mem_simplex (κ := κ) hx n).2
      refine ⟨?_, h₁ hh.2.2, h₂ hh.1⟩
      change Escape.energy (W n x) / 2 - ‖W n x‖ * U n x ≤
        Escape.pairing (W n x) (P[escapeJump D e X κ v₀ L n | hs.filtration n] x)
      rw [hd]
      have hlocal := hrad (Z n x) hsum hh.2.1
      change (1/2 : ℝ) * Escape.energy (W n x) -
        C * ‖W n x‖ * θ.escapeError (Z n x)^2 ≤
        Escape.pairing (W n x) (L (sufficientDrift θ.tree β (Z n x))) at hlocal
      change _ ≤ Escape.pairing (W n x) (L (sufficientDrift θ.tree β (Z n x)))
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
