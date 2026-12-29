module

public import CQL.ExpandingVariation.Moments
public import CQL.ExpandingVariation.Conditional

/-! # The innovation has a deterministic conditional square tail -/

@[expose] public section
noncomputable section
namespace CQL.ExpandingVariation
open Avoidance Probability MeasureTheory Filter Set
open scoped Topology

variable {A S Ω : Type*} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
    [MeasurableSpace A] [MeasurableSpace S] [mΩ : MeasurableSpace Ω]
    {D : ObjectiveModel A S} {R : RewardLaws A} {X : Draws Ω A S} {P : Measure Ω}
    [IsProbabilityMeasure P] {β : Sensitivity} {κ : Prior S} {v₀ : Valuation S} {M₂ : ℝ}

variable (h : ObjectiveSampling D R X P β κ v₀) (hm : RewardMoments D R M₂)
include h hm

theorem conditional_tail (n : ℕ) (b : ℝ) :
    P[fun x => truncated b ‖noise D X β κ v₀ n x‖ | beforeMenu X n] ≤ᵐ[P]
      fun _ => tail R (1 + cap D.reducedTree) b := by
  let d := 1 + cap D.reducedTree
  let U := noise D X β κ v₀ n
  let Y := fun x => test d b (reward X n x)
  obtain ⟨hi,he⟩ := h.selectedRewardTest n _ (measurable_test d b)
    (fun a => integrable_test hm a d b)
  have hc : P[Y | beforeReward X n] ≤ᵐ[P] fun _ => tail R d b := by
    filter_upwards [he] with x hx
    refine hx.trans_le ?_
    exact Finset.single_le_sum (f := fun a => ∫ r, test d b r ∂R.law a)
      (fun a _ => integral_nonneg fun r => truncated_nonneg _ _) (Finset.mem_univ _)
  have hs : P[Y | beforeMenu X n] ≤ᵐ[P] fun _ => tail R d b := by
    have hu := condExp_mono (m := beforeMenu X n)
      integrable_condExp (integrable_const _) hc
    rw [condExp_const (h.beforeMenu_le n)] at hu
    exact (condExp_condExp_of_le (beforeMenu_le_beforeReward X n)
      (h.beforeReward_le n)).symm.le.trans hu
  have hb : (fun x => truncated b ‖U x‖) ≤ᵐ[P] Y := by
    filter_upwards [envelope h hm] with x hx
    exact truncated_mono (norm_nonneg _) (hx n) b
  have hu : Measurable U := (noise_known h hm n).mono (h.filtration.le _) le_rfl
  have ht := hi.mono_nonneg ((truncated_measurable b).comp hu.norm).aestronglyMeasurable
    (ae_of_all _ fun _ => truncated_nonneg _ _) hb
  exact (condExp_mono ht hi hb).trans hs

theorem uniform_tails :
    ∃ (C : ℝ) (g : ℝ → ℝ), 0 ≤ C ∧ (∀ b, 0 ≤ g b) ∧ Antitone g ∧
      Tendsto g atTop (𝓝 0) ∧ ∀ n : ℕ,
      (P[fun x => ‖noise D X β κ v₀ n x‖^2 | beforeMenu X n] ≤ᵐ[P] fun _ => C) ∧
      ∀ b : ℝ,
        P[fun x => if b < ‖noise D X β κ v₀ n x‖ then ‖noise D X β κ v₀ n x‖^2
          else 0 | beforeMenu X n] ≤ᵐ[P] fun _ => g b := by
  let d := 1 + cap D.reducedTree
  refine ⟨tail R d (-1),tail R d,tail_nonneg _ _ _,tail_nonneg _ _,decreasing hm d,
    vanishing hm d,fun n => ⟨?_,conditional_tail h hm n⟩⟩
  have he (u : ℝ) (hu : 0 ≤ u) : truncated (-1) u = u^2 :=
    ite_eq_left (neg_one_lt_zero.trans_le hu)
  simpa only [he _ (norm_nonneg _)] using conditional_tail h hm n (-1)

end CQL.ExpandingVariation
