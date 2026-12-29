module

public import CQL.MenuScores.Cells
public import CQL.Examples.CycleAttainmentSampling
public import CQL.Probability.ObservedProcess
import Mathlib.Tactic.Ring

/-! # The complete observations and their long-run payoff -/

@[expose] public section
noncomputable section

open MeasureTheory Filter
open scoped Topology
namespace CQL.MenuScores
open Probability Cycling.Robust.Attainment.Sampling

variable {S I : Type*} [Fintype S] [DecidableEq S] [Fintype I] [DecidableEq I]
  {T : ReducedTree S} {B : Menu T.support → PhysicalMenu I} {f : Valuation I}
  [MeasurableSpace I] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {R : RewardLaws I} {X : Draws Ω I I}
  {κ : Prior I} {v₀ : Valuation I} {β : Sensitivity} {M₂ : ℝ}

theorem realizes [MeasurableSingletonClass I] (T : ReducedTree S)
    (B : Menu T.support → PhysicalMenu I) (f : Valuation I)
    (R : RewardLaws I) (β : Sensitivity) (κ : Prior I) (v₀ : Valuation I) :
    ∃ X : Draws (Space I) I I, ObjectiveSampling (experiment T B f) R X (law I) β κ v₀ := by
  obtain ⟨w⟩ := T.support.nonempty_menu
  obtain ⟨i,_⟩ := (B w).property
  let : Nonempty I := ⟨i⟩
  exact exists_sampling _ _ _ _ _

theorem evaluates (cover : ∀ i, ∃ w, i ∈ (B w).val)
    (h : ObjectiveSampling (experiment T B f) R X P β κ v₀)
    (hm : RewardMoments (experiment T B f) R M₂) :
    ∀ᵐ x ∂P,
      Tendsto (fun n => pathValue X κ v₀ n x) atTop (𝓝 f) ∧
      Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, reward X k x) / n)
        atTop (𝓝 (assessed T B f β)) := by
  let D := experiment T B f
  have hc := h.homogeneous hm f (fun _ => rfl)
  have full (i : I) : i ∈ D.activeLabels := by
    obtain ⟨w,hi⟩ := cover i
    exact label_active T B f i w hi
  filter_upwards [hc, h.arm_average f hc f, h.reward_arm_average hm] with x hx hf he
  constructor
  · refine tendsto_pi_nhds.mpr fun i => ?_
    have hp := (continuous_fst.tendsto
      (D.restrictValuation f,propensity D.reducedTree β (D.restrictValuation f))).comp hx
    exact (tendsto_pi_nhds.mp hp) ⟨i,full i⟩
  · rw [evaluated] at hf
    have hr := hf.add he
    rw [add_zero] at hr
    apply hr.congr
    intro n
    change _ + (∑ k ∈ Finset.range n, (reward X k x - f (X.arm k x))) / _ = _
    rw [Finset.sum_sub_distrib,sub_div]
    ring

end CQL.MenuScores
