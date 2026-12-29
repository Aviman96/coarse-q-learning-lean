module

public import CQL.MenuScores.History
public import CQL.MenuScores.Disintegration
public import CQL.MenuScores.State

/-! # Evaluation using only actual menu, choice and observed reward -/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology
namespace CQL.MenuScores
open Probability Cycling.Robust.Attainment.Sampling

variable {S A Ω : Type*} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
  [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {β : Sensitivity} {M₂ : ℝ}

section Abstract
variable {T : ReducedTree S} [MeasurableSpace (Incidence T.support)]
  [MeasurableSingletonClass (Incidence T.support)] {R : RewardLaws (Incidence T.support)}
  {Y : ℕ → Ω → Observation (Incidence T.support)}
  {κ : Prior (Incidence T.support)} {v₀ : Valuation (Incidence T.support)}

theorem coherent (h : ScoreSampling T cell R Y P β κ v₀) :
    ∀ᵐ x ∂P, ∀ k, (Y k x).1 = (cell (Y k x).2.1.1).val := by
  let E (u : ℕ → Observation (Incidence T.support)) :=
    ∀ k, (u k).1 = (cell (u k).2.1.1).val
  have he : MeasurableSet {u | E u} := by
    unfold E
    rw [ofPred_forall]
    refine MeasurableSet.iInter fun k => ?_
    have hm : Measurable (fun u : ℕ → Observation (Incidence T.support) => u k) :=
      measurable_pi_apply _
    exact (hm.fst.prodMk hm.snd.fst) (MeasurableSet.of_discrete
      (s := {p : Finset (Incidence T.support) × Incidence T.support |
        p.1 = (cell p.2.1).val}))
  refine h.transfer T.parameters.payoff he ?_
  intro X hx
  filter_upwards [actually_sampled hx] with x g k
  change (X.menu k x).val.image id = (cell (X.choice k x).1).val
  rw [Finset.image_id, (g k).1]

end Abstract

section Physical
variable {D : ObjectiveModel A S} {R : RewardLaws A}
  [MeasurableSpace (Incidence D.reducedTree.support)]
  [MeasurableSingletonClass (Incidence D.reducedTree.support)]
  {Y : ℕ → Ω → Observation (Incidence D.reducedTree.support)}
  {κ : Prior (Incidence D.reducedTree.support)} {v₀ : Valuation (Incidence D.reducedTree.support)}

/-- Any measured process with the primitive conditional observation kernel.
The second component of the chosen incidence is the actual class. -/
structure CellSampling (D : ObjectiveModel A S) (R : RewardLaws A)
    [MeasurableSpace (Incidence D.reducedTree.support)]
    (Y : ℕ → Ω → Observation (Incidence D.reducedTree.support)) (P : Measure Ω)
    (β : Sensitivity) (κ : Prior (Incidence D.reducedTree.support))
    (v₀ : Valuation (Incidence D.reducedTree.support)) : Prop where
  measurable : ∀ k, Measurable (Y k)
  step : ∀ k, HasStepLaw P (historyInfo Y k) (Y k)
    (fun x => cellPeriod D R β (valueAtHistory κ v₀ (past Y k x)))

theorem cell_realization (R : RewardLaws A) (β : Sensitivity)
    (κ : Prior (Incidence D.reducedTree.support)) (v₀ : Valuation (Incidence D.reducedTree.support)) :
    ∃ Y : ℕ → Space (Incidence D.reducedTree.support) → Observation (Incidence D.reducedTree.support),
      CellSampling D R Y (law _) β κ v₀ := by
  obtain ⟨X,hx⟩ := realizes (I := Incidence D.reducedTree.support) D.reducedTree cell
    D.reducedTree.parameters.payoff (conditionalRewards D R) β κ v₀
  have h := score_sampling hx
  refine ⟨_,h.measurable,fun k => ?_⟩
  simp only [cellPeriod_eq]
  exact h.step k

omit [IsProbabilityMeasure P] [MeasurableSingletonClass (Incidence D.reducedTree.support)] in
theorem CellSampling.score (h : CellSampling D R Y P β κ v₀) :
    ScoreSampling D.reducedTree cell (conditionalRewards D R) Y P β κ v₀ := by
  refine ⟨h.measurable,fun k => ?_⟩
  simpa only [cellPeriod_eq] using h.step k

/-- The actual observed menu and actual chosen class, both needed. Changes
to any other coordinate are excluded on one event for all dates. -/
theorem observation_updates (h : CellSampling D R Y P β κ v₀) :
    ∀ᵐ x ∂P, ∀ k (i : Incidence D.reducedTree.support),
      let z := fun j => (Y j x).2.1
      let hit := fun j => (Y j x).1 = (cell i.1).val ∧ (z j).2.val = i.2.val
      visitsBefore z k i = ((Finset.range k).filter hit).card ∧
      (¬hit k →
        valueAtHistory κ v₀ (past Y (k+1) x) i = valueAtHistory κ v₀ (past Y k x) i ∧
        visitsBefore z (k+1) i = visitsBefore z k i) := by
  filter_upwards [coherent h.score] with x hx k i
  have he (j : ℕ) : (Y j x).1 = (cell i.1).val ↔ (Y j x).2.1.1 = i.1 := by
    rw [hx j]
    exact ⟨fun h => cell_injective (Subtype.ext h),fun h => by rw [h]⟩
  dsimp only
  simp only [he,valueAtHistory_past]
  refine ⟨pair_count _ _ _,fun hn => missed _ _ _ _ _ _ ?_⟩
  exact or_iff_not_imp_left.mpr fun h1 h2 => hn ⟨not_not.mp h1,h2⟩

/-- At each fixed finite sensitivity, all supported menu-class pairs get
unbounded feedback. Their actual harmonic scores converge to the conditional
means, and the expected and realized welfare limits agree. -/
theorem cell_learning (h : CellSampling D R Y P β κ v₀) (hm : RewardMoments D R M₂) :
    ∀ᵐ x ∂P,
      (∀ k, (Y k x).1 = (cell (Y k x).2.1.1).val) ∧
      (∀ i, Tendsto (fun n => visitsBefore (fun j => (Y j x).2.1) n i) atTop atTop) ∧
      Tendsto (fun n => valueAtHistory κ v₀ (past Y n x))
        atTop (𝓝 D.reducedTree.parameters.payoff) ∧
      Tendsto (fun n => forecast D.reducedTree cell D.reducedTree.parameters.payoff β
          (valueAtHistory κ v₀ (past Y n x))) atTop (𝓝 (informed D.reducedTree β)) ∧
      Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, (Y k x).2.2) / n)
        atTop (𝓝 (informed D.reducedTree β)) := by
  have hh := h.score
  have hl := hh.learn covered (separate_moments D R hm)
  filter_upwards [coherent hh,hl] with x hc hx
  rw [← separate_value]
  exact ⟨hc,hx⟩

end Physical
end CQL.MenuScores
