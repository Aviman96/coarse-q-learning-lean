module

public import CQL.Probability.SelectedRewardMoments
public import CQL.Probability.VisitMartingale

/-!
# Visit-count convergence under the objective sampling law

Appendix A, Lemma A.3, lines 217–264, PDF pp. 49–50. The center is the primitive
mean of the implemented alternative and the martingale uses the full pre-menu history.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology

namespace CQL.Probability

variable {Ω A S : Type*} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
variable [MeasurableSpace A] [MeasurableSpace S] [mΩ : MeasurableSpace Ω]
variable {D : ObjectiveModel A S} {R : RewardLaws A} {X : Draws Ω A S}
variable {P : Measure Ω} [IsProbabilityMeasure P] {β : Sensitivity} {κ : Prior S} {v₀ : Valuation S}
variable {M₂ : ℝ}

omit [IsProbabilityMeasure P] in
/-- Alice can compute the class count from the observed prefix alone. -/
theorem ObjectiveSampling.observedCount_measurable (h : ObjectiveSampling D R X P β κ v₀)
    (k : ℕ) (s : S) :
    Measurable[historyInfo (observed D X) k] (fun x => visitsBefore (fun j => X.choice j x) k s) := by
  let := h.classDiscrete
  exact measurable_visitsBefore_of_past (mΩ := historyInfo (observed D X) k) X.choice s k fun j hj =>
    (historyInfo_eval (observed D X) hj).snd.fst

/-- Verification of the adaptive inputs from the physical draws and primitive reward laws. -/
theorem ObjectiveSampling.adaptiveMoments (h : ObjectiveSampling D R X P β κ v₀)
    (hm : RewardMoments D R M₂) :
    AdaptiveMoments P h.filtration (beforeReward X) X.choice (reward X)
      (fun k x => D.mean (X.arm k x)) M₂ := by
  let := h.armDiscrete
  exact
    { classFinite := inferInstance
      classDiscrete := h.classDiscrete
      before := beforeMenu_le_beforeReward X
      after := beforeReward_le_beforeMenu_succ X
      choiceKnown := fun k => (classKnown X k).mono le_sup_left le_rfl
      centerKnown := fun k => (measurable_of_countable (f := D.mean)).comp (armKnown X k)
      rewardKnownNext := rewardKnownNext X
      squareIntegrable := fun k => (h.selectedRewardMoments hm k).1
      conditionalMean := fun k => (h.selectedRewardMoments hm k).2.1
      conditionalSecondMoment := fun k => (h.selectedRewardMoments hm k).2.2 }

/-- The source martingale for each objective class, with both variance estimates uniform
in the number of periods. -/
theorem ObjectiveSampling.visitMartingale (h : ObjectiveSampling D R X P β κ v₀)
    (hm : RewardMoments D R M₂) (s : S) :
    let b := fun j : ℕ => 1 / (κ.val s + (j : ℝ) + 1) ^ 2
    let d := visitIncrement κ X.choice (reward X) (fun k x => D.mean (X.arm k x)) s
    Summable b ∧ Martingale (chronologicalSum d) h.filtration P ∧
      (∀ n, MemLp (chronologicalSum d n) 2 P) ∧
      (∀ n, (∑ k ∈ Finset.range n, ∫ x, d k x ^ 2 ∂P) ≤ M₂ * ∑' j, b j) ∧
      (∀ n, (∫ x, chronologicalSum d n x ^ 2 ∂P) ≤ M₂ * ∑' j, b j) :=
  adaptiveVisitBounds (h.adaptiveMoments hm) κ s

/-- Equations (A.6) and (A.7) simultaneously for every class of an objective model. -/
theorem ObjectiveSampling.visitLaw (h : ObjectiveSampling D R X P β κ v₀)
    (hm : RewardMoments D R M₂) :
    ∀ᵐ x ∂P, ∀ s : S,
      let N := fun n => visitsBefore (fun j => X.choice j x) n s
      let e := fun j => visitIndicator (fun t => X.choice t x) j s *
        (reward X j x - D.mean (X.arm j x))
      (∃ l : ℝ, Tendsto (fun n : ℕ => ∑ j ∈ Finset.range n,
        e j / (κ.val s + (N j : ℝ) + 1)) atTop (𝓝 l)) ∧
      (Tendsto N atTop atTop → Tendsto (fun n : ℕ => (∑ j ∈ Finset.range n, e j) /
        (κ.val s + (N n : ℝ))) atTop (𝓝 0)) :=
  adaptiveVisitLaw (h.adaptiveMoments hm) κ

end CQL.Probability
