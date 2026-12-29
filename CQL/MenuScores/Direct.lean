module

public import CQL.MenuScores.Plans
public import CQL.MenuScores.History
public import CQL.MenuScores.Disintegration

/-!
# Direct evaluation of complete rankings

The learner selects a plan before learning the current menu. The plan
implements its highest available class. The feedback uses only the chosen
plan and that date's response, with every plan available at every date.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology
namespace CQL.MenuScores
open Probability Cycling.Robust.Attainment.Sampling

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]

theorem best_available (T : ReducedTree S) (a : ClassRanking S) (w : Menu T.support) :
    (chosen T a w).1 = w ∧ ∀ s ∈ w.val, a s ≤ a (chosen T a w).2.val :=
  ⟨rfl,rankingSelector_max _ _ _⟩

theorem best_exists (v : Valuation (ClassRanking S)) :
    ∃ b, ∀ a, v a ≤ v b := by
  obtain ⟨b,_,h⟩ := Finset.exists_max_image (Finset.univ : Finset (ClassRanking S)) v
    ⟨Fintype.equivFin S,Finset.mem_univ _⟩
  exact ⟨b,fun a => h a (Finset.mem_univ _)⟩

variable (D : ObjectiveModel A S) (R : RewardLaws A)

theorem plan_law (a : ClassRanking D.ActiveClass) :
    (∑ w, fiberLaw D R (chosen D.reducedTree a w)) =
      (planRewards D.reducedTree (conditionalRewards D R)).law a := by
  simp only [fiberLaw_eq]
  rfl

variable [MeasurableSpace (ClassRanking D.ActiveClass)]

/-- Original physical menu and arm weights for the selected ranking.
The menu is integrated out only after its top class has been selected. -/
def rankingPeriod (β : Sensitivity) (v : Valuation (ClassRanking D.ActiveClass)) :
    Measure (Observation (ClassRanking D.ActiveClass)) :=
  ∑ a, ENNReal.ofReal (logit β v Finset.univ a) •
    (∑ w, fiberLaw D R (chosen D.reducedTree a w)).map (fun r => (Finset.univ,a,r))

theorem rankingPeriod_eq (β : Sensitivity) (v : Valuation (ClassRanking D.ActiveClass)) :
    rankingPeriod D R β v =
      scoreStep D.reducedTree (allPlans D.reducedTree)
        (planRewards D.reducedTree (conditionalRewards D R)) β v := by
  unfold scoreStep allPlans
  dsimp only
  rw [← Finset.sum_smul, ← ENNReal.ofReal_sum_of_nonneg
    (fun w _ => (D.reducedTree.parameters.mass_pos w).le), D.reducedTree.parameters.sum_mass,
    ENNReal.ofReal_one,one_smul]
  simp only [rankingPeriod,plan_law]

variable {Ω : Type*} [MeasurableSpace Ω]

structure PlanSampling (D : ObjectiveModel A S) (R : RewardLaws A)
    [MeasurableSpace (ClassRanking D.ActiveClass)]
    (Y : ℕ → Ω → Observation (ClassRanking D.ActiveClass)) (P : Measure Ω)
    (β : Sensitivity) (κ : Prior (ClassRanking D.ActiveClass))
    (v₀ : Valuation (ClassRanking D.ActiveClass)) : Prop where
  measurable : ∀ k, Measurable (Y k)
  step : ∀ k, HasStepLaw P (historyInfo Y k) (Y k)
    (fun x => rankingPeriod D R β (valueAtHistory κ v₀ (past Y k x)))

variable [MeasurableSingletonClass (ClassRanking D.ActiveClass)]

theorem plan_realization (β : Sensitivity) (κ : Prior (ClassRanking D.ActiveClass))
    (v₀ : Valuation (ClassRanking D.ActiveClass)) :
    ∃ Y : ℕ → Space (ClassRanking D.ActiveClass) → Observation (ClassRanking D.ActiveClass),
      PlanSampling D R Y (law _) β κ v₀ := by
  obtain ⟨X,hx⟩ := realizes D.reducedTree (allPlans D.reducedTree)
    (rankingWelfare D.reducedTree) (planRewards D.reducedTree (conditionalRewards D R)) β κ v₀
  have h := score_sampling hx
  refine ⟨_,h.measurable,fun k => ?_⟩
  simp only [rankingPeriod_eq]
  exact h.step k

variable {D R} {P : Measure Ω} [IsProbabilityMeasure P]
  {Y : ℕ → Ω → Observation (ClassRanking D.ActiveClass)} {β : Sensitivity}
  {κ : Prior (ClassRanking D.ActiveClass)} {v₀ : Valuation (ClassRanking D.ActiveClass)} {M₂ : ℝ}

/-- The recommended plan attains the oracle value eventually, even with
ties. The exploratory policy's own realized welfare is a separate limit. -/
theorem plan_learning (h : PlanSampling D R Y P β κ v₀) (hm : RewardMoments D R M₂) :
    ∀ᵐ x ∂P,
      (∀ a, Tendsto (fun n => visitsBefore (fun j => (Y j x).2.1) n a) atTop atTop) ∧
      Tendsto (fun n => valueAtHistory κ v₀ (past Y n x))
        atTop (𝓝 (rankingWelfare D.reducedTree)) ∧
      (∀ᶠ n in atTop, ∀ b,
        (∀ a, valueAtHistory κ v₀ (past Y n x) a ≤ valueAtHistory κ v₀ (past Y n x) b) →
        rankingWelfare D.reducedTree b = coarseWelfare D.reducedTree) ∧
      Tendsto (fun n => forecast D.reducedTree (allPlans D.reducedTree)
        (rankingWelfare D.reducedTree) β (valueAtHistory κ v₀ (past Y n x)))
        atTop (𝓝 (assessed D.reducedTree (allPlans D.reducedTree) (rankingWelfare D.reducedTree) β)) ∧
      Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, (Y k x).2.2) / n)
        atTop (𝓝 (assessed D.reducedTree (allPlans D.reducedTree) (rankingWelfare D.reducedTree) β)) := by
  have hh : ScoreSampling D.reducedTree (allPlans D.reducedTree)
      (planRewards D.reducedTree (conditionalRewards D R)) Y P β κ v₀ := by
    refine ⟨h.measurable,fun k => ?_⟩
    simpa only [rankingPeriod_eq] using h.step k
  obtain ⟨w⟩ := D.reducedSupport.nonempty_menu
  have hc : ∀ i, ∃ w, i ∈ (allPlans D.reducedTree w).val := fun _ => ⟨w,Finset.mem_univ _⟩
  filter_upwards [hh.learn hc (plan_moments _ _ (separate_moments D R hm))] with x hx
  exact ⟨hx.1,hx.2.1,eventual_best _ hx.2.1,hx.2.2⟩

end CQL.MenuScores
