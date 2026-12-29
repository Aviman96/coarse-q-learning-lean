module

public import CQL.Avoidance.Excitation
public import CQL.Avoidance.PhysicalMoment
public import CQL.Probability.EscapeExcitationCalibration

/-!
# A conditional lower bound from one incidence

The incidence is pulled back to the original physical class menu.
Its conditional payoff is the fixed physical mixture, even though
conditioning is on the entire history before the menu.
-/

@[expose] public section
noncomputable section
namespace CQL.Avoidance
open Set Filter Isolation MeasureTheory ProbabilityTheory Probability Metric
open scoped Topology RealInnerProductSpace
variable {A S Ω : Type*} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
    [MeasurableSpace A] [MeasurableSpace S] [mΩ : MeasurableSpace Ω]
    {D : ObjectiveModel A S} {R : RewardLaws A} {X : Draws Ω A S} {P : Measure Ω}
    [IsProbabilityMeasure P] {β : Sensitivity} {κ : Prior S} {v₀ : Valuation S} {M₂ : ℝ}

theorem outcome_affine {I : Type*} [Fintype I] [DecidableEq I]
    (L : Obs (Pair I)) (i : I) (r : ℝ) (p : Pair I) :
    (L (outcome i r - p)).re =
      (L (outcome i 0)).re + (L (0,Pi.single i 1)).re * r - (L p).re := by
  have he : outcome i r = outcome i 0 + r • ((0,Pi.single i 1) : Pair I) := by
    apply Prod.ext <;> funext j <;> by_cases hj : j = i <;>
      simp [outcome,hj]
  rw [map_sub,he,map_add,map_smul]
  simp [mul_comm]

omit [MeasurableSpace A] [MeasurableSpace S] mΩ in
theorem choice_eq (i : D.ActiveClass) (n : ℕ) {x : Ω} (hx : X.choice n x = i.val) :
    noise D X β κ v₀ n x =
      outcome i (reward X n x) - prediction D.reducedTree β (retainedValue D X κ v₀ n x) := by
  apply Prod.ext <;> funext j <;> by_cases hj : i = j <;>
    simp [noise,outcome,prediction,choiceInnovation,rewardInnovation,
      indicatedReward,choiceIndicator,visitIndicator,hx,hj,Ne.symm]

omit [MeasurableSpace A] [MeasurableSpace S] mΩ in
theorem original_logit (β : Sensitivity) (V : Valuation S) {m : Menu D.reducedTree.support}
    {i : D.ActiveClass} (hi : i ∈ m.val) :
    logit β V (D.originalMenu m.val) i.val =
      logit β (D.restrictValuation V) m.val i := by
  have h : i.val ∈ D.originalMenu m.val := Finset.mem_map.mpr ⟨i,hi,rfl⟩
  rw [logit_of_mem _ _ h, logit_of_mem _ _ hi]
  simp only [logitDenom,ObjectiveModel.originalMenu,Finset.sum_map,Function.Embedding.coe_subtype,
    ObjectiveModel.restrictValuation]

theorem conditional_score (h : ObjectiveSampling D R X P β κ v₀) (hm : RewardMoments D R M₂)
    (L : Obs (Pair D.ActiveClass)) {m : Menu D.reducedTree.support}
    {i : D.ActiveClass} (hi : i ∈ m.val) (n : ℕ) :
    ∀ᵐ x ∂P, score D.reducedTree β L i m (retainedValue D X κ v₀ n x) ≤
      P[fun y => |(L (noise D X β κ v₀ n y)).re| | h.filtration n] x := by
  have hw : rawMenuMass D (D.originalMenu m.val) = D.reducedTree.parameters.mass m := by
    rw [rawMenuMass,← D.reduced_mass0_original,mass0_of_mem D.reducedTree m.property]
  have hu : rawMean D (D.originalMenu m.val) i.val = payoff0 D.reducedTree m.val i :=
    (rawMean_eq_reducedPayoff D ⟨m,i,hi⟩).trans
      (payoff0_of_mem D.reducedTree m.property hi).symm
  have h₀ : i.val ∈ D.originalMenu m.val := Finset.mem_map.mpr ⟨i,hi,rfl⟩
  let c (x : Ω) := (L (prediction D.reducedTree β (retainedValue D X κ v₀ n x))).re
  have hc : Measurable[beforeMenu X n] c :=
    Complex.continuous_re.measurable.comp (L.continuous.measurable.comp
      ((continuous_prediction D.reducedTree β).measurable.comp (h.jointState_measurable n).fst))
  have hj : Integrable (fun y => (L (noise D X β κ v₀ n y)).re) P :=
    Complex.reCLM.integrable_comp (((observed_innovations h hm L).moment n).integrable one_le_two)
  have he := h.incidence_abs_lower hm n (hw.symm ▸ D.reducedTree.parameters.mass_pos m)
    h₀ hj hc (L (outcome i 0)).re (L (0,Pi.single i 1)).re (by
      intro x _ hchoice
      rw [choice_eq i n hchoice,outcome_affine])
  filter_upwards [he] with x hx
  rw [hw,hu,original_logit _ _ hi] at hx
  rw [score,outcome_affine]
  exact hx

end CQL.Avoidance
