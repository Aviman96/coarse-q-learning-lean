module

public import CQL.PolicyLaws.Comparisons
public import CQL.PolicyLaws.Statistics
public import CQL.PolicyLaws.Joint
import Mathlib.Tactic.NormNum

/-!
# A sparse replacement can change reward laws and learning paths

The laws compared here use zero sensitivity. For the same fixed rules,
the profit and welfare comparisons use the mixed population in the
high-sensitivity limit. See `finite_comparisons` for large finite
sensitivities. The all-coarse conclusion holds simultaneously.
-/

@[expose] public section
noncomputable section

open MeasureTheory
namespace CQL.Prominence.PolicyLaw
open Probability Cycling.Robust.Attainment.Sampling

/-- Two moments determine the coarse menu masses and expected feedback,
as well as all three mean fields and coarse outcomes. The row payoff
formula gives a conditional mean only on a supported incidence
(`Physical.reduced_payoff`). At full prominence the active tree has two labels. -/
theorem expected_feedback {J : ℕ} (M : Market J) {t z : Rule J}
    (ht : frequency z = frequency t) (hu : promotedMass M z = promotedMass M t) :
    Physical.rowMass z = Physical.rowMass t ∧ Physical.rowPay M z = Physical.rowPay M t ∧
    Preserved M (equilibriumBranch M) t z := by
  refine ⟨?_, ?_, preserved_of_moments (equilibriumBranch_isBranch M) ht hu⟩
  · funext w
    simp only [Physical.rowMass, ht]
  · funext w s
    simp only [Physical.rowPay, promotedMean, competitiveMean, ht, hu]

/-- At every valuation the conditional class payoffs, selection probabilities
and unconditional class reward contributions coincide. Applies on both
active label types in `Preserved`. -/
theorem class_feedback {n : ℕ} {K L : ReducedTree (Fin n)} (h : SameDrifts K L)
    (β : Sensitivity) (v : Valuation (Fin n)) :
    assessment K β v = assessment L β v ∧ propensity K β v = propensity L β v ∧
      rewardMass K β v = rewardMass L β v := by
  obtain ⟨ha, _, hs⟩ := h β
  have he := congrFun hs (1,v)
  simp only [sufficientDrift, div_one, Prod.mk.injEq, sub_left_inj] at he
  exact ⟨sub_left_inj.mp (congrFun ha v), he⟩

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
  {X : Draws Ω ProductArm State} {Y : Draws Ω' ProductArm State}

theorem law_changes (h : Samples initial X P) (h' : Samples sparse Y Q) :
    (∫ y, innovation Y y ∂Q) = (∫ x, innovation X x ∂P) ∧
      noiseVariance Y Q - noiseVariance X P = 1/9 ∧
      (rewardLaw Y Q).real rewardAtom - (rewardLaw X P).real rewardAtom = 1/180 ∧
      (learningLaw Y Q).real learningAtom - (learningLaw X P).real learningAtom = 1/180 := by
  obtain ⟨_,_,he,hv,hp⟩ := distinct_observation_moments
  obtain ⟨m,v⟩ := innovation_statistics h
  obtain ⟨m',v'⟩ := innovation_statistics h'
  obtain ⟨r,l⟩ := cylinder_probabilities h
  obtain ⟨r',l'⟩ := cylinder_probabilities h'
  rw [m,m',v,v',r,r',l,l']
  exact ⟨he,hv,hp,hp⟩

/-- Already the one-dimensional marginal laws disagree. -/
theorem different_first_laws (h : Samples initial X P) (h' : Samples sparse Y Q) :
    P.map (reward X 0) ≠ Q.map (reward Y 0) ∧
    P.map (fun x => pathValue X weights start 1 x 0) ≠
      Q.map (fun y => pathValue Y weights start 1 y 0) := by
  have hne : brandProbability initial 0 ≠ brandProbability sparse 0 := by
    intro he
    have delta := distinct_observation_moments.2.2.2.2
    rw [he, sub_self] at delta
    norm_num at delta
  constructor
  · intro he
    apply hne
    rw [← (first_atoms h).1, ← (first_atoms h').1, he]
  · intro he
    apply hne
    rw [← (first_atoms h).2, ← (first_atoms h').2, he]

theorem different_laws (h : Samples initial X P) (h' : Samples sparse Y Q) :
    rewardLaw X P ≠ rewardLaw Y Q ∧ learningLaw X P ≠ learningLaw Y Q := by
  obtain ⟨_,_,hr,hl⟩ := law_changes h h'
  constructor
  · intro e
    rw [e,sub_self] at hr
    norm_num at hr
  · intro e
    rw [e,sub_self] at hl
    norm_num at hl

/-- The projections use only observed variables. Neither the physical
product label nor the underlying uniform draws enter the test events. -/
theorem full_laws (h : Samples initial X P) (h' : Samples sparse Y Q) :
    observationLaw initial X P ≠ observationLaw sparse Y Q ∧
    jointLaw initial interior.2.1 X P ≠ jointLaw sparse interior.2.2.2 Y Q := by
  obtain ⟨hr,hl⟩ := different_laws h h'
  constructor
  · intro e
    apply hr
    rw [← reward_projection h, ← reward_projection h', e]
  · intro e
    apply hl
    rw [← learning_projection interior.2.1 h, ← learning_projection interior.2.2.2 h', e]

/-- December 24, Extra.G.law, lines 8525–8530, physical pages 136–137. -/
theorem example_with_laws :
    let v := equilibriumBranch market
    let P := law ProductArm
    Preserved market v initial sparse ∧
      fractionalCount sparse ≤ 2 ∧
      populationProfit market v (11/12) none sparse - populationProfit market v (11/12) none initial =
        13/26640 ∧
      fineLimitWelfare market sparse - fineLimitWelfare market initial = 1/40 ∧
      populationLimitWelfare market sparse (11/12) - populationLimitWelfare market initial (11/12) =
        1/480 ∧
      ∃ X Y : Draws (Space ProductArm) ProductArm State,
        Samples initial X P ∧ Samples sparse Y P ∧
        rewardLaw X P ≠ rewardLaw Y P ∧ learningLaw X P ≠ learningLaw Y P ∧
        observationLaw initial X P ≠ observationLaw sparse Y P ∧
        jointLaw initial interior.2.1 X P ≠ jointLaw sparse interior.2.2.2 Y P := by
  obtain ⟨hc,hp,hf,hw⟩ := changed_welfare_with_greater_profit (equilibriumBranch market)
  obtain ⟨X,hX⟩ := realize initial
  obtain ⟨Y,hY⟩ := realize sparse
  obtain ⟨hr,hl⟩ := different_laws hX hY
  exact ⟨preserved,hc,hp,hf,hw,X,Y,hX,hY,hr,hl,full_laws hX hY⟩

end CQL.Prominence.PolicyLaw
