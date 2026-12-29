module

public import CQL.Probability.ConditionFinite
public import CQL.Probability.ObservedMarginals
public import CQL.Probability.ObservedHistory

/-!
# The objective process realizes the three reduced sampling stages

Appendix A, lines 143–159 (physical PDF page 48). Disintegrating on the
observed menu and chosen class gives the stationary reward mixture even
when the objective state retains the identity of the chosen alternative.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace CQL.Probability

variable {A S Ω : Type*} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
variable [MeasurableSpace A] [MeasurableSpace S] [mΩ : MeasurableSpace Ω]
variable {D : ObjectiveModel A S} {R : RewardLaws A} {X : Draws Ω A S} {P : Measure Ω}
variable {β : Sensitivity} {κ : Prior S} {v₀ : Valuation S}

theorem ObjectiveSampling.supportedArm (h : ObjectiveSampling D R X P β κ v₀) :
    ∀ᵐ x ∂P, ∀ k, X.arm k x ∈ representatives D.classOf (X.menu k x) (X.choice k x) := by
  let := h.classDiscrete
  let := h.armDiscrete
  rw [ae_all_iff]
  intro k
  have hmc : Measurable[afterClass X k] (fun x => (X.menu k x,X.choice k x)) :=
    ((menuKnown X k).mono le_sup_left le_rfl).prodMk (classKnown X k)
  have hAC : afterClass X k ≤ mΩ := le_sup_left.trans (h.beforeReward_le k)
  have hgood (a : A) : ∀ᵐ x ∂P, ¬(a ∉ representatives D.classOf (X.menu k x) (X.choice k x) ∧ X.arm k x = a) := by
    let U := {x | a ∉ representatives D.classOf (X.menu k x) (X.choice k x)}
    have hU : MeasurableSet[afterClass X k] U :=
      hmc (MeasurableSet.of_discrete (s := {ps : PhysicalMenu A × S | a ∉ representatives D.classOf ps.1 ps.2}))
    apply ae_iff.mpr
    change P {x | ¬¬(a ∉ representatives D.classOf (X.menu k x) (X.choice k x) ∧ X.arm k x = a)} = 0
    simp only [not_not]
    change P (U ∩ X.arm k ⁻¹' {a}) = 0
    rw [((h.implement k) {a} (measurableSet_singleton _)).2 U hU]
    calc
      _ = ∫⁻ _ in U, (0 : ℝ≥0∞) ∂P :=
        setLIntegral_congr_fun (hAC _ hU) fun x hx => by
          simp [representativeLaw_singleton, D.implementation.zero_of_notMem _ _ _ (show a ∉ _ from hx)]
      _ = 0 := by simp
  filter_upwards [ae_all_iff.mpr hgood] with x hx
  by_contra hn
  exact hx (X.arm k x) ⟨hn,rfl⟩

theorem ObjectiveSampling.reducedSampling (h : ObjectiveSampling D R X P β κ v₀) :
    ReducedSampling D R P β κ v₀ (observed D X) := by
  let := h.classDiscrete
  let Y := observed D X
  have hrows (k : ℕ) :
      HasStepLaw P (historyInfo Y k) (fun x => (Y k x).1) (fun _ => reducedMenuLaw D) := by
    have hmap := (h.observedStepLaw k).map (measurable_fst (α := Finset S) (β := S × ℝ))
    simpa only [reducedStep_menu_marginal, Function.comp_def, Y] using hmap
  refine ⟨h.observedMeasurable,hrows,?_,?_⟩
  · intro k
    let V (x : Ω) := valueAtHistory κ v₀ (past Y k x)
    have hV : Measurable[historyInfo Y k] V := (measurable_valueAtHistory κ v₀ k).comp (comap_measurable _)
    apply HasStepLaw.givenFinite (K := fun w x => classLaw β (V x) w) (W := fun _ => reducedMenuLaw D)
      (measurable_past h.observedMeasurable k).comap_le (h.observedMeasurable k).fst (hrows k)
    · intro w B hB
      unfold classLaw
      simp only [sum_apply, smul_apply, smul_eq_mul]
      exact Finset.measurable_fun_sum _ fun s _ => (((measurable_logit β _ s).comp hV).ennreal_ofReal).mul
        measurable_const
    · intro w B hB H hH
      let C := ({w} : Set (Finset S)) ×ˢ (B ×ˢ (univ : Set ℝ))
      have hC : MeasurableSet C := (measurableSet_singleton w).prod (hB.prod (MeasurableSet.univ (α := ℝ)))
      have he : (H ∩ (fun x => (Y k x).1) ⁻¹' {w}) ∩ (fun x => (Y k x).2.1) ⁻¹' B = H ∩ Y k ⁻¹' C := by
        ext x; simp [C, and_assoc]
      rw [he, (h.observedStepLaw k C hC).2 H hH]
      simp only [C, reducedStep_menu_choice D R _ _ _ hB, reducedMenuLaw_singleton, V, Y]
  · intro k
    let V (x : Ω) := valueAtHistory κ v₀ (past Y k x)
    let g (z : Observation S) := (z.1,z.2.1)
    have hg : Measurable g := measurable_fst.prodMk measurable_snd.fst
    have hW := (h.observedStepLaw k).map hg
    apply HasStepLaw.givenFinite (J := fun x => g (Y k x)) (W := fun x => (reducedStep D R β (V x)).map g)
      (K := fun i _ => mixture D R i.1 i.2) (measurable_past h.observedMeasurable k).comap_le
      (hg.comp (h.observedMeasurable k)) hW (fun _ _ _ => measurable_const)
    intro i B hB H hH
    let C := ({i.1} : Set (Finset S)) ×ˢ (({i.2} : Set S) ×ˢ B)
    have hC : MeasurableSet C := (measurableSet_singleton i.1).prod ((measurableSet_singleton i.2).prod hB)
    have he : (H ∩ (fun x => g (Y k x)) ⁻¹' {i}) ∩ (fun x => (Y k x).2.2) ⁻¹' B = H ∩ Y k ⁻¹' C := by
      ext x; simp [C,g,Prod.ext_iff,and_assoc]
    rw [he, (h.observedStepLaw k C hC).2 H hH]
    simp only [C, reducedStep_menu_choice_reward D R _ _ _ _ hB, g, reducedStep_pair_weight, V, Y]

end CQL.Probability
