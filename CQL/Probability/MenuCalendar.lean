module

public import CQL.Probability.ObjectiveTransition
public import Mathlib.Probability.StrongLaw
import CQL.Probability.ObservedInformation

/-! The empirical distribution of actual physical menus and feasibility of
each implemented objective observation under the original sampling primitives. -/

@[expose] public section
noncomputable section
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology
namespace CQL.Probability
variable {A S Ω : Type*} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
  [MeasurableSpace A] [MeasurableSpace S] [MeasurableSpace Ω]
  {D : ObjectiveModel A S} {β : Sensitivity} {R : RewardLaws A}
  {X : Draws Ω A S} {P : Measure Ω} [IsProbabilityMeasure P] {κ : Prior S} {v₀ : Valuation S}

theorem ObjectiveSampling.menuLaw (h : ObjectiveSampling D R X P β κ v₀) (k : ℕ) :
    HasLaw (X.menu k) (physicalMenuLaw D) P := by
  refine ⟨(h.menuMeasurable k).aemeasurable,?_⟩
  ext B hB
  rw [Measure.map_apply (h.menuMeasurable k) hB]
  simpa using ((h.drawMenu k B hB).2 univ MeasurableSet.univ)

/-- Every signed statistic of the finite physical menu has the
calendar-time limit supplied by its original stationary draw law. -/
theorem ObjectiveSampling.menu_average (h : ObjectiveSampling D R X P β κ v₀)
    (f : PhysicalMenu A → ℝ) :
    ∀ᵐ x ∂P, Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, f (X.menu k x))/n)
      atTop (𝓝 (∑ p, D.mass p*f p)) := by
  have hf : Measurable f := Measurable.of_discrete
  have hi : Integrable (f ∘ X.menu 0) P := Integrable.of_bound ((hf.comp (h.menuMeasurable 0)).aestronglyMeasurable)
    (∑ p, ‖f p‖) (.of_forall fun x => Finset.single_le_sum (fun p _ => norm_nonneg (f p)) (Finset.mem_univ _))
  have law := strong_law_ae_real (fun k => f ∘ X.menu k) hi
    (fun _ _ hij => (h.independentMenus.indepFun hij).comp hf hf)
    (fun k => ((h.menuLaw k).identDistrib (h.menuLaw 0)).comp hf)
  have he := (h.menuLaw 0).integral_comp hf.aestronglyMeasurable
  have formula : (∫ p, f p ∂physicalMenuLaw D) = ∑ p, D.mass p*f p := by
    unfold physicalMenuLaw
    rw [integral_finsetSum_measure (fun p _ => (integrable_dirac (f:=f) (a:=p) (by simp)).smul_measure ENNReal.ofReal_ne_top)]
    simp [integral_smul_measure,D.mass_nonneg]
  rw [he,formula] at law
  exact law

theorem ObjectiveSampling.positiveMenus (h : ObjectiveSampling D R X P β κ v₀) :
    ∀ᵐ x ∂P, ∀ k, 0 < D.mass (X.menu k x) := by
  rw [ae_all_iff]; intro k
  apply ((h.menuLaw k).ae_iff (p:=fun p => 0 < D.mass p) Measurable.of_discrete).mpr
  rw [ae_iff]
  unfold physicalMenuLaw
  simp only [sum_apply,smul_apply,smul_eq_mul]
  apply Finset.sum_eq_zero
  intro p _
  by_cases hp : 0 < D.mass p
  · simp [Measure.dirac_apply' _ MeasurableSet.of_discrete,hp]
  · simp [(le_of_not_gt hp).antisymm (D.mass_nonneg p)]

omit [IsProbabilityMeasure P] in
/-- On one common event every implemented alternative was in the actual
physical menu and represented the class selected on that date. -/
theorem ObjectiveSampling.implemented (h : ObjectiveSampling D R X P β κ v₀) :
    ∀ᵐ x ∂P, ∀ k, X.arm k x ∈ representatives D.classOf (X.menu k x) (X.choice k x) := by
  let := h.armDiscrete
  let := h.classDiscrete
  let bad : Set (ObjectiveObservation A S) := {y | y.2.2.1 ∉ representatives D.classOf y.1 y.2.1}
  have mb : MeasurableSet bad :=
    (measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd.fst))
      (show MeasurableSet {t : PhysicalMenu A × S × A | t.2.2 ∉ representatives D.classOf t.1 t.2.1} from MeasurableSet.of_discrete)
  have zero (v : Valuation S) : physicalStep D R β v bad = 0 := by
    unfold physicalStep
    simp only [sum_apply,smul_apply,smul_eq_mul]
    refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun a ha => ?_
    have tag : Measurable (fun r : ℝ => (p,s,a,r)) := by fun_prop
    rw [Measure.map_apply tag mb]
    have empty : (fun r : ℝ => (p,s,a,r)) ⁻¹' bad = ∅ := by ext r; simp [bad,ha]
    simp [empty]
  rw [ae_all_iff]
  intro k
  rw [ae_iff]
  change P ((physical X k) ⁻¹' bad) = 0
  simpa only [univ_inter,zero,lintegral_zero] using ((h.physicalStepLaw k) bad mb).2 univ MeasurableSet.univ

end CQL.Probability
