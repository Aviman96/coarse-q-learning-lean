module

public import CQL.MenuRewards.Transition
public import CQL.Probability.ObservedHistory
public import Mathlib.Probability.Kernel.CondDistrib
public import CQL.Examples.CycleAttainmentSampling

/-!
# Realization and uniqueness on observed histories

Only conditional probabilities on events observed by the learner
are required for the comparison law. Fresh draws at all pairs
supply one realization even when only one pair is ever observed.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
namespace CQL.MenuRewards.Data
open Probability Cycling.Robust.Attainment.Sampling

section Stages

variable {A S : Type*} [DecidableEq A] [Fintype A] [DecidableEq S] [Fintype S]
  [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace A] [MeasurableSingletonClass A]
  (D : Data A S) {Ω : Type*} {F : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- Compute the observed kernel directly from four conditional draws on the
original menus and arms. F can be the actual observed past at any date.
The last assumption concerns just the selected payoff. -/
theorem staged_step (β : Sensitivity) (hF : F ≤ mΩ)
    {v : Ω → Valuation S} (hv : Measurable[F] v)
    {m : Ω → PhysicalMenu A} {c : Ω → S} {a : Ω → A} {r : Ω → ℝ}
    (hm : Measurable m) (hc : Measurable c) (ha : Measurable a)
    (menu : HasStepLaw P F m (fun _ => ∑ p, ENNReal.ofReal (D.mass p) • Measure.dirac p))
    (choice : HasStepLaw P (F ⊔ information m) c
      (fun x => classLaw β (v x) ((m x).val.image D.label)))
    (arm : HasStepLaw P (F ⊔ information m ⊔ information c) a
      (fun x => ∑ i ∈ representatives D.label (m x) (c x),
        ENNReal.ofReal (1 / ((representatives D.label (m x) (c x)).card : ℝ)) • Measure.dirac i))
    (fresh : HasStepLaw P (F ⊔ information m ⊔ information c ⊔ information a) r
      (fun x => D.law (m x) (a x))) :
    HasStepLaw P F (fun x => ((m x).val.image D.label,c x,r x)) (fun x => D.experiment β (v x)) := by
  let G := F ⊔ information m
  let H := G ⊔ information c
  let I := H ⊔ information a
  let _ : MeasurableSpace Ω := mΩ
  have hG : G ≤ mΩ := sup_le hF hm.comap_le
  have hH : H ≤ mΩ := sup_le hG hc.comap_le
  have hI : I ≤ mΩ := sup_le hH ha.comap_le
  have gm : Measurable[G] m := (comap_measurable m).mono le_sup_right le_rfl
  have hm' : Measurable[H] m := gm.mono le_sup_left le_rfl
  have hc' : Measurable[H] c := (comap_measurable c).mono le_sup_right le_rfl
  let tag (j : PhysicalMenu A × S) (u : ℝ) : Observation S := (j.1.val.image D.label,j.2,u)
  let R (j : PhysicalMenu A × S) (i : A) := (D.law j.1 i).map (tag j)
  let U (j : PhysicalMenu A × S) := ∑ i ∈ representatives D.label j.1 j.2,
    ENNReal.ofReal (1 / ((representatives D.label j.1 j.2).card : ℝ)) • R j i
  have hr : HasStepLaw P I (fun x => tag (m x,c x) (r x))
      (fun x => R (m x,c x) (a x)) :=
    HasStepLaw.selectFinite (J := fun x => (m x,c x)) hI
      ((hm'.prodMk hc').mono le_sup_left le_rfl)
      (K := fun j x => (D.law (m x) (a x)).map (tag j))
      (Z := fun j => tag j ∘ r)
      (fun j => fresh.map (f := tag j) (by unfold tag; fun_prop))
  have hA := HasStepLaw.eliminateFinite hH ha arm (K := fun i x => R (m x,c x) i)
    (fun i B _ => (Measurable.of_discrete (f := fun j => R j i B)).comp (hm'.prodMk hc')) hr
  have row (p : PhysicalMenu A) (s : S) (i : A) :
      (∑ j ∈ representatives D.label p s, ENNReal.ofReal
        (1 / ((representatives D.label p s).card : ℝ)) • (Measure.dirac j : Measure A)) {i} =
      if i ∈ representatives D.label p s then
        ENNReal.ofReal (1 / ((representatives D.label p s).card : ℝ)) else 0 := by
    simp [sum_apply, smul_apply, Set.indicator,smul_eq_mul,mul_ite]
  simp only [row,ite_smul,zero_smul,← Finset.sum_filter,Finset.filter_mem_eq_inter,
    Finset.univ_inter] at hA
  change HasStepLaw P H _ (fun x => U (m x,c x)) at hA
  have hC := HasStepLaw.eliminateFinite hG hc choice (K := fun s x => U (m x,s))
    (fun s B _ => (Measurable.of_discrete (f := fun p => U (p,s) B)).comp gm) hA
  simp only [classLaw_singleton] at hC
  have hM := HasStepLaw.eliminateFinite hF hm menu
    (K := fun p x => ∑ s : S, ENNReal.ofReal (logit β (v x) (p.val.image D.label) s) • U (p,s))
    (fun p B _ => ?_) hC
  · have pm (p : PhysicalMenu A) :
        (∑ q, ENNReal.ofReal (D.mass q) • (Measure.dirac q : Measure (PhysicalMenu A))) {p} =
          ENNReal.ofReal (D.mass p) := by
      simp [sum_apply,smul_apply,Set.indicator,smul_eq_mul,mul_ite]
    simpa only [pm,U,R,tag,experiment,Finset.smul_sum,smul_smul,
      ENNReal.ofReal_mul (D.nonneg _),ENNReal.ofReal_mul (logit_nonneg _ _ _ _),
      mul_assoc] using hM
  · simp only [sum_apply,smul_apply,smul_eq_mul]
    exact Finset.measurable_fun_sum _ fun s _ =>
      (((measurable_logit β _ s).comp hv).ennreal_ofReal).mul measurable_const

end Stages

/-- On the canonical standard Borel realization, conditioning the underlying
sample on its observations yields a sample above almost every history.
This transfers even path properties whose measurability was not assumed. -/
private theorem image_event {Ω E : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [Nonempty Ω] [MeasurableSpace E] [MeasurableEq E]
    {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → E} (hf : Measurable f)
    {p : E → Prop} (hp : ∀ᵐ x ∂μ, p (f x)) : ∀ᵐ z ∂μ.map f, p z := by
  let J := μ.map fun x => (f x,id x)
  have hs : J.map Prod.snd = μ := by
    unfold J
    rw [Measure.map_map measurable_snd (hf.prodMk measurable_id)]
    exact Measure.map_id
  have hg : ∀ᵐ z ∂J, z.1 = f z.2 :=
    (ae_map_iff (hf.prodMk measurable_id).aemeasurable
      (measurableSet_eq_fun measurable_fst (hf.comp measurable_snd))).mpr
      (.of_forall fun _ => rfl)
  have he : ∀ᵐ z ∂J, p (f z.2) := by
    apply ae_of_ae_map (p := fun y => p (f y)) measurable_snd.aemeasurable
    rwa [hs]
  have hj : ∀ᵐ z ∂(μ.map f) ⊗ₘ condDistrib id f μ, p z.1 := by
    rw [compProd_map_condDistrib hf.aemeasurable aemeasurable_id]
    filter_upwards [hg,he] with z h h' using h.symm ▸ h'
  filter_upwards [Measure.ae_ae_of_ae_compProd hj] with y hy
  exact hy.exists.choose_spec

variable {A S : Type*} [DecidableEq A] [Fintype A] [DecidableEq S] [Fintype S]
  [MeasurableSpace S] (D : Data A S)
  {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {β : Sensitivity} {κ : Prior S} {v₀ : Valuation S}
  {P : Measure Ω} {Q : Measure Ω'} {Y : ℕ → Ω → Observation S} {Z : ℕ → Ω' → Observation S}

/-- The next observation has the physical-menu experiment's law given the
actual observed past. This definition uses only the original primitives. -/
structure Conditional (Y : ℕ → Ω → Observation S) (P : Measure Ω)
    (β : Sensitivity) (κ : Prior S) (v₀ : Valuation S) : Prop where
  measurable : ∀ k, Measurable (Y k)
  step : ∀ k, HasStepLaw P (historyInfo Y k) (Y k)
    (fun x => D.experiment β (valueAtHistory κ v₀ (past Y k x)))

variable {D}

theorem unique [MeasurableSingletonClass S] [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (h : D.Conditional Y P β κ v₀) (h' : D.Conditional Z Q β κ v₀) :
    (∀ k, P.map (past Y k) = Q.map (past Z k)) ∧
    P.map (fun x k => Y k x) = Q.map (fun x k => Z k x) :=
  history_law_unique P Q _ _ h.measurable h'.measurable
    (fun _ z => D.experiment β (valueAtHistory κ v₀ z))
    (fun k => (D.measurable_experiment β).comp (measurable_valueAtHistory κ v₀ k))
    h.step h'.step

/-- An almost sure statement about the whole path can be checked in a
standard Borel realization. The target space need not be standard Borel. -/
theorem Conditional.transfer [MeasurableSingletonClass S] [IsProbabilityMeasure P]
    [StandardBorelSpace Ω'] [Nonempty Ω'] [IsProbabilityMeasure Q]
    (h : D.Conditional Y P β κ v₀) (h' : D.Conditional Z Q β κ v₀)
    {p : (ℕ → Observation S) → Prop} (hp : ∀ᵐ x ∂Q, p (fun k => Z k x)) :
    ∀ᵐ x ∂P, p (fun k => Y k x) := by
  apply ae_of_ae_map (p := p) (measurable_pi_iff.mpr h.measurable).aemeasurable
  rw [(unique h h').2]
  exact image_event (measurable_pi_iff.mpr h'.measurable) hp

variable [MeasurableSpace A]

theorem conditional {X : Draws Ω (Arm A) S}
    (h : ObjectiveSampling D.model D.rewards X P β κ v₀) :
    D.Conditional (observed D.model X) P β κ v₀ := by
  refine ⟨h.observedMeasurable, fun k => ?_⟩
  simp only [D.experiment_eq]
  exact h.observedStepLaw k

variable (D) [MeasurableSingletonClass A] [MeasurableSingletonClass S]

theorem realize (β : Sensitivity) (κ : Prior S) (v₀ : Valuation S) :
    ∃ X : Draws (Space (Arm A)) (Arm A) S,
      ObjectiveSampling D.model D.rewards X (Cycling.Robust.Attainment.Sampling.law (Arm A)) β κ v₀ ∧
      D.Conditional (observed D.model X) (Cycling.Robust.Attainment.Sampling.law (Arm A)) β κ v₀ := by
  obtain ⟨p,_⟩ := D.exists_supported
  obtain ⟨a,_⟩ := p.property
  let : Nonempty (Arm A) := ⟨p,a⟩
  let : Nonempty S := ⟨D.label a⟩
  obtain ⟨X,hX⟩ := exists_sampling D.model D.rewards β κ v₀
  exact ⟨X,hX,conditional hX⟩

end CQL.MenuRewards.Data
