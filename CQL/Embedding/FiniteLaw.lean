module

public import CQL.Probability.StepLaw
public import CQL.Probability.ObservedInformation
public import CQL.Probability.ConditionFinite

/-!
# Finite conditional draws

Elementary finite-law tools used to verify every stage of the sampling
model after thinning, including independence of the sequence of menus.
-/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace CQL.Embedding
open Probability

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

theorem finite_event {I : Type*} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    {Y : Ω → I} (hm : Measurable Y) {H J : Set Ω} {L : Ω → Measure I}
    (hL : ∀ i, Measurable (fun x => L x {i}))
    (h : ∀ i, P (H ∩ Y ⁻¹' {i}) = ∫⁻ x in J, L x {i} ∂P)
    (B : Set I) (hB : MeasurableSet B) :
    P (H ∩ Y ⁻¹' B) = ∫⁻ x in J, L x B ∂P := by
  classical
  have he (x : Ω) : L x B = ∑ i ∈ B.toFinset, L x {i} := by
    simp
  have hs := sum_measure_preimage_singleton (μ := P.restrict H) (f := Y) B.toFinset
    (fun i _ => hm (measurableSet_singleton i))
  simp only [Measure.restrict_apply (hm (measurableSet_singleton _)), Set.coe_toFinset,
    Measure.restrict_apply (hm hB), inter_comm _ H] at hs
  rw [← hs]
  simp_rw [he, h]
  exact (lintegral_finsetSum B.toFinset (fun i _ => hL i)).symm

theorem iid_of_step [IsProbabilityMeasure P] {I : Type*} [MeasurableSpace I]
    {Y : ℕ → Ω → I} {L : Measure I}
    (h : ∀ n, HasStepLaw P (historyInfo Y n) (Y n) (fun _ => L)) :
    iIndepFun Y P := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro s B
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s hs ih =>
    intro hB
    have ha := hB a (Finset.mem_insert_self _ _)
    have hBs := fun i hi => hB i (Finset.mem_insert_of_mem hi)
    let H := ⋂ i ∈ s, Y i ⁻¹' B i
    have hH : MeasurableSet[historyInfo Y a] H := by
      let : MeasurableSpace Ω := historyInfo Y a
      exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun hi =>
        historyInfo_eval Y (hs i hi) (hBs i hi)
    have hA : P (Y a ⁻¹' B a) = L (B a) := by
      simpa using (h a (B a) ha).2 univ MeasurableSet.univ
    have hh := (h a (B a) ha).2 H hH
    rw [setLIntegral_const, ← hA, show P H = _ from ih hBs, inter_comm] at hh
    rw [Finset.prod_insert (fun h => lt_irrefl _ (hs _ h))]
    simpa only [Finset.set_biInter_insert, H] using hh

theorem independent_constants [IsProbabilityMeasure P] {I E : Type*} [MeasurableSpace E]
    (c : I → E) : iIndepFun (fun i (_ : Ω) => c i) P := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro s B _
  by_cases h : ∀ i ∈ s, c i ∈ B i
  · have hi (i) (hi : i ∈ s) : (fun _ : Ω => c i) ⁻¹' B i = univ := by
      ext x
      simp [h i hi]
    rw [Finset.prod_eq_one (fun i hmem => by rw [hi i hmem, measure_univ])]
    exact (congrArg P (show (⋂ i ∈ s, (fun _ : Ω => c i) ⁻¹' B i) = univ from
      eq_univ_of_forall (fun _ => mem_iInter₂.mpr fun i hmem => h i hmem))).trans measure_univ
  · push Not at h
    obtain ⟨i,hi,hn⟩ := h
    have he : (fun _ : Ω => c i) ⁻¹' B i = ∅ := by ext; simp [hn]
    rw [Finset.prod_eq_zero hi (by rw [he, measure_empty])]
    exact measure_mono_null (iInter₂_subset i hi) (by rw [he, measure_empty])

end CQL.Embedding
