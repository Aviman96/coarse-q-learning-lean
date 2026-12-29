module

public import CQL.Probability.MaximalSums
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Tactic.Linarith

/-!
# Choosing a positive history with uniformly small loss

Antitone cylinder events suffice. The initial cylinder is further
restricted using its conditional failure probability. Every subsequent
measurable refinement then enjoys the same relative bound.
-/

@[expose] public section
noncomputable section
namespace CQL.Avoidance
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℕ mΩ}

theorem history_refinement {H : MeasurableSpace Ω} (hH : H ≤ mΩ)
    {A B : Set Ω} (hA : MeasurableSet[H] A) (hB : MeasurableSet[mΩ] B) {η : ℝ}
    (hm : P.real (A ∩ B) < η * P.real A) :
    ∃ E, MeasurableSet[H] E ∧ 0 < P.real E ∧
      ∀ U ⊆ E, MeasurableSet[H] U → P.real (U ∩ B) ≤ η * P.real U := by
  let Z := B.indicator (fun _ => (1 : ℝ))
  let q := P[Z | H]
  have hi : Integrable Z P := (integrable_const _).indicator hB
  have he (U : Set Ω) (hU : MeasurableSet[H] U) :
      (∫ x in U, q x ∂P) = P.real (U ∩ B) := by
    unfold q
    rw [setIntegral_condExp hH hi hU]
    unfold Z
    rw [setIntegral_indicator hB,setIntegral_const,smul_eq_mul,mul_one]
  let E := A ∩ {x | q x < η}
  have hE : MeasurableSet[H] E := by
    let : MeasurableSpace Ω := H
    exact hA.inter (measurableSet_lt stronglyMeasurable_condExp.measurable measurable_const)
  refine ⟨E,hE,?_,?_⟩
  · by_contra! h
    have hz : P E = 0 := (measureReal_eq_zero_iff).mp (le_antisymm h measureReal_nonneg)
    have ht : ∀ᵐ x ∂P, x ∉ E := by simpa [ae_iff] using hz
    have hg : (fun _ => η) ≤ᵐ[P.restrict A] q := by
      filter_upwards [ae_restrict_of_ae ht,ae_restrict_mem (hH _ hA)] with x hx hx'
      exact le_of_not_gt (fun hl => hx ⟨hx',hl⟩)
    have hu := integral_mono_ae (integrable_const η) integrable_condExp.integrableOn hg
    rw [he _ hA,setIntegral_const,smul_eq_mul,mul_comm] at hu
    exact hm.not_ge hu
  · intro U hu hU
    rw [← he U hU]
    have hg : q ≤ᵐ[P.restrict U] fun _ => η := by
      filter_upwards [ae_restrict_mem (hH _ hU)] with x hx
      exact le_of_lt (hu hx).2
    exact (integral_mono_ae integrable_condExp.integrableOn (integrable_const η) hg).trans_eq
      (by rw [setIntegral_const,smul_eq_mul,mul_comm])

theorem positive_history {A : ℕ → Set Ω} (hA : ∀ n, MeasurableSet[F n] (A n))
    (ha : Antitone A) (hp : 0 < P.real (⋂ n, A n)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, ∃ E, MeasurableSet[F n] E ∧ 0 < P.real E ∧
      ∀ U ⊆ E, MeasurableSet[F n] U →
        P.real (U ∩ (⋂ k, A k)ᶜ) ≤ η * P.real U := by
  let G := ⋂ n, A n
  have hm (n : ℕ) : MeasurableSet (A n) := F.le n _ (hA n)
  have hg : MeasurableSet G := MeasurableSet.iInter hm
  have ht : Tendsto (fun n => P.real (A n)) atTop (𝓝 (P.real G)) :=
    (ENNReal.tendsto_toReal (measure_ne_top P G)).comp
      (tendsto_measure_iInter_atTop (fun n => (hm n).nullMeasurableSet) ha
        ⟨0,measure_ne_top P _⟩)
  filter_upwards [ht.eventually (gt_mem_nhds (lt_add_of_pos_right _ (mul_pos hη hp)))]
    with n hn
  apply history_refinement (F.le n) (hA n) hg.compl
  change P.real (A n \ G) < η * P.real (A n)
  have hs : G ⊆ A n := iInter_subset A n
  rw [measureReal_sdiff hs hg]
  exact (sub_lt_iff_lt_add'.mpr hn).trans_le
    (mul_le_mul_of_nonneg_left (measureReal_mono hs) hη.le)

end CQL.Avoidance
