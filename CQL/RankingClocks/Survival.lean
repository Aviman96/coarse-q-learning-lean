module

public import CQL.RankingClocks.Resample
import Mathlib.Tactic.Ring

/-! # The survival factors and the first-arrival density -/

@[expose] public section
noncomputable section
namespace CQL.RankingClocks
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

theorem survival {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) :
    expMeasure r (Ioi t) = ENNReal.ofReal (Real.exp (-(r*t))) := by
  let := isProbabilityMeasure_expMeasure hr
  have he := cdf_expMeasure_eq hr t
  rw [cdf_eq_real,ite_eq_left ht] at he
  rw [← ofReal_measureReal,← compl_Iic,probReal_compl_eq_one_sub measurableSet_Iic,he,
    sub_sub_cancel]

variable {S : Type*} [DecidableEq S]
    {r : S → ℝ} {m : Finset S} {i : S}

omit [DecidableEq S] in
theorem survival_prod (hr : ∀ i, 0 < r i) (m : Finset S) {t : ℝ} (ht : 0 ≤ t) :
    ∏ j ∈ m, expMeasure (r j) (Ioi t) =
      ENNReal.ofReal (Real.exp (-((∑ j ∈ m, r j)*t))) := by
  simp only [survival (hr _) ht,Finset.sum_mul,← Finset.sum_neg_distrib,Real.exp_sum]
  exact (ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le).symm

theorem win_density (hr : ∀ i, 0 < r i) (hi : i ∈ m) (t : ℝ) :
    exponentialPDF (r i) t * (∏ j ∈ m.erase i, expMeasure (r j) (Ioi t)) =
      ENNReal.ofReal (r i / (∑ j ∈ m, r j)) * exponentialPDF (∑ j ∈ m, r j) t := by
  rcases lt_or_ge t 0 with ht|ht
  · rw [exponentialPDF_of_neg ht,exponentialPDF_of_neg ht,zero_mul,mul_zero]
  have hs : 0 < ∑ j ∈ m, r j := Finset.sum_pos (fun j _ => hr j) ⟨i,hi⟩
  rw [survival_prod hr _ ht,exponentialPDF_of_nonneg ht,exponentialPDF_of_nonneg ht,
    ← ENNReal.ofReal_mul (mul_nonneg (hr i).le (Real.exp_pos _).le),
    ← ENNReal.ofReal_mul (div_pos (hr i) hs).le]
  have hsum : ∑ j ∈ m, r j = r i + ∑ j ∈ m.erase i, r j :=
    (Finset.add_sum_erase m r hi).symm
  rw [← mul_assoc (r i / ∑ j ∈ m, r j),div_mul_cancel₀ _ hs.ne',mul_assoc,← Real.exp_add,hsum]
  ring_nf

theorem race_integral (hr : ∀ i, 0 < r i) (hi : i ∈ m) :
    (∫⁻ t, (∏ j ∈ m.erase i, expMeasure (r j) (Ioi t)) ∂expMeasure (r i)) =
      ENNReal.ofReal (r i / ∑ j ∈ m, r j) := by
  let g := fun t : ℝ => ∏ j ∈ m.erase i, expMeasure (r j) (Ioi t)
  have hg : Measurable g := by
    apply Finset.measurable_fun_prod
    intro j _
    exact (show Antitone (fun t : ℝ => expMeasure (r j) (Ioi t)) from
      fun _ _ h => measure_mono (Ioi_subset_Ioi h)).measurable
  have hf : Measurable (exponentialPDF (r i)) :=
    (measurable_exponentialPDFReal _).ennreal_ofReal
  change (∫⁻ t, g t ∂volume.withDensity (exponentialPDF (r i))) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ hf hg]
  have he : exponentialPDF (r i) * g =
      fun t => ENNReal.ofReal (r i / ∑ j ∈ m, r j) * exponentialPDF (∑ j ∈ m, r j) t :=
    funext (win_density hr hi)
  have hs : 0 < ∑ j ∈ m, r j := Finset.sum_pos (fun j _ => hr j) ⟨i,hi⟩
  have hp : Measurable (exponentialPDF (∑ j ∈ m, r j)) :=
    (measurable_exponentialPDFReal _).ennreal_ofReal
  rw [he]
  change (∫⁻ t, ENNReal.ofReal (r i / ∑ j ∈ m, r j) * exponentialPDF (∑ j ∈ m, r j) t) = _
  rw [lintegral_const_mul _ hp,lintegral_exponentialPDF_eq_one hs,mul_one]

end CQL.RankingClocks
