module

public import CQL.Bayesian.DirichletProduct
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Real moments and squared prediction error

All estimates hold at the boundary of the target simplex. The
shape parameters of a Dirichlet law remain strictly positive.
-/

@[expose] public section
noncomputable section
namespace CQL.Bayesian
open MeasureTheory Filter Set
open scoped ENNReal

variable {S Y : Type*} [Fintype S] [Fintype Y] [DecidableEq S] [DecidableEq Y]
    {a : S → Y → ℝ} {P : Measure (S → Y → ℝ)}

omit [DecidableEq S] [DecidableEq Y] [Fintype S] in
theorem predictive_le_one (ha : PositiveShapes a) (i : S) (j : Y) :
    predictive a i j ≤ 1 := by
  let _ : Nonempty Y := ⟨j⟩
  rw [predictive,div_le_iff₀ (ha.mass i),one_mul]
  exact Finset.single_le_sum (f := a i) (fun y _ => (ha i y).le) (Finset.mem_univ _)

omit [DecidableEq S] [DecidableEq Y] [Fintype S] in
theorem predictive_total [Nonempty Y] (ha : PositiveShapes a) (i : S) :
    ∑ j, predictive a i j = 1 := by
  unfold predictive
  rw [← Finset.sum_div]
  exact div_self (ha.mass i).ne'

namespace ProductPrior

omit [DecidableEq S] in
theorem coord_integrable (h : ProductPrior a P) (ha : PositiveShapes a) (i : S) (j : Y) :
    Integrable (fun q => q i j) P ∧ Integrable (fun q => (q i j)^2) P := by
  let _ := h.probability ha
  have hm : Measurable (fun q : S → Y → ℝ => q i j) :=
    (measurable_pi_apply j).comp (measurable_pi_apply i)
  constructor
  · apply (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
    filter_upwards [h.interior ha] with q hq
    rw [Real.norm_eq_abs,abs_of_pos ((hq i).positive j)]
    exact (hq i).le_one j
  · apply (integrable_const (1 : ℝ)).mono' (hm.pow_const 2).aestronglyMeasurable
    filter_upwards [h.interior ha] with q hq
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    have h₀ := (hq i).positive j
    have h₁ := (hq i).le_one j
    change q i j ^ 2 ≤ 1
    nlinarith

theorem real_mean (h : ProductPrior a P) (ha : PositiveShapes a) (i : S) (j : Y) :
    ∫ q, q i j ∂P = predictive a i j := by
  have hn : 0 ≤ᵐ[P] (fun q => q i j) :=
    (h.interior ha).mono fun _ hq => ((hq i).positive j).le
  rw [integral_eq_lintegral_of_nonneg_ae hn (h.coord_integrable ha i j).1.aestronglyMeasurable,
    h.mean ha,ENNReal.toReal_ofReal (ha.predictive i j).le]

theorem real_second (h : ProductPrior a P) (ha : PositiveShapes a) (i : S) (j : Y) :
    ∫ q, (q i j)^2 ∂P = predictive a i j * ((a i j + 1)/(shapeMass a i + 1)) := by
  let _ : Nonempty Y := ⟨j⟩
  have hn : 0 ≤ᵐ[P] (fun q => (q i j)^2) := Eventually.of_forall fun _ => sq_nonneg _
  have he : ∫⁻ q, ENNReal.ofReal ((q i j)^2) ∂P =
      ∫⁻ q, ENNReal.ofReal (q i j) * ENNReal.ofReal (q i j) ∂P := by
    apply lintegral_congr_ae
    filter_upwards [h.interior ha] with q hq
    rw [sq, ENNReal.ofReal_mul ((hq i).positive j).le]
  have hp := div_pos (add_pos (ha i j) one_pos) (add_pos (ha.mass i) one_pos)
  rw [integral_eq_lintegral_of_nonneg_ae hn (h.coord_integrable ha i j).2.aestronglyMeasurable,
    he,h.second ha,ENNReal.toReal_mul,ENNReal.toReal_ofReal (ha.predictive i j).le,
    ENNReal.toReal_ofReal hp.le]

omit [DecidableEq S] in
theorem error_integrable (h : ProductPrior a P) (ha : PositiveShapes a) (i : S) (j : Y) (r : ℝ) :
    Integrable (fun q => (q i j - r)^2) P := by
  let _ := h.probability ha
  obtain ⟨hu,hv⟩ := h.coord_integrable ha i j
  have he : (fun q : S → Y → ℝ => (q i j - r)^2) =
      fun q => (q i j)^2 - (2*r) * q i j + r^2 := by funext q; ring
  rw [he]
  exact (hv.sub (hu.const_mul (2*r))).add (integrable_const _)

theorem error_identity (h : ProductPrior a P) (ha : PositiveShapes a) (i : S) (j : Y) (r : ℝ) :
    ∫ q, (q i j - r)^2 ∂P =
      (predictive a i j - r)^2 +
        predictive a i j * (1 - predictive a i j) / (shapeMass a i + 1) := by
  let _ := h.probability ha
  let _ : Nonempty Y := ⟨j⟩
  obtain ⟨hu,hv⟩ := h.coord_integrable ha i j
  have he : (fun q : S → Y → ℝ => (q i j - r)^2) =
      fun q => (q i j)^2 - (2*r) * q i j + r^2 := by funext q; ring
  have hi : Integrable (fun q => (q i j)^2 - (2*r) * q i j) P := hv.sub (hu.const_mul (2*r))
  rw [he,integral_add hi (integrable_const (r^2)),
    integral_sub hv (hu.const_mul (2*r)),integral_const_mul,integral_const,probReal_univ,
    one_smul,h.real_mean ha,h.real_second ha]
  have hp := ha.mass i
  unfold predictive
  field_simp
  ring

end ProductPrior
end CQL.Bayesian
