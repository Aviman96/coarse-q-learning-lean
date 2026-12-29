module

public import Mathlib.Probability.Distributions.Beta
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Size bias of a beta random variable

Both identities hold for arbitrary positive real shapes and every
nonnegative measurable test function. They include the change of
normalization, which is the one-step predictive probability.
-/

@[expose] public section
noncomputable section
namespace CQL.Bayesian
open ProbabilityTheory MeasureTheory
open scoped ENNReal

variable {a b : ℝ}

theorem beta_measurable (a b : ℝ) : Measurable (betaPDF a b) :=
  (measurable_betaPDFReal a b).ennreal_ofReal

theorem beta_interior (a b : ℝ) : ∀ᵐ t ∂betaMeasure a b, 0 < t ∧ t < 1 := by
  apply (ae_withDensity_iff (beta_measurable a b)).mpr
  exact Filter.Eventually.of_forall fun _ h => ⟨lt_of_not_ge fun ha =>
    h (betaPDF_eq_zero_of_nonpos ha), lt_of_not_ge fun hb => h (betaPDF_eq_zero_of_one_le hb)⟩

private theorem beta_first (ha : 0 < a) (hb : 0 < b) :
    beta (a+1) b = (a / (a+b)) * beta a b := by
  rw [beta,beta,Real.Gamma_add_one ha.ne',show a+1+b = a+b+1 by ring,
      Real.Gamma_add_one (add_pos ha hb).ne']
  have hg := Real.Gamma_pos_of_pos (add_pos ha hb)
  field_simp

private theorem beta_second (ha : 0 < a) (hb : 0 < b) :
    beta a (b+1) = (b / (a+b)) * beta a b := by
  rw [beta,beta,Real.Gamma_add_one hb.ne',← add_assoc,
      Real.Gamma_add_one (add_pos ha hb).ne']
  have hg := Real.Gamma_pos_of_pos (add_pos ha hb)
  field_simp

theorem beta_density_first (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    betaPDF a b t * ENNReal.ofReal t =
      ENNReal.ofReal (a / (a+b)) * betaPDF (a+1) b t := by
  rcases le_or_gt t 0 with ht | ht
  · simp [betaPDF_eq_zero_of_nonpos ht]
  rcases le_or_gt 1 t with hu | hu
  · simp [betaPDF_eq_zero_of_one_le hu]
  rw [betaPDF_of_pos_lt_one ht hu,betaPDF_of_pos_lt_one ht hu,mul_comm _ (ENNReal.ofReal t),
    ← ENNReal.ofReal_mul ht.le, ← ENNReal.ofReal_mul (div_pos ha (add_pos ha hb)).le]
  congr 1
  rw [beta_first ha hb, show a+1-1=a-1+1 by ring,Real.rpow_add ht,Real.rpow_one]
  have hq := beta_pos ha hb
  field_simp

theorem beta_density_second (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    betaPDF a b t * ENNReal.ofReal (1-t) =
      ENNReal.ofReal (b / (a+b)) * betaPDF a (b+1) t := by
  rcases le_or_gt t 0 with ht | ht
  · simp [betaPDF_eq_zero_of_nonpos ht]
  rcases le_or_gt 1 t with hu | hu
  · simp [betaPDF_eq_zero_of_one_le hu]
  have ht' := sub_pos.mpr hu
  rw [betaPDF_of_pos_lt_one ht hu,betaPDF_of_pos_lt_one ht hu,mul_comm _ (ENNReal.ofReal (1-t)),
    ← ENNReal.ofReal_mul ht'.le, ← ENNReal.ofReal_mul (div_pos hb (add_pos ha hb)).le]
  congr 1
  rw [beta_second ha hb,show b+1-1=b-1+1 by ring,Real.rpow_add ht',Real.rpow_one]
  have hq := beta_pos ha hb
  field_simp

private theorem beta_bias {c d k : ℝ} {w : ℝ → ℝ} (hw : Measurable w)
    (h : ∀ t, betaPDF a b t * ENNReal.ofReal (w t) = ENNReal.ofReal k * betaPDF c d t)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ t, ENNReal.ofReal (w t) * f t ∂betaMeasure a b =
      ENNReal.ofReal k * ∫⁻ t, f t ∂betaMeasure c d := by
  rw [betaMeasure,betaMeasure,
    lintegral_withDensity_eq_lintegral_mul _ (beta_measurable a b)
      (g := fun t => ENNReal.ofReal (w t) * f t) (hw.ennreal_ofReal.mul hf),
    lintegral_withDensity_eq_lintegral_mul _ (beta_measurable c d) hf,
    ← lintegral_const_mul _ ((beta_measurable c d).mul hf)]
  apply lintegral_congr
  intro t
  simp only [Pi.mul_apply,← mul_assoc,h]

theorem beta_head (ha : 0 < a) (hb : 0 < b) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ t, ENNReal.ofReal t * f t ∂betaMeasure a b =
      ENNReal.ofReal (a / (a+b)) * ∫⁻ t, f t ∂betaMeasure (a+1) b :=
  beta_bias measurable_id (beta_density_first ha hb) hf

theorem beta_tail (ha : 0 < a) (hb : 0 < b) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ t, ENNReal.ofReal (1-t) * f t ∂betaMeasure a b =
      ENNReal.ofReal (b / (a+b)) * ∫⁻ t, f t ∂betaMeasure a (b+1) :=
  beta_bias (measurable_const.sub measurable_id) (beta_density_second ha hb) hf

end CQL.Bayesian
