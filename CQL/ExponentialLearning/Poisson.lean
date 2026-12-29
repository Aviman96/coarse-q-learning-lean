module

public import CQL.ExponentialLearning.Counts
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Distributions.Gamma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Poisson–Gamma

December 24, §5.1, footnote 41. The Gamma parameters are shape and rate.
The log rate is the natural parameter. Its inverse map has derivative exp(t).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal

namespace CQL.ExponentialLearning

/-- Poisson observations scored as counts. -/
def poisson : Counts where
  mass n := (n.factorial : ℝ)⁻¹
  cumulant := exp
  distribution t := poissonMeasure (exp t).toNNReal
  nonneg _ := by positivity
  prob _ := inferInstance
  formula t n := by
    rw [poissonMeasure_singleton, Real.coe_toNNReal _ (exp_pos t).le, mul_comm t, exp_nat_mul,
      div_eq_mul_inv]

theorem poisson_law (t : ℝ) :
    poisson.family.law t = poissonMeasure (exp t).toNNReal := poisson.law_eq t

theorem poisson_mean (t : ℝ) : poisson.family.mean t = exp t := by
  rw [Family.mean, Counts.A_eq]
  exact (hasDerivAt_exp t).deriv

theorem poisson_weight (a : ℝ) {b : ℝ} (hb : 0 < b) (t : ℝ) :
    poisson.family.weight b (a / b) t = (exp t) ^ a * exp (-(b * exp t)) := by
  rw [Family.weight, Family.logWeight, Family.potential, Counts.A_eq,
    rpow_def_of_pos (exp_pos t), log_exp, ← exp_add]
  congr 1
  change -b * (exp t - t * (a / b)) = _
  field_simp
  ring

/-- The factor dλ/dt = λ gives the shape parameter a in Lebesgue rate coordinates. -/
theorem poisson_prior {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    poisson.family.Proper b (a / b) ∧
    (poisson.family.dy b (a / b)).map exp = gammaMeasure a b := by
  refine poisson.family.dy_map poisson.domain _ _ hasDerivAt_exp exp_injective
    (by rw [Real.range_exp]; exact measurableSet_Ioi) (p := gammaPDF a b)
    (isProbabilityMeasure_gammaMeasure ha hb) ?_
    (div_pos (rpow_pos_of_pos hb a) (Gamma_pos_of_pos ha)) ?_
  · rw [Real.range_exp]
    filter_upwards [volume.ae_ne (0 : ℝ)] with x hx h
    exact gammaPDF_of_neg (lt_of_le_of_ne (le_of_not_gt h) hx)
  · intro t
    rw [abs_of_pos (exp_pos t), gammaPDF_of_nonneg (exp_pos t).le,
      ← ENNReal.ofReal_mul (exp_pos _).le, poisson_weight a hb, rpow_sub_one (exp_pos _).ne']
    congr 1
    field_simp

/-- Every finite history of counts is compatible. The posterior shape adds
the total count and the posterior rate adds the number of observations. -/
theorem poisson_gamma {ι : Type*} (s : Finset ι) (x : ι → ℕ)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    let post := poisson.family.posterior b (a / b) s x (poisson.factor s x)
    IsProbabilityMeasure post ∧
    post.map exp = gammaMeasure (a + ∑ j ∈ s, (x j : ℝ)) (b + s.card) ∧
    Integrable poisson.family.mean post ∧
    (∫ t, poisson.family.mean t ∂post) = (a + ∑ j ∈ s, (x j : ℝ)) / (b + s.card) := by
  have ha' : 0 < a + ∑ j ∈ s, (x j : ℝ) := by positivity
  have hb' : 0 < b + s.card := by positivity
  have hx : poisson.compatible s x := by
    intro j _
    change 0 < ((x j).factorial : ℝ)⁻¹
    positivity
  exact poisson.update hx hb (poisson_prior ha hb).1 (poisson_prior ha' hb').1 rfl
    (by rw [Family.center, mul_div_cancel₀ _ hb.ne']; rfl) (poisson_prior ha' hb').2

end CQL.ExponentialLearning
