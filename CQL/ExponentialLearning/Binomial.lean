module

public import CQL.ExponentialLearning.Counts
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Beta
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Bernoulli–Beta and Binomial–Beta

December 24, §5.1, footnote 41. One observation is the count in N trials,
so the prior weight is (a+b)/N. The conversion from log odds to success
probability includes the Jacobian p(1-p).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal

namespace CQL.ExponentialLearning

private theorem failure_eq (t : ℝ) : 1 - sigmoid t = (1 + exp t)⁻¹ := by
  rw [← sigmoid_neg, sigmoid_def, neg_neg]

private theorem success_eq (t : ℝ) : sigmoid t = exp t * (1 - sigmoid t) := by
  have h := sigmoid_mul_rexp_neg (-t)
  rw [neg_neg, sigmoid_neg] at h
  exact h.symm.trans (mul_comm _ _)

/-- Count model with the usual binomial coefficients as carrier masses. -/
def trials (N : ℕ) : Counts where
  mass n := N.choose n
  cumulant t := N * log (1 + exp t)
  distribution t := binomial N (unitInterval.sigmoid t)
  nonneg _ := Nat.cast_nonneg _
  prob _ := inferInstance
  formula t n := by
    rw [binomial_singleton]
    congr 1
    change (N.choose n : ℝ) * sigmoid t ^ n * (1 - sigmoid t) ^ (N - n) =
      exp (-(N * log (1 + exp t))) * exp (t * n) * N.choose n
    by_cases hn : n ≤ N
    · have hq := failure_eq t
      have hp := (success_eq t).trans (congrArg (exp t * ·) hq)
      rw [hq, hp, mul_pow, mul_assoc (N.choose n : ℝ), mul_assoc,
        ← pow_add, Nat.add_sub_of_le hn, exp_neg, exp_nat_mul,
        exp_log (by positivity), mul_comm t, exp_nat_mul, inv_pow]
      ring
    · simp [Nat.choose_eq_zero_of_lt (lt_of_not_ge hn)]

theorem trials_law (N : ℕ) (t : ℝ) :
    (trials N).family.law t = binomial N (unitInterval.sigmoid t) :=
  (trials N).law_eq t

theorem trials_mean (N : ℕ) (t : ℝ) : (trials N).family.mean t = N * sigmoid t := by
  rw [Family.mean, Counts.A_eq]
  have h := (((hasDerivAt_exp t).const_add 1).log
    (show 1 + exp t ≠ 0 by positivity)).const_mul (N : ℝ)
  rw [success_eq, failure_eq, ← div_eq_mul_inv]
  exact h.deriv

theorem trials_weight {N : ℕ} (hN : 0 < N) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    (trials N).family.weight ((a + b) / N) (N * a / (a + b)) t =
      sigmoid t ^ a * (1 - sigmoid t) ^ b := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  have hq := sub_pos.mpr (sigmoid_lt_one t)
  have hl : log (sigmoid t) = t + log (1 - sigmoid t) :=
    calc
      _ = log (exp t * (1 - sigmoid t)) := congrArg log (success_eq t)
      _ = _ := by rw [log_mul (exp_pos _).ne' hq.ne', log_exp]
  rw [Family.weight, Family.logWeight, Family.potential, Counts.A_eq,
    rpow_def_of_pos (sigmoid_pos t), rpow_def_of_pos hq, ← exp_add,
    hl, failure_eq, log_inv]
  congr 1
  change -((a + b) / N) * (N * log (1 + exp t) - t * (N * a / (a + b))) = _
  field_simp
  ring

/-- The conjugate law in natural coordinates pushes forward to the usual Beta law. -/
theorem trials_prior {N : ℕ} (hN : 0 < N) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (trials N).family.Proper ((a + b) / N) (N * a / (a + b)) ∧
    ((trials N).family.dy ((a + b) / N) (N * a / (a + b))).map sigmoid = betaMeasure a b := by
  refine (trials N).family.dy_map (trials N).domain _ _ hasDerivAt_sigmoid sigmoid_injective
    (by rw [range_sigmoid]; exact measurableSet_Ioo) (p := betaPDF a b) (isProbabilityMeasureBeta ha hb)
    ?_ (one_div_pos.mpr (beta_pos ha hb)) ?_
  · rw [range_sigmoid]
    exact ae_of_all _ fun y hy ↦ by
      change ¬(0 < y ∧ y < 1) at hy
      rw [betaPDF_eq, ite_eq_right hy, ENNReal.ofReal_zero]
  · intro t
    have hp := sigmoid_pos t
    have hq := sub_pos.mpr (sigmoid_lt_one t)
    rw [abs_of_pos (mul_pos hp hq), betaPDF_of_pos_lt_one hp (sigmoid_lt_one t),
      ← ENNReal.ofReal_mul (mul_pos hp hq).le, trials_weight hN ha hb, rpow_sub_one hp.ne',
      rpow_sub_one hq.ne']
    congr 1
    field_simp

/-- With compatible counts the Beta posterior adds the successes and failures
in all sampled trials. The expectation here is the posterior mean *count*. -/
theorem binomial_beta {N : ℕ} (hN : 0 < N) {ι : Type*} (s : Finset ι) (x : ι → ℕ)
    (hx : ∀ j ∈ s, x j ≤ N) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    let a' := a + ∑ j ∈ s, (x j : ℝ)
    let b' := b + ∑ j ∈ s, ((N : ℝ) - x j)
    let post := (trials N).family.posterior ((a + b) / N) (N * a / (a + b))
      s x ((trials N).factor s x)
    IsProbabilityMeasure post ∧ post.map sigmoid = betaMeasure a' b' ∧
    Integrable (trials N).family.mean post ∧
    (∫ t, (trials N).family.mean t ∂post) = N * a' / (a' + b') := by
  let a' := a + ∑ j ∈ s, (x j : ℝ)
  let b' := b + ∑ j ∈ s, ((N : ℝ) - x j)
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  have ha' : 0 < a' := add_pos_of_pos_of_nonneg ha
    (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
  have hb' : 0 < b' := add_pos_of_pos_of_nonneg hb (Finset.sum_nonneg fun j hj ↦
    sub_nonneg.mpr (by exact_mod_cast hx j hj))
  have hs : (trials N).compatible s x := fun j hj ↦
    Nat.cast_pos.mpr (Nat.choose_pos (hx j hj))
  have hw : (a + b) / N + s.card = (a' + b') / N := by
    simp only [a', b', Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    field_simp
    ring
  have hu := trials_prior hN ha' hb'
  refine (trials N).update hs (div_pos (add_pos ha hb) hn) (trials_prior hN ha hb).1
    hu.1 hw ?_ hu.2
  rw [Family.center, hw, show (a + b) / N * (N * a / (a + b)) = a by field_simp]
  change a' / ((a' + b') / N) = _
  rw [div_div_eq_mul_div, mul_comm]

/-- At one trial the two possible observations have Bernoulli probabilities. -/
theorem bernoulli_law (t : ℝ) :
    ((trials 1).family.law t).real {0} = 1 - sigmoid t ∧
    ((trials 1).family.law t).real {1} = sigmoid t ∧
    ∀ n > 1, ((trials 1).family.law t).real {n} = 0 := by
  rw [trials_law]
  refine ⟨?_, ?_, fun n hn ↦ ?_⟩
  · rw [binomial_real_singleton]
    simp
    rfl
  · rw [binomial_real_singleton]
    simp
    rfl
  · rw [binomial_real_singleton, Nat.choose_eq_zero_of_lt hn]
    simp

/-- Bernoulli–Beta is exactly the one-trial case. -/
theorem bernoulli_beta {ι : Type*} (s : Finset ι) (x : ι → ℕ) (hx : ∀ j ∈ s, x j ≤ 1)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    let a' := a + ∑ j ∈ s, (x j : ℝ)
    let b' := b + ∑ j ∈ s, (1 - (x j : ℝ))
    let post := (trials 1).family.posterior (a + b) (a / (a + b)) s x ((trials 1).factor s x)
    IsProbabilityMeasure post ∧ post.map sigmoid = betaMeasure a' b' ∧
    Integrable (trials 1).family.mean post ∧
    (∫ t, (trials 1).family.mean t ∂post) = a' / (a' + b') := by
  simpa only [Nat.cast_one, one_mul, div_one] using binomial_beta Nat.one_pos s x hx ha hb

end CQL.ExponentialLearning
