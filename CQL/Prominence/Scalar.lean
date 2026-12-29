module

public import CQL.Prominence.Market
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scalar equilibrium for every fixed rule and finite sensitivity

Appendix G, (G.3)–(G.4) and the static part of Proposition G.1,
lines 4384–4439 and 4451–4455, PDF p. 105. Multiplying the fixed-point
error by its positive denominator gives a globally strictly increasing residual.
-/

@[expose] public section
noncomputable section

namespace CQL.Prominence
variable {J : ℕ} (M : Market J) (τ : Rule J) (β : Sensitivity)

theorem expValue_pos (v : ℝ) : 0 < expValue β v := Real.exp_pos _

theorem fullDenom_pos (v : ℝ) : 0 < fullDenom M β v :=
  add_pos (add_pos (expValue_pos β _) (expValue_pos β _)) (expValue_pos β _)

theorem scalarDenom_pos (v : ℝ) : 0 < scalarDenom M τ β v :=
  add_pos_of_pos_of_nonneg (add_pos (expValue_pos β _) (expValue_pos β _))
    (mul_nonneg (frequency_nonneg τ) (expValue_pos β _).le)

theorem promotedRate_pos (v : ℝ) : 0 < promotedRate M β v :=
  div_pos (expValue_pos β _) (add_pos (expValue_pos β _) (expValue_pos β _))

theorem competitiveRate_pos (v : ℝ) : 0 < competitiveRate M β v :=
  div_pos (expValue_pos β _) (fullDenom_pos M β v)

theorem ratio_eq (v : ℝ) : ratio M β v =
    (expValue β v + expValue β M.outside) / fullDenom M β v := by
  unfold ratio competitiveRate promotedRate
  field_simp [(expValue_pos β v).ne', (fullDenom_pos M β v).ne',
    (add_pos (expValue_pos β v) (expValue_pos β M.outside)).ne']

theorem ratio_mem (v : ℝ) : ratio M β v ∈ Set.Ioo 0 1 := by
  constructor
  · exact div_pos (competitiveRate_pos M β v) (promotedRate_pos M β v)
  · rw [ratio_eq, div_lt_one (fullDenom_pos M β v)]
    exact lt_add_of_pos_right _ (expValue_pos β _)

theorem competitiveRate_eq (v : ℝ) :
    competitiveRate M β v = promotedRate M β v * ratio M β v := by
  unfold ratio
  field_simp [(promotedRate_pos M β v).ne']

theorem salesMass_pos (v : ℝ) : 0 < mean (finiteSales M τ β v) := by
  rw [finiteSales, mean_sales M]
  rcases (frequency_nonneg τ).eq_or_lt with h | h
  · simp [← h, competitiveRate_pos]
  · exact add_pos_of_pos_of_nonneg (mul_pos h (promotedRate_pos M β v))
      (mul_nonneg (sub_nonneg.mpr (frequency_le_one M τ)) (competitiveRate_pos M β v).le)

/-- State-level calibration after clearing the conditional probability of purchase. -/
theorem target_mul_salesMass (v : ℝ) :
    target M τ β v * mean (finiteSales M τ β v) =
      mean (fun i => M.product i * finiteSales M τ β v i) := by
  rw [finiteSales, mean_sales M, mean_product_sales]
  unfold target promotedRate competitiveRate
  have hD := (scalarDenom_pos M τ β v).ne'
  have hF := (fullDenom_pos M β v).ne'
  have hP := (add_pos (expValue_pos β v) (expValue_pos β M.outside)).ne'
  field_simp [hD, hF, hP]
  unfold fullDenom scalarDenom
  ring

theorem fixed_iff_calibration (v : ℝ) : v = target M τ β v ↔
    ∑ i, (M.product i - v) * finiteSales M τ β v i = 0 := by
  have hmean : mean (fun i => (M.product i - v) * finiteSales M τ β v i) =
      mean (fun i => M.product i * finiteSales M τ β v i) - mean (finiteSales M τ β v) * v := by
    simp_rw [sub_mul, mul_comm v (finiteSales M τ β v _)]
    rw [mean_sub, mean_mul_const]
  have hzero : (∑ i, (M.product i - v) * finiteSales M τ β v i) = 0 ↔
      mean (fun i => (M.product i - v) * finiteSales M τ β v i) = 0 := by
    simp [mean, M.card_pos.ne']
  rw [hzero, hmean, ← target_mul_salesMass, mul_comm (mean _), sub_eq_zero]
  exact ⟨fun h => congrArg (· * mean (finiteSales M τ β v)) h.symm, fun h => (mul_right_cancel₀ (salesMass_pos M τ β v).ne' h).symm⟩

theorem share_sum (v : ℝ) : mean (finiteSales M τ β v) + competitorShare M τ β v +
    outsideShare M τ β v = 1 := by
  rw [finiteSales, mean_sales M]
  unfold competitorShare outsideShare competitiveRate
  field_simp [(fullDenom_pos M β v).ne']
  unfold fullDenom
  ring

theorem target_weighted (hT : 0 < frequency τ) (hT' : frequency τ < 1) (v : ℝ) :
    target M τ β v =
      (frequency τ * promotedMean M τ + (1 - frequency τ) * competitiveMean M τ * ratio M β v) /
        (frequency τ + (1 - frequency τ) * ratio M β v) := by
  have hpos := add_pos_of_pos_of_nonneg hT
    (mul_nonneg (sub_pos.mpr hT').le (ratio_mem M β v).1.le)
  apply (eq_div_iff hpos.ne').mpr
  have h := target_mul_salesMass M τ β v
  rw [finiteSales, mean_sales M, mean_product_sales, competitiveRate_eq] at h
  rw [promoted_moment M τ hT, competitive_moment M τ hT']
  apply mul_right_cancel₀ (promotedRate_pos M β v).ne'
  linarith only [h]

theorem target_endpoint (hT : frequency τ = 0 ∨ frequency τ = 1) (v : ℝ) :
    target M τ β v = mean M.product := by
  rcases hT with h | h
  · simp [target, promotedMass_of_frequency_zero M τ h, h]
  · simp [target, promotedMass_of_frequency_one M τ h, h]

theorem target_eq_moment (hT : 0 < frequency τ) (v : ℝ) : target M τ β v =
    mean M.product + frequency τ * (promotedMean M τ - mean M.product) *
      expValue β M.competitor / scalarDenom M τ β v := by
  rw [mul_sub, promoted_moment M τ hT]
  rfl

theorem target_bounds (hT : 0 < frequency τ) (v : ℝ) :
    min (promotedMean M τ) (mean M.product) ≤ target M τ β v ∧
    target M τ β v ≤ max (promotedMean M τ) (mean M.product) := by
  let a := promotedMean M τ
  let m := mean M.product
  let P := expValue β v + expValue β M.outside
  let Q := frequency τ * expValue β M.competitor
  have hP : 0 < P := add_pos (expValue_pos β _) (expValue_pos β _)
  have hQ : 0 < Q := mul_pos hT (expValue_pos β _)
  have he : target M τ β v = (P*m + Q*a)/(P+Q) := by
    rw [target_eq_moment M τ β hT]
    change m + frequency τ * (a-m) * expValue β M.competitor / (P+Q) = _
    field_simp [(add_pos hP hQ).ne']
    dsimp [Q]
    ring
  change min a m ≤ _ ∧ _ ≤ max a m
  rw [he, le_div_iff₀ (add_pos hP hQ), div_le_iff₀ (add_pos hP hQ)]
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_left (min_le_right a m) hP.le,
      mul_le_mul_of_nonneg_left (min_le_left a m) hQ.le]
  · nlinarith only [mul_le_mul_of_nonneg_left (le_max_right a m) hP.le,
      mul_le_mul_of_nonneg_left (le_max_left a m) hQ.le]

theorem residual_eq (v : ℝ) :
    residual M τ β v = (v - target M τ β v) * scalarDenom M τ β v := by
  unfold target
  field_simp [(scalarDenom_pos M τ β v).ne']
  unfold residual scalarDenom
  ring

theorem residual_zero_iff (v : ℝ) : residual M τ β v = 0 ↔ v = target M τ β v := by
  simp [residual_eq, (scalarDenom_pos M τ β v).ne', sub_eq_zero]

theorem hasDerivAt_expValue (v : ℝ) :
    HasDerivAt (expValue β) ((β : ℝ) * expValue β v) v := by
  change HasDerivAt (fun x : ℝ => Real.exp ((β : ℝ) * x))
    ((β : ℝ) * Real.exp ((β : ℝ) * v)) v
  simpa [mul_comm] using ((hasDerivAt_id v).const_mul (β : ℝ)).exp

theorem hasDerivAt_residual (v : ℝ) : HasDerivAt (residual M τ β)
    ((expValue β v + expValue β M.outside) +
      (v - mean M.product) * ((β : ℝ) * expValue β v) +
      frequency τ * expValue β M.competitor) v := by
  convert (((hasDerivAt_id v).sub_const (mean M.product)).mul
    ((hasDerivAt_expValue β v).add_const (expValue β M.outside))).add
      ((((hasDerivAt_id v).const_mul (frequency τ)).sub_const
        (promotedMass M τ)).mul_const (expValue β M.competitor)) using 1
  · rfl
  · simp

theorem deriv_residual_pos (v : ℝ) : 0 < deriv (residual M τ β) v := by
  rw [(hasDerivAt_residual M τ β v).deriv]
  have he := Real.add_one_le_exp ((β : ℝ) * (M.outside - v))
  have hid : Real.exp ((β : ℝ) * (M.outside - v)) * expValue β v = expValue β M.outside := by
    unfold expValue
    rw [← Real.exp_add]
    congr 1
    ring
  have hb := mul_nonneg β.coe_nonneg (sub_nonneg.mpr M.mean_lt_outside.le)
  have he' := mul_le_mul_of_nonneg_right he (expValue_pos β v).le
  rw [hid] at he'
  have hT := mul_nonneg (frequency_nonneg τ) (expValue_pos β M.competitor).le
  nlinarith only [he', mul_nonneg hb (expValue_pos β v).le, expValue_pos β v, hT]

theorem residual_strictMono : StrictMono (residual M τ β) :=
  strictMono_of_deriv_pos (deriv_residual_pos M τ β)

theorem existsUnique_fixed : ∃! v, v = target M τ β v := by
  have huniq : ∀ {x y}, x = target M τ β x → y = target M τ β y → x = y := by
    intro x y hx hy
    exact (residual_strictMono M τ β).injective
      (((residual_zero_iff M τ β x).2 hx).trans ((residual_zero_iff M τ β y).2 hy).symm)
  rcases (frequency_nonneg τ).eq_or_lt with h | h
  · have hm := (target_endpoint M τ β (Or.inl h.symm) (mean M.product)).symm
    exact ⟨_, hm, fun _ hx => huniq hx hm⟩
  let l := min (promotedMean M τ) (mean M.product)
  let u := max (promotedMean M τ) (mean M.product)
  have hl : residual M τ β l ≤ 0 := by
    rw [residual_eq]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (target_bounds M τ β h l).1)
      (scalarDenom_pos M τ β l).le
  have hu : 0 ≤ residual M τ β u := by
    rw [residual_eq]
    exact mul_nonneg (sub_nonneg.mpr (target_bounds M τ β h u).2) (scalarDenom_pos M τ β u).le
  have hc : Continuous (residual M τ β) :=
    continuous_iff_continuousAt.mpr fun x => (hasDerivAt_residual M τ β x).continuousAt
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc (min_le_max : l ≤ u) hc.continuousOn ⟨hl, hu⟩
  have he := (residual_zero_iff M τ β x).1 hx
  exact ⟨x, he, fun _ hy => huniq hy he⟩

/-- At positive sensitivity and positive prominence frequency, the sign of the
target derivative is the sign of the unconditional mean minus the promoted mean. -/
theorem deriv_target_moment (hT : 0 < frequency τ) (v : ℝ) :
    deriv (target M τ β) v = (mean M.product - promotedMean M τ) *
      (frequency τ * expValue β M.competitor * ((β : ℝ) * expValue β v) /
        (scalarDenom M τ β v)^2) := by
  have hd : HasDerivAt (scalarDenom M τ β) ((β : ℝ) * expValue β v) v :=
    ((hasDerivAt_expValue β v).add_const _).add_const _
  have hg := (((hasDerivAt_const v ((promotedMass M τ - frequency τ * mean M.product) *
    expValue β M.competitor)).div hd (scalarDenom_pos M τ β v).ne').const_add (mean M.product)).deriv
  change deriv (target M τ β) v = _ at hg
  rw [hg, ← promoted_moment M τ hT]
  ring

theorem deriv_target_lt_one {v : ℝ} (hv : v = target M τ β v) :
    deriv (target M τ β) v < 1 := by
  have hd : DifferentiableAt ℝ (scalarDenom M τ β) v :=
    (((hasDerivAt_expValue β v).add_const _).add_const _).differentiableAt
  have hg : DifferentiableAt ℝ (target M τ β) v :=
    (differentiableAt_const _).add ((differentiableAt_const _).div hd (scalarDenom_pos M τ β v).ne')
  have hp := (((hasDerivAt_id v).sub hg.hasDerivAt).mul hd.hasDerivAt).deriv
  have he : residual M τ β = fun x => (x - target M τ β x) * scalarDenom M τ β x :=
    funext (residual_eq M τ β)
  have hpos := deriv_residual_pos M τ β v
  rw [he] at hpos
  change deriv (fun x => (x - target M τ β x) * scalarDenom M τ β x) v = _ at hp
  rw [hp] at hpos
  change 0 < (1 - deriv (target M τ β) v) * scalarDenom M τ β v +
    (v - target M τ β v) * deriv (scalarDenom M τ β) v at hpos
  rw [sub_eq_zero.mpr hv, zero_mul, add_zero] at hpos
  exact sub_pos.mp (pos_of_mul_pos_left hpos (scalarDenom_pos M τ β v).le)

theorem zero_sensitivity (v : ℝ) :
    promotedRate M 0 v = 1/2 ∧ competitiveRate M 0 v = 1/3 ∧ ratio M 0 v = 2/3 ∧
    target M τ 0 v = (2 * mean M.product + promotedMass M τ)/(2 + frequency τ) ∧
    deriv (target M τ 0) v = 0 := by
  have h (x : ℝ) : target M τ 0 x =
      (2 * mean M.product + promotedMass M τ)/(2 + frequency τ) := by
    simp only [target, scalarDenom, expValue, NNReal.coe_zero, zero_mul, Real.exp_zero, mul_one]
    have hT := frequency_nonneg τ
    field_simp
    linarith
  refine ⟨?_, ?_, ?_, h v, ?_⟩
  · norm_num [promotedRate, expValue]
  · norm_num [competitiveRate, fullDenom, expValue]
  · norm_num [ratio, promotedRate, competitiveRate, fullDenom, expValue]
  · rw [funext h, deriv_const]

end CQL.Prominence
