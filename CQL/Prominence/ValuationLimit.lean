module

public import CQL.Prominence.Scalar
public import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# High-sensitivity equilibrium valuations under a fixed rule

Lemma G.2, (G.7), Appendix G, lines 4493–4571, PDF pp. 106–107.
At fixed test valuations, the rescaled residual has two elementary limits.
Its strict increase then locates the unique equilibrium branch.
-/

@[expose] public section
noncomputable section

open Filter
open scoped Topology
namespace CQL.Prominence
variable {J : ℕ}

def IsBranch (M : Market J) (τ : Rule J) (v : Sensitivity → ℝ) : Prop :=
  ∀ β, v β = target M τ β (v β)

def equilibriumBranch (M : Market J) (τ : Rule J) (β : Sensitivity) : ℝ :=
  (existsUnique_fixed M τ β).exists.choose

theorem equilibriumBranch_isBranch (M : Market J) (τ : Rule J) : IsBranch M τ (equilibriumBranch M τ) :=
  fun β => (existsUnique_fixed M τ β).exists.choose_spec

theorem IsBranch.unique {M : Market J} {τ : Rule J} {v : Sensitivity → ℝ} (hv : IsBranch M τ v) :
    v = equilibriumBranch M τ := funext fun β =>
  (existsUnique_fixed M τ β).unique (hv β) (equilibriumBranch_isBranch M τ β)

theorem sensitivity_tendsto : Tendsto (fun β : Sensitivity => (β : ℝ)) atTop atTop :=
  NNReal.tendsto_coe_atTop.mpr tendsto_id

theorem expValue_sub (β : Sensitivity) (x y : ℝ) :
    expValue β (x-y) = expValue β x / expValue β y := by
  simp [expValue, mul_sub, Real.exp_sub]

theorem expValue_tendsto_zero {x : ℝ} (hx : x < 0) :
    Tendsto (fun β : Sensitivity => expValue β x) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (sensitivity_tendsto.atTop_mul_const_of_neg hx)

theorem expValue_tendsto_zero_of_tendsto {x : Sensitivity → ℝ} {a : ℝ}
    (hx : Tendsto x atTop (𝓝 a)) (ha : a < 0) :
    Tendsto (fun β => expValue β (x β)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (sensitivity_tendsto.atTop_mul_neg ha hx)

theorem residual_below_limit (M : Market J) (τ : Rule J) {x : ℝ} (hx : x < M.competitor) :
    Tendsto (fun β => residual M τ β x / expValue β M.competitor) atTop
      (𝓝 (frequency τ * x - promotedMass M τ)) := by
  have he (β : Sensitivity) : residual M τ β x / expValue β M.competitor =
      (x - mean M.product) * (expValue β (x - M.competitor) + expValue β (M.outside - M.competitor)) +
        (frequency τ * x - promotedMass M τ) := by
    rw [expValue_sub, expValue_sub, residual]
    field_simp [(expValue_pos β M.competitor).ne']
  simp_rw [he]
  simpa only [add_zero, mul_zero, zero_add] using
    (((expValue_tendsto_zero (sub_neg.mpr hx)).add
      (expValue_tendsto_zero (sub_neg.mpr M.outside_lt_competitor))).const_mul
      (x - mean M.product)).add_const (frequency τ * x - promotedMass M τ)

theorem residual_above_limit (M : Market J) (τ : Rule J) {x : ℝ} (hx : M.competitor < x) :
    Tendsto (fun β => residual M τ β x / expValue β x) atTop (𝓝 (x - mean M.product)) := by
  have he (β : Sensitivity) : residual M τ β x / expValue β x =
      (x - mean M.product) * (1 + expValue β (M.outside - x)) +
        (frequency τ * x - promotedMass M τ) * expValue β (M.competitor - x) := by
    rw [expValue_sub, expValue_sub, residual]
    field_simp [(expValue_pos β x).ne']
  simp_rw [he]
  simpa only [add_zero, mul_one, mul_zero] using
    (((expValue_tendsto_zero (sub_neg.mpr (M.outside_lt_competitor.trans hx))).const_add 1).const_mul
      (x - mean M.product)).add
      ((expValue_tendsto_zero (sub_neg.mpr hx)).const_mul (frequency τ * x - promotedMass M τ))

theorem IsBranch.valuation_tendsto {M : Market J} {τ : Rule J} {v : Sensitivity → ℝ}
    (hv : IsBranch M τ v) (hT : 0 < frequency τ) :
    Tendsto v atTop (𝓝 (min (promotedMean M τ) M.competitor)) := by
  have hz (β : Sensitivity) := (residual_zero_iff M τ β _).2 (hv β)
  have heU := promoted_moment M τ hT
  apply tendsto_order.mpr
  constructor
  · intro l hl
    have hsign : frequency τ * l - promotedMass M τ < 0 := by
      rw [← heU, ← mul_sub]
      exact mul_neg_of_pos_of_neg hT (sub_neg.mpr (lt_min_iff.mp hl).1)
    filter_upwards [(tendsto_order.mp (residual_below_limit M τ (lt_min_iff.mp hl).2)).2 0 hsign]
      with β hb
    apply (residual_strictMono M τ β).lt_iff_lt.mp
    rw [hz]
    simpa using (div_lt_iff₀ (expValue_pos β M.competitor)).mp hb
  · intro u hu
    by_cases h : M.competitor < u
    · have hsign : 0 < u - mean M.product :=
        sub_pos.mpr ((M.mean_lt_outside.trans M.outside_lt_competitor).trans h)
      filter_upwards [(tendsto_order.mp (residual_above_limit M τ h)).1 0 hsign] with β hb
      apply (residual_strictMono M τ β).lt_iff_lt.mp
      rw [hz]
      simpa using (lt_div_iff₀ (expValue_pos β u)).mp hb
    · have hau := (min_lt_iff.mp hu).resolve_right h
      obtain ⟨x, hax, hxu⟩ := exists_between hau
      have hsign : 0 < frequency τ * x - promotedMass M τ := by
        rw [← heU, ← mul_sub]
        exact mul_pos hT (sub_pos.mpr hax)
      filter_upwards [(tendsto_order.mp (residual_below_limit M τ (hxu.trans_le (le_of_not_gt h)))).1
        0 hsign] with β hb
      apply lt_trans _ hxu
      apply (residual_strictMono M τ β).lt_iff_lt.mp
      rw [hz]
      simpa using (lt_div_iff₀ (expValue_pos β M.competitor)).mp hb

theorem IsBranch.endpoint {M : Market J} {τ : Rule J} {v : Sensitivity → ℝ}
    (hv : IsBranch M τ v) (hT : frequency τ = 0 ∨ frequency τ = 1) (β : Sensitivity) :
    v β = mean M.product := (hv β).trans (target_endpoint M τ β hT _)

end CQL.Prominence
