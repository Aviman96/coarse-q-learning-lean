module

public import CQL.Bayesian.ProductVolume
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

/-!
# Subexponential thickness at reciprocal sample size

The lower bound holds eventually with the same sample threshold
for all centers. Both the explicit bound and the actual masses can
therefore be used in a uniform limit.
-/

@[expose] public section
noncomputable section
namespace CQL.Bayesian.Thickness
open Filter MeasureTheory

theorem subexponential {C K : ℝ} (hC : 0 < C) (hK : 0 < K) (d : ℝ) :
    Tendsto (fun n : ℕ => C * (K/n)^d * Real.exp n) atTop atTop := by
  have hh : 0 < C * K ^ d := mul_pos hC (Real.rpow_pos_of_pos hK d)
  have he := (tendsto_exp_div_rpow_atTop d).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  refine (he.const_mul_atTop hh).congr' ?_
  filter_upwards with n
  simp only [Function.comp_apply, Real.div_rpow hK.le (Nat.cast_nonneg n)]
  ring

theorem mass_limit {U : Type*} [MeasurableSpace U] {I : Type*}
    (P : Measure U) (s : I → ℝ → Set U) {C K d : ℝ}
    (hC : 0 < C) (hK : 0 < K)
    (h : ∀ i r, 0 < r → r ≤ 1 → C * r ^ d ≤ P.real (s i r)) :
    ∀ B : ℝ, ∀ᶠ n : ℕ in atTop, ∀ i, B ≤ P.real (s i (K/n)) * Real.exp n := by
  intro B
  filter_upwards [(subexponential hC hK d).eventually (eventually_ge_atTop B),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop K)] with n hb hn
  have hn' := hK.trans_le hn
  intro i
  exact hb.trans (mul_le_mul_of_nonneg_right
    (h i _ (div_pos hK hn') ((div_le_one hn').mpr hn)) (Real.exp_pos _).le)

end CQL.Bayesian.Thickness
