module

public import CQL.Equilibrium.TiedScaling
import all CQL.Equilibrium.ClosestPersistence
import Mathlib.Tactic.Linarith

/-!
# Exponential control in the winning-label coordinates

The rescaled center error and the product controlling the derivative
both fit below a single exponential with half the original rate.
-/

@[expose] public section
noncomputable section
open Filter Metric Set
open scoped Topology NNReal
namespace CQL.TiedBounds
variable {S : Type*} [Fintype S] [DecidableEq S]
  {T : ReducedTree S} {u : Valuation S} {a : Selector T.support} {r η C : ℝ}

variable (h : TiedBounds T u a r η C)

theorem product_limit :
    Tendsto (fun β : Sensitivity =>
      (h.diagonal β).bound * (C * (β : ℝ) * Real.exp (-((β : ℝ)*(η/2))))) atTop (𝓝 0) := by
  have ht := half_pos h.rate_pos
  have hs := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
    ((NNReal.tendsto_coe_atTop.2 (tendsto_id (α := Sensitivity))).atTop_mul_const ht)
  have he := (sensitivity_mul_exp_neg ht C).add (hs.const_mul (4*C^2/(η/2)^2))
  rw [mul_zero, zero_add] at he
  refine he.congr fun β => ?_
  change C * (β : ℝ) * Real.exp (-((β : ℝ)*(η/2))) +
    4*C^2/(η/2)^2 * (((β : ℝ)*(η/2))^2 * Real.exp (-((β : ℝ)*(η/2)))) =
    (1+4*C*(β : ℝ)) * (C * (β : ℝ) * Real.exp (-((β : ℝ)*(η/2))))
  field_simp [h.rate_pos.ne']

/-- All restrictions on sensitivity are fixed before the choice of equilibrium. -/
theorem eventual :
    ∀ᶠ β : Sensitivity in atTop,
      1 ≤ β ∧
      Real.exp (-((β : ℝ)*(η/2))) < r/4 ∧
      (h.diagonal β).bound * (C * Real.exp (-((β : ℝ)*η))) ≤ Real.exp (-((β : ℝ)*(η/2))) ∧
      LipschitzOnWith (1/2 : ℝ≥0) ((h.diagonal β).conjugate (assessment T β))
        ((h.diagonal β).unscale ⁻¹' closedBall u r) := by
  have ht := half_pos h.rate_pos
  have hs := sensitivity_exp_neg ht 1
  simp only [one_mul] at hs
  filter_upwards [eventually_ge_atTop (1 : Sensitivity),
    h.product_limit.eventually_lt_const zero_lt_one,
    hs.eventually_lt_const (show 0 < r/4 by linarith [h.radius_pos]),
    hs.eventually_lt_const (show (0:ℝ) < 1/4 by norm_num)] with β hβ hp hr he
  let e := Real.exp (-((β : ℝ)*(η/2)))
  have split : Real.exp (-((β : ℝ)*η)) = e*e := by
    unfold e
    rw [← Real.exp_add]
    congr 1
    ring
  have small : (h.diagonal β).bound * (C * (β : ℝ) * Real.exp (-((β : ℝ)*η))) ≤ e := by
    rw [split, ← mul_assoc (C * (β : ℝ)) e e, ← mul_assoc _ (_ * e) e]
    exact mul_le_of_le_one_left (Real.exp_pos _).le hp.le
  refine ⟨hβ, hr, ?_, h.contracting β hβ (small.trans he.le)⟩
  have hi : C ≤ C * (β : ℝ) := le_mul_of_one_le_right h.const_pos.le (show 1 ≤ (β : ℝ) from hβ)
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hi (Real.exp_pos _).le)
    (h.diagonal β).bound_pos.le).trans small

end CQL.TiedBounds
