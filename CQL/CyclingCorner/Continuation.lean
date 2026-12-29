module

public import CQL.CyclingCorner.Regular
public import CQL.CyclingCorner.Transfer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Returning to the original shares at finite sensitivity -/

@[expose] public section
noncomputable section
namespace CQL.Cycling.Robust

open Set Filter
open scoped Topology
variable {θ : Θ} {β : Sensitivity} {p q : ℝ × ℝ} {V : Valuation Classes} {u η r : ℝ}
namespace Figure

open Metric
open scoped NNReal


theorem Matched.fixed (h : Matched (u,(β:ℝ)⁻¹) p) (hβ : 0 < (β:ℝ)) :
    target (table u) β p = p := by
  have hb : (table u).B p.1 p.2 = u - (β:ℝ)⁻¹ * logOdds p.1 := h.first
  have hc : (table u).C p.2 =
      u - (β:ℝ)⁻¹ * logOdds p.1 + (β:ℝ)⁻¹ * logOdds p.2 := h.second
  have hl := h.inside.square
  change (Real.sigmoid ((β:ℝ)*((table u).u - (table u).B p.1 p.2)),
    Real.sigmoid ((β:ℝ)*((table u).C p.2 - (table u).B p.1 p.2))) = p
  have hu := (primitives u).2.2.2.1
  rw [hu,hb,hc,sub_sub_cancel,add_sub_cancel_left,← mul_assoc,← mul_assoc,
    mul_inv_cancel₀ hβ.ne',one_mul,one_mul,odds_inverse hl.1,odds_inverse hl.2]

theorem Matched.equilibrium (h : Matched (u,(β:ℝ)⁻¹) p) (hβ : 0 < (β:ℝ)) :
    IsSVE (table u).tree β ((table u).values p) :=
  (table u).sve_of_zero (((table u).field_eq_zero_iff β p).mpr (h.fixed hβ))

end Figure
end CQL.Cycling.Robust
