module

public import CQL.CyclingCorner.Figure
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Inverting the two conditional means in the interior

Write b and c for the desired conditional means of B and C. Solving
the rational equations gives r first and then q. The expressions
below are only used close to the zero pair of means.
-/

@[expose] public section
noncomputable section
namespace CQL.Cycling.Robust

open Set Filter
open scoped Topology
variable {θ : Θ} {β : Sensitivity} {p q : ℝ × ℝ} {V : Valuation Classes} {u η r : ℝ}
namespace Figure

open Metric
open scoped NNReal

def half : ℝ × ℝ := (1/2,1/2)
def R (c : ℝ) := (c + 3/4) / (3/2 - c)
def Q (b y : ℝ) := 1 - (1-y) * (1+b) / (1-b)
def recover (v : ℝ × ℝ) : ℝ × ℝ := (Q v.1 (R v.2), R v.2)
def logOdds (x : ℝ) := Real.log (x / (1-x))

theorem recover_zero : recover 0 = half := by norm_num [recover,R,Q,half]

theorem odds_inverse {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    Real.sigmoid (logOdds x) = x := by
  have hh := sub_pos.mpr hx.2
  rw [logOdds,Real.sigmoid_def, Real.exp_neg, Real.exp_log (div_pos hx.1 hh),inv_div]
  field_simp [hx.1.ne']
  ring

theorem recover_B {v : ℝ × ℝ} (h : recover v ∈ Square) (hb : v.1 < 1) (u : ℝ) :
    (table u).B (recover v).1 (recover v).2 = v.1 := by
  obtain ⟨ha,hb',_,_,hv,hw,_⟩ := primitives u
  have hd := add_pos ((table u).X_pos h.1.2) ((table u).Y_pos h.2.2)
  apply (div_eq_iff hd.ne').mpr
  rw [Θ.X, Θ.Y,ha,hb',hv,hw]
  dsimp only [recover,Q]
  field_simp [(sub_pos.mpr hb).ne']
  ring

theorem recover_C {v : ℝ × ℝ} (h : recover v ∈ Square) (hc : v.2 < 3/2) (u : ℝ) :
    (table u).C (recover v).2 = v.2 := by
  obtain ⟨_,hb,hc',_,_,_,hz,ht⟩ := primitives u
  have hd := add_pos (table u).c_pos (mul_pos (table u).b_pos h.2.1)
  apply (div_eq_iff hd.ne').mpr
  rw [hb,hc',hz,ht]
  have hr : R v.2 * (3/2 - v.2) = v.2 + 3/4 := div_mul_cancel₀ _ (sub_pos.mpr hc).ne'
  dsimp only [recover]
  linarith only [hr]

end Figure
end CQL.Cycling.Robust
