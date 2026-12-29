module

public import CQL.CyclingCorner.Continuation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # The interior branch keeps the strict source inequalities -/

@[expose] public section
noncomputable section
namespace CQL.Cycling.Robust

open Set Filter
open scoped Topology
variable {θ : Θ} {β : Sensitivity} {p q : ℝ × ℝ} {V : Valuation Classes} {u η r : ℝ}
namespace Figure

open Metric
open scoped NNReal


theorem matrix_independent (u : ℝ) (p : ℝ × ℝ) :
    (table u).focusMatrix p = centeredTable.focusMatrix p := rfl

theorem focus_half : FocusBounds (centeredTable.focusMatrix half) := by
  have he := centeredTable_matrix 0
  rw [show shares 0 0 = half by norm_num [shares,half,Real.sigmoid_zero]] at he
  rw [he]
  constructor <;> norm_num [Matrix.trace, Fin.sum_univ_two, Matrix.det_fin_two]

theorem focus_continuous (i j : Fin 2) :
    ContinuousAt (fun p => centeredTable.focusMatrix p i j) half := by
  have ha : centeredTable.a = 1/3 := rfl
  have hb : centeredTable.b = 1/3 := rfl
  have hc : centeredTable.c = 1/3 := rfl
  fin_cases i <;> fin_cases j <;>
    simp [Θ.focusMatrix, Θ.Bq, Θ.Br, Θ.Cr, Θ.X, Θ.Y,ha,hb,hc] <;>
    fun_prop (disch := norm_num [half])

theorem near_focus : ∀ᶠ p in 𝓝 half, ∀ u, FocusBounds ((table u).focusMatrix p) := by
  let M := centeredTable.focusMatrix
  have h := focus_half
  have ha := (focus_continuous 0 0).tendsto
  have hb := (focus_continuous 0 1).tendsto
  have hc := (focus_continuous 1 0).tendsto
  have hd := (focus_continuous 1 1).tendsto
  have htr : Tendsto (fun p => (M p).trace) (𝓝 half) (𝓝 (M half).trace) := by
    simpa [Matrix.trace, Fin.sum_univ_two, M] using ha.add hd
  have hdet : Tendsto (fun p => (M p).det) (𝓝 half) (𝓝 (M half).det) := by
    simpa only [Matrix.det_fin_two, M] using (ha.mul hd).sub (hb.mul hc)
  have he := ((htr.pow 2).sub (hdet.const_mul 4)).eventually_lt_const h.discr
  have h₁ := (((ha.const_mul 3).add (hb.const_mul 2)).sub hd).eventually_const_lt h.first
  have h₂ := (((hd.const_mul 3).add (hc.const_mul 2)).sub ha).eventually_const_lt h.second
  have h₃ := ((ha.add hd).sub ((hb.add hc).const_mul 2)).eventually_const_lt h.cross
  filter_upwards [htr.eventually_const_lt h.trace, he, h₁, h₂, h₃] with p ht hd ha hb hc u
  rw [matrix_independent]
  exact ⟨ht,hd,ha,hb,hc⟩

end Figure
end CQL.Cycling.Robust
