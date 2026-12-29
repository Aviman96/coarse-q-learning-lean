module

public import CQL.Examples.RobustFocusDerivative
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Uniform bounds on the reduced Jacobian

December 24, E.2(i), lines 5484–5497. Compute both printed rational
values at θ₊, then localize all possible equilibrium shares in a common
open region of strict spectral and quadratic inequalities.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology

namespace CQL.Cycling.Robust

/-- The shares in (E.22) at θ₊. -/
def mixedPlus : ℝ × ℝ := (7378/14751, 76/149)

theorem Θ.focusMatrix_det (θ : Θ) (p : ℝ × ℝ) :
    (θ.focusMatrix p).det =
      p.1 * (1-p.1) * p.2 * (1-p.2) * (-θ.Bq p) * θ.Cr p := by
  simp [Matrix.det_fin_two, Θ.focusMatrix]
  ring

theorem focusMatrix_plus :
    plus.focusMatrix mixedPlus =
      !![372589/1490000, -37631489/147510000; 186219/745000, -2261/268200] := by
  have ha : plus.a = 1/3 := rfl
  have hb : plus.b = 1/3 := rfl
  have hc : plus.c = 1/3 := rfl
  have hv : plus.v = 1 := by simp [Θ.v, plus, rowAB]
  have hw : plus.w = -1 := by simp [Θ.w, plus, rowBC, show bc ≠ ab by decide]
  have hz : plus.z = 3/2 := by
    simp [Θ.z, plus, rowBC, show bc ≠ ab by decide, show (2 : Classes) ≠ 1 by decide]
  have ht : plus.t = -3/4 := by
    simp [Θ.t, plus, rowC, show onlyC ≠ ab by decide, show onlyC ≠ bc by decide]
  norm_num [Θ.focusMatrix, Θ.Bq, Θ.Br, Θ.Cr, Θ.X, Θ.Y, mixedPlus, ha, hb, hc, hv, hw, hz, ht]

/-- The two exact quantities in step 4, computed before taking a neighborhood. -/
theorem focus_invariants_plus :
    (plus.focusMatrix mixedPlus).trace = 3240251/13410000 ∧
    (plus.focusMatrix mixedPlus).trace^2 - 4 * (plus.focusMatrix mixedPlus).det =
      -33852981109031/179828100000000 := by
  rw [focusMatrix_plus]
  norm_num [Matrix.trace, Fin.sum_univ_two, Matrix.det_fin_two]

/-- The last three margins bound the derivative of x²−xy+y² using x², y²
and (x−y)². All five inequalities are open conditions. -/
structure FocusBounds (M : Matrix (Fin 2) (Fin 2) ℝ) : Prop where
  trace : 1/5 < M.trace
  discr : M.trace^2 - 4*M.det < 0
  first : 1/10 < 3*M 0 0 + 2*M 0 1 - M 1 1
  second : 1/10 < 3*M 1 1 + 2*M 1 0 - M 0 0
  cross : 1/10 < M 0 0 + M 1 1 - 2*(M 0 1 + M 1 0)

theorem focusBounds_plus : FocusBounds (plus.focusMatrix mixedPlus) := by
  constructor
  · rw [focus_invariants_plus.1]
    norm_num
  · rw [focus_invariants_plus.2]
    norm_num
  all_goals rw [focusMatrix_plus]; norm_num

private theorem FocusBounds.eventually {α : Type*} {l : Filter α}
    {M : α → Matrix (Fin 2) (Fin 2) ℝ} {M₀ : Matrix (Fin 2) (Fin 2) ℝ}
    (h : FocusBounds M₀)
    (ha : Tendsto (fun x => M x 0 0) l (𝓝 (M₀ 0 0)))
    (hb : Tendsto (fun x => M x 0 1) l (𝓝 (M₀ 0 1)))
    (hc : Tendsto (fun x => M x 1 0) l (𝓝 (M₀ 1 0)))
    (hd : Tendsto (fun x => M x 1 1) l (𝓝 (M₀ 1 1))) :
    ∀ᶠ x in l, FocusBounds (M x) := by
  have htr : Tendsto (fun x => (M x).trace) l (𝓝 M₀.trace) := by
    simpa [Matrix.trace, Fin.sum_univ_two] using ha.add hd
  have hdet : Tendsto (fun x => (M x).det) l (𝓝 M₀.det) := by
    simpa only [Matrix.det_fin_two] using (ha.mul hd).sub (hb.mul hc)
  have he := ((htr.pow 2).sub (hdet.const_mul 4)).eventually_lt_const h.discr
  have h₁ := (((ha.const_mul 3).add (hb.const_mul 2)).sub hd).eventually_const_lt h.first
  have h₂ := (((hd.const_mul 3).add (hc.const_mul 2)).sub ha).eventually_const_lt h.second
  have h₃ := ((ha.add hd).sub ((hb.add hc).const_mul 2)).eventually_const_lt h.cross
  filter_upwards [htr.eventually_const_lt h.trace, he, h₁, h₂, h₃] with x ht hd ha hb hc
  exact ⟨ht, hd, ha, hb, hc⟩

/-- Joint parameter and share variation at the limiting point. -/
theorem focusBounds_nhds :
    {z : Θ × ℝ × ℝ | FocusBounds (z.1.focusMatrix z.2)} ∈ 𝓝 (plus, mixedPlus) := by
  let z₀ : Θ × ℝ × ℝ := (plus, mixedPlus)
  have h : Tendsto id (𝓝 z₀) (𝓝 z₀) := tendsto_id
  have hq := h.snd_nhds.fst_nhds
  have hr := h.snd_nhds.snd_nhds
  obtain ⟨ha, hb, hc, _, hv, hw, hz, ht⟩ := tendsto_plus_coordinates h.fst_nhds
  have hX := ha.mul (hq.const_sub 1)
  have hY := hb.mul (hr.const_sub 1)
  have hD := (hX.add hY).pow 2
  have hd : ((1/3)*(1-z₀.2.1) + (1/3)*(1-z₀.2.2))^2 ≠ 0 := by norm_num [z₀, mixedPlus]
  have hBq := ((ha.mul (hv.sub hw)).mul hY).neg.div hD hd
  have hBr := ((hb.mul (hv.sub hw)).mul hX).div hD hd
  have hCr := ((hb.mul hc).mul (hz.sub ht)).div ((hc.add (hb.mul hr)).pow 2)
    (by norm_num [z₀, mixedPlus])
  have hQ := hq.mul (hq.const_sub 1)
  have hR := hr.mul (hr.const_sub 1)
  apply focusBounds_plus.eventually (M := fun z : Θ × ℝ × ℝ => z.1.focusMatrix z.2)
  all_goals rw [focusMatrix_plus]
  · convert hQ.mul hBq.neg using 2
    · rfl
    norm_num [z₀, mixedPlus]
  · convert hQ.mul hBr.neg using 2
    · rfl
    norm_num [z₀, mixedPlus]
  · convert hR.mul hBq.neg using 2
    · rfl
    norm_num [z₀, mixedPlus]
  · convert hR.mul (hCr.sub hBr) using 2
    · rfl
    norm_num [z₀, mixedPlus]

/-- A common relative neighborhood and positive threshold, including all
planar zeros and all SVE in the uniqueness assertion. -/
theorem uniform_focus_bounds :
    ∃ U : Set Θ, IsOpen U ∧ plus ∈ U ∧
      ∃ b : Sensitivity, 0 < b ∧ ∀ θ ∈ U, ∀ β ≥ b,
        (∃! V, IsSVE θ.tree β V) ∧ (40 : ℝ) ≤ β ∧
        ∀ p : ℝ × ℝ, θ.field β p = 0 → FocusBounds (θ.focusMatrix p) := by
  obtain ⟨U, hU, hU₀, b, hb, hu⟩ := uniform_uniqueness
  obtain ⟨W, hW, hW₀, d, _, hw⟩ := uniform_localization focusBounds_nhds
  refine ⟨U ∩ W, hU.inter hW, ⟨hU₀, hW₀⟩, max b (max d 40), hb.trans_le (le_max_left _ _), ?_⟩
  intro θ hθ β hβ
  obtain ⟨hbβ, hdβ⟩ := max_le_iff.mp hβ
  obtain ⟨hdβ, h40⟩ := max_le_iff.mp hdβ
  exact ⟨hu θ hθ.1 β hbβ, by simpa using NNReal.coe_le_coe.mpr h40, hw θ hθ.2 β hdβ⟩

end CQL.Cycling.Robust
