module

public import CQL.ProjectedCycles.Lipschitz
public import CQL.Probability.CenteredNonconvergence
public import CQL.Examples.CyclingPlane
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The printed target bounds and their identification with the common chart -/

@[expose] public section
noncomputable section
namespace CQL.Cycling.Robust
open Set Filter Metric
open scoped Topology
variable {θ : Θ} {β : Sensitivity} {K : Set Joint} {Z : ℝ → Joint}
  {q : ℝ × ℝ} {w : Joint} {b : ℝ}
namespace Centered
variable {p : ℝ → ℝ × ℝ} {a r δ t : ℝ}

theorem values (q : ℝ × ℝ) : centeredTable.values q = recovered (3/2) q.1 q.2 := by
  have hB : centeredTable.B q.1 q.2 = bValue q.1 q.2 := by
    change (1 * (1/3 * (1-q.1)) + -1 * (1/3 * (1-q.2))) /
      (1/3 * (1-q.1) + 1/3 * (1-q.2)) = (q.2-q.1)/(2-q.1-q.2)
    rw [show 1 * (1/3 * (1-q.1)) + -1 * (1/3 * (1-q.2)) = (q.2-q.1)/3 by ring,
      show 1/3 * (1-q.1) + 1/3 * (1-q.2) = (2-q.1-q.2)/3 by ring,
      div_div_div_cancel_right₀ (by norm_num : (3:ℝ) ≠ 0)]
  have hC : centeredTable.C q.2 = cValue (3/2) q.2 := by
    change (1/3 * (-(3/2)/2) + 1/3 * (3/2) * q.2) / (1/3 + 1/3 * q.2) =
      (3/2 * (q.2-1/2))/(1+q.2)
    rw [show 1/3 * (-(3/2)/2) + 1/3 * (3/2) * q.2 = (3/2 * (q.2-1/2))/3 by ring,
      show 1/3 + 1/3 * q.2 = (1+q.2)/3 by ring,
      div_div_div_cancel_right₀ (by norm_num : (3:ℝ) ≠ 0)]
  rw [Θ.values,hB,hC]
  rfl

theorem field (β : Sensitivity) : centeredTable.field β = planarDrift β := by
  funext z
  rw [Θ.field,values]
  rfl

theorem payoffs (hq : q ∈ Square) :
    bValue q.1 q.2 ∈ Icc (-1:ℝ) 1 ∧ cValue (3/2) q.2 ∈ Icc (-(3/4):ℝ) (3/8) := by
  obtain ⟨⟨_,h₁⟩,h₂,h₃⟩ := hq
  have hb : 0 < 2-q.1-q.2 := by linarith
  have hc : 0 < 1+q.2 := by linarith
  unfold bValue cValue
  exact ⟨⟨(le_div_iff₀ hb).mpr (by linarith),(div_le_iff₀ hb).mpr (by linarith)⟩,
    (le_div_iff₀ hc).mpr (by linarith),(div_le_iff₀ hc).mpr (by linarith)⟩

def margin (β : Sensitivity) := Real.sigmoid ((β:ℝ) * -2) / 2

theorem margin_bounds (β : Sensitivity) : 0 < margin β ∧ margin β ≤ 1/4 := by
  have h := Real.sigmoid_le (show (β:ℝ) * -2 ≤ 0 by linarith [β.coe_nonneg])
  rw [Real.sigmoid_zero] at h
  exact ⟨half_pos (Real.sigmoid_pos _),by unfold margin; linarith⟩

theorem score_bound (β : Sensitivity) {x : ℝ} (hl : -2 ≤ x) (hu : x ≤ 2) :
    Real.sigmoid ((β:ℝ) * x) ∈ Icc (2 * margin β) (1 - 2 * margin β) := by
  have h := Real.sigmoid_le (mul_le_mul_of_nonneg_left hl β.coe_nonneg)
  have g := Real.sigmoid_le (show (β:ℝ) * -2 ≤ -((β:ℝ) * x) by
    linarith [mul_le_mul_of_nonneg_left hu β.coe_nonneg])
  rw [Real.sigmoid_neg] at g
  unfold margin
  exact ⟨by linarith, by linarith⟩

theorem targets (β : Sensitivity) (hq : q ∈ Square) :
    let I := Icc (2 * margin β) (1 - 2 * margin β)
    shares β (centeredTable.values q) ∈ I ×ˢ I := by
  obtain ⟨⟨hl,hu⟩,hl',hu'⟩ := payoffs hq
  rw [values]
  exact ⟨score_bound β (x := 0-bValue q.1 q.2) (by linarith) (by linarith),
    score_bound β (x := cValue (3/2) q.2 - bValue q.1 q.2) (by linarith) (by linarith)⟩

end Centered
end CQL.Cycling.Robust
