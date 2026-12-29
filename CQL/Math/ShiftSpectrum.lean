module

public import CQL.Math.ComplexMaximum
public import Mathlib.Data.Multiset.Basic

/-!
# Choosing real shifts without crossing any characteristic roots
-/

@[expose] public section
noncomputable section
namespace CQL.LinearStability

theorem shift_margin (r : Multiset ℂ) (hr : ∀ z ∈ r, z.re ≠ 0) :
    ∃ a : ℝ, 0 < a ∧ ∀ z ∈ r, a < |z.re| := by
  induction r using Multiset.induction_on with
  | empty => exact ⟨1,one_pos,by simp⟩
  | cons z r ih =>
    have hz := abs_pos.mpr (hr z (Multiset.mem_cons_self _ _))
    obtain ⟨a,ha,hh⟩ := ih (fun w hw => hr w (Multiset.mem_cons_of_mem hw))
    refine ⟨min a (|z.re| / 2), lt_min ha (half_pos hz),?_⟩
    intro w hw
    rcases Multiset.mem_cons.mp hw with rfl | hw
    · exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hz)
    · exact lt_of_le_of_lt (min_le_left _ _) (hh w hw)

theorem shift_down (r : Multiset ℂ) (hr : ∀ z ∈ r, z.re ≠ 0)
    {z : ℂ} (hz : z ∈ r) (hp : 0 < z.re) :
    ∃ α : ℝ, α < 0 ∧ 0 < z.re + α ∧ ∀ w ∈ r, w.re + α ≠ 0 := by
  obtain ⟨a,ha,hgap⟩ := shift_margin r hr
  have hh := hgap z hz
  rw [abs_of_pos hp] at hh
  refine ⟨-a,neg_neg_of_pos ha,by linarith,?_⟩
  intro w hw he
  have heq : w.re = a := by linarith
  have hn := hgap w hw
  rw [heq,abs_of_pos ha] at hn
  exact lt_irrefl _ hn

theorem shift_up (r : Multiset ℂ) (hr : ∀ z ∈ r, z.re < 0) :
    ∃ α : ℝ, 0 < α ∧ ∀ w ∈ r, w.re + α < 0 := by
  obtain ⟨a,ha,hgap⟩ := shift_margin r (fun z hz => (hr z hz).ne)
  refine ⟨a,ha,?_⟩
  intro w hw
  have hh := hgap w hw
  rw [abs_of_neg (hr w hw)] at hh
  linarith

end CQL.LinearStability
