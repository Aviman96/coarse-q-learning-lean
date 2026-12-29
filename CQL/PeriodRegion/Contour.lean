module

public import CQL.PeriodRegion.Change
import Mathlib.Tactic.Abel

/-!
# Continuity away from an arc, and subdivision
-/

@[expose] public section
noncomputable section
namespace CQL.PeriodRegion
open Set Filter
open scoped Topology
variable {γ : ℝ → ℂ} {a b c : ℝ} {y z : ℂ}

theorem ratio_at (hn : γ a ≠ y) :
    ContinuousAt (fun z => Complex.log (ratio γ y z a)) y := by
  have he : γ a - y ≠ 0 := sub_ne_zero.mpr hn
  have hc : Continuous (fun z => ratio γ y z a) :=
    (continuous_const.sub continuous_id).div_const _
  exact hc.continuousAt.clog (by
    rw [ratio,div_self he]
    exact Complex.one_mem_slitPlane)

theorem continuous_inc (hc : Continuous γ) (hab : a ≤ b) (hn : ∀ t ∈ Icc a b, γ t ≠ y) :
    ContinuousAt (inc γ a b) y := by
  exact (continuousAt_const.add ((ratio_at (hn _ (right_mem_Icc.mpr hab))).sub
    (ratio_at (hn _ (left_mem_Icc.mpr hab))))).congr (EventuallyEq.symm (inc_shift hc hab hn))

theorem inc_split (hc : Continuous γ) (hab : a ≤ b) (hbc : b ≤ c)
    (hn : ∀ t ∈ Icc a c, γ t ≠ y) :
    inc γ a c y = inc γ a b y + inc γ b c y := by
  obtain ⟨L,hL⟩ := lift_interval hc (hab.trans hbc) hn
  have sub₁ : Icc a b ⊆ Icc a c := Icc_subset_Icc le_rfl hbc
  have sub₂ : Icc b c ⊆ Icc a c := Icc_subset_Icc hab le_rfl
  have h₁ : LogOn γ a b y L := ⟨hL.1.mono sub₁,fun t ht => hL.2 t (sub₁ ht)⟩
  have h₂ : LogOn γ b c y L := ⟨hL.1.mono sub₂,fun t ht => hL.2 t (sub₂ ht)⟩
  rw [hL.increment (hab.trans hbc),h₁.increment hab,h₂.increment hbc]
  abel

theorem inc_slit (hc : Continuous γ) (hab : a ≤ b)
    (h : ∀ t ∈ Icc a b, γ t - y ∈ Complex.slitPlane) :
    inc γ a b y = Complex.log (γ b - y) - Complex.log (γ a - y) := by
  have he : LogOn γ a b y (fun t => Complex.log (γ t - y)) :=
    ⟨(hc.sub continuous_const).continuousOn.clog h,
      fun t ht => Complex.exp_log (Complex.slitPlane_ne_zero (h t ht))⟩
  exact he.increment hab

theorem inc_opposite (hc : Continuous γ) (hab : a ≤ b)
    (h : ∀ t ∈ Icc a b, -(γ t - y) ∈ Complex.slitPlane) :
    inc γ a b y = Complex.log (-(γ b - y)) - Complex.log (-(γ a - y)) := by
  have he : LogOn γ a b y
      (fun t => Complex.log (-(γ t - y)) + Complex.log (-1)) := by
    refine ⟨((hc.sub continuous_const).neg.continuousOn.clog h).add continuousOn_const,?_⟩
    intro t ht
    rw [Complex.exp_add,Complex.exp_log (Complex.slitPlane_ne_zero (h t ht)),
      Complex.exp_log (neg_ne_zero.mpr one_ne_zero)]
    simp
  rw [he.increment hab]
  abel

end CQL.PeriodRegion
